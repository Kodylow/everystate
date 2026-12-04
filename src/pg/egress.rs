//! Deterministic HTTP/TCP egress fault-injection proxy (`everystate egress-proxy`
//! and `everystate race --egress-fault ...`).
//!
//! Sits between an unmodified app and any downstream HTTP/webhook/queue endpoint to
//! prove DB <-> external-service split-brain bugs (e.g., DB committed transitional status
//! before downstream dispatch fails, or downstream executed before a timeout/rollback).

use serde::{Deserialize, Serialize};
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum EgressFault {
    /// Forward normally without injecting faults.
    Pass,
    /// Return HTTP 500 without forwarding to upstream.
    Fail500,
    /// Forward to upstream (side effect happens!) then return HTTP 500 to caller (ambiguous timeout/split-brain).
    FailAfterForward,
    /// Abruptly drop the TCP connection without responding.
    Drop,
    /// Delay forwarding by N milliseconds to widen race windows.
    DelayMs(u64),
    /// Forward the request twice to upstream (tests downstream idempotency).
    Duplicate,
}

impl EgressFault {
    pub fn parse(s: &str) -> Result<Self, String> {
        let lower = s.to_ascii_lowercase();
        if lower == "pass" || lower == "none" {
            Ok(Self::Pass)
        } else if lower == "fail-500" || lower == "500" || lower == "fail" {
            Ok(Self::Fail500)
        } else if lower == "fail-after-forward" || lower == "split-brain" || lower == "ambiguous" {
            Ok(Self::FailAfterForward)
        } else if lower == "drop" || lower == "reset" {
            Ok(Self::Drop)
        } else if lower == "duplicate" || lower == "dup" {
            Ok(Self::Duplicate)
        } else if let Some(ms_str) = lower.strip_prefix("delay:") {
            let ms: u64 = ms_str
                .parse()
                .map_err(|_| format!("invalid delay ms in '{}'", s))?;
            Ok(Self::DelayMs(ms))
        } else {
            Err(format!(
                "unknown egress fault '{}' (expected pass | fail-500 | fail-after-forward | drop | delay:<ms> | duplicate)",
                s
            ))
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EgressEvent {
    pub call_index: usize,
    pub request_line: String,
    pub fault_applied: String,
    pub forwarded: bool,
}

pub struct EgressProxy {
    pub listen_addr: String,
    stop: Arc<AtomicBool>,
    events: Arc<Mutex<Vec<EgressEvent>>>,
    handle: Option<thread::JoinHandle<()>>,
}

impl EgressProxy {
    pub fn start(
        listen: &str,
        upstream: &str,
        fault: EgressFault,
        on_call: usize,
    ) -> Result<Self, String> {
        let listener = TcpListener::bind(listen)
            .map_err(|e| format!("egress-proxy bind {} failed: {}", listen, e))?;
        let listen_addr = listener
            .local_addr()
            .map_err(|e| e.to_string())?
            .to_string();
        listener
            .set_nonblocking(true)
            .map_err(|e| e.to_string())?;

        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);
        let events: Arc<Mutex<Vec<EgressEvent>>> = Arc::new(Mutex::new(Vec::new()));
        let events_bg = Arc::clone(&events);
        let call_counter = Arc::new(AtomicUsize::new(0));
        let upstream_s = upstream.to_string();

        let handle = thread::spawn(move || {
            while !stop_bg.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let call_idx = call_counter.fetch_add(1, Ordering::SeqCst) + 1;
                        let up = upstream_s.clone();
                        let flt = fault.clone();
                        let evs = Arc::clone(&events_bg);
                        thread::spawn(move || {
                            handle_client(stream, &up, flt, on_call, call_idx, &evs);
                        });
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        Ok(Self {
            listen_addr,
            stop,
            events,
            handle: Some(handle),
        })
    }

    pub fn events(&self) -> Vec<EgressEvent> {
        self.events.lock().map(|g| g.clone()).unwrap_or_default()
    }

    pub fn stop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

impl Drop for EgressProxy {
    fn drop(&mut self) {
        self.stop();
    }
}

fn read_http_request(stream: &mut TcpStream) -> Option<Vec<u8>> {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let mut buf = Vec::new();
    let mut chunk = [0u8; 4096];
    let mut header_end: Option<usize> = None;
    let mut content_length: usize = 0;

    loop {
        match stream.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                buf.extend_from_slice(&chunk[..n]);
                if header_end.is_none() {
                    if let Some(pos) = find_header_end(&buf) {
                        header_end = Some(pos);
                        let hdr_str = String::from_utf8_lossy(&buf[..pos]);
                        for line in hdr_str.lines() {
                            if let Some(rest) = line
                                .to_ascii_lowercase()
                                .strip_prefix("content-length:")
                            {
                                content_length = rest.trim().parse().unwrap_or(0);
                            }
                        }
                    }
                }
                if let Some(he) = header_end {
                    if buf.len() >= he + content_length {
                        break;
                    }
                }
            }
            Err(_) => break,
        }
    }
    if buf.is_empty() {
        None
    } else {
        Some(buf)
    }
}

fn find_header_end(buf: &[u8]) -> Option<usize> {
    buf.windows(4)
        .position(|w| w == b"\r\n\r\n")
        .map(|p| p + 4)
}

fn forward_once(upstream: &str, req_bytes: &[u8]) -> Result<Vec<u8>, String> {
    let mut up = TcpStream::connect(upstream).map_err(|e| e.to_string())?;
    let _ = up.set_read_timeout(Some(Duration::from_secs(10)));
    up.write_all(req_bytes).map_err(|e| e.to_string())?;
    let _ = up.flush();
    let mut resp = Vec::new();
    let mut chunk = [0u8; 4096];
    // Read response headers + body
    let mut header_end: Option<usize> = None;
    let mut content_length: Option<usize> = None;
    loop {
        match up.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                resp.extend_from_slice(&chunk[..n]);
                if header_end.is_none() {
                    if let Some(pos) = find_header_end(&resp) {
                        header_end = Some(pos);
                        let hdr_str = String::from_utf8_lossy(&resp[..pos]);
                        for line in hdr_str.lines() {
                            if let Some(rest) = line
                                .to_ascii_lowercase()
                                .strip_prefix("content-length:")
                            {
                                content_length = rest.trim().parse().ok();
                            }
                        }
                    }
                }
                if let (Some(he), Some(cl)) = (header_end, content_length) {
                    if resp.len() >= he + cl {
                        break;
                    }
                }
            }
            Err(_) => break,
        }
    }
    Ok(resp)
}

fn write_500(stream: &mut TcpStream, reason: &str) {
    let body = format!("{{\"error\":\"everystate egress-proxy fault: {}\"}}", reason);
    let resp = format!(
        "HTTP/1.1 500 Internal Server Error\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
        body.len(),
        body
    );
    let _ = stream.write_all(resp.as_bytes());
    let _ = stream.flush();
}

fn handle_client(
    mut client: TcpStream,
    upstream: &str,
    fault: EgressFault,
    on_call: usize,
    call_idx: usize,
    events: &Arc<Mutex<Vec<EgressEvent>>>,
) {
    let Some(req_bytes) = read_http_request(&mut client) else {
        return;
    };
    let req_line = String::from_utf8_lossy(&req_bytes)
        .lines()
        .next()
        .unwrap_or("")
        .to_string();

    let active_fault = if on_call == 0 || on_call == call_idx {
        fault
    } else {
        EgressFault::Pass
    };

    let (fault_label, forwarded) = match active_fault {
        EgressFault::Pass => {
            match forward_once(upstream, &req_bytes) {
                Ok(resp) => {
                    let _ = client.write_all(&resp);
                }
                Err(e) => write_500(&mut client, &e),
            }
            ("pass".to_string(), true)
        }
        EgressFault::Fail500 => {
            write_500(&mut client, "fail-500");
            ("fail-500".to_string(), false)
        }
        EgressFault::FailAfterForward => {
            let _ = forward_once(upstream, &req_bytes);
            write_500(&mut client, "fail-after-forward");
            ("fail-after-forward".to_string(), true)
        }
        EgressFault::Drop => {
            drop(client);
            ("drop".to_string(), false)
        }
        EgressFault::DelayMs(ms) => {
            thread::sleep(Duration::from_millis(ms));
            match forward_once(upstream, &req_bytes) {
                Ok(resp) => {
                    let _ = client.write_all(&resp);
                }
                Err(e) => write_500(&mut client, &e),
            }
            (format!("delay:{}ms", ms), true)
        }
        EgressFault::Duplicate => {
            let _ = forward_once(upstream, &req_bytes);
            match forward_once(upstream, &req_bytes) {
                Ok(resp) => {
                    let _ = client.write_all(&resp);
                }
                Err(e) => write_500(&mut client, &e),
            }
            ("duplicate".to_string(), true)
        }
    };

    if let Ok(mut g) = events.lock() {
        g.push(EgressEvent {
            call_index: call_idx,
            request_line: req_line,
            fault_applied: fault_label,
            forwarded,
        });
    }
}

pub fn run_egress_proxy_cli(args: &[String]) -> i32 {
    let mut listen = "127.0.0.1:9099".to_string();
    let mut upstream = "127.0.0.1:9090".to_string();
    let mut fault = EgressFault::FailAfterForward;
    let mut on_call: usize = 0;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--listen" if i + 1 < args.len() => {
                listen = args[i + 1].clone();
                i += 2;
            }
            "--upstream" if i + 1 < args.len() => {
                upstream = args[i + 1].clone();
                i += 2;
            }
            "--fault" if i + 1 < args.len() => {
                match EgressFault::parse(&args[i + 1]) {
                    Ok(f) => fault = f,
                    Err(e) => {
                        eprintln!("{}", e);
                        return 2;
                    }
                }
                i += 2;
            }
            "--on-call" if i + 1 < args.len() => {
                on_call = args[i + 1].parse().unwrap_or(0);
                i += 2;
            }
            "--help" | "-h" => {
                println!(
                    "Usage:\n  everystate egress-proxy --listen 127.0.0.1:9099 --upstream 127.0.0.1:9090 --fault <pass|fail-500|fail-after-forward|drop|delay:<ms>|duplicate> [--on-call <N>]"
                );
                return 0;
            }
            other => {
                eprintln!("Unknown egress-proxy argument: {}", other);
                return 2;
            }
        }
    }

    let proxy = match EgressProxy::start(&listen, &upstream, fault.clone(), on_call) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("egress-proxy error: {}", e);
            return 1;
        }
    };
    println!(
        "everystate egress-proxy listening on {} -> {} (fault={:?}, on_call={})",
        proxy.listen_addr, upstream, fault, on_call
    );
    loop {
        thread::sleep(Duration::from_secs(60));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spawn_mock_upstream() -> (String, Arc<AtomicUsize>, Arc<AtomicBool>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        listener.set_nonblocking(true).unwrap();
        let hits = Arc::new(AtomicUsize::new(0));
        let stop = Arc::new(AtomicBool::new(false));
        let hits_bg = Arc::clone(&hits);
        let stop_bg = Arc::clone(&stop);
        thread::spawn(move || {
            while !stop_bg.load(Ordering::Relaxed) {
                if let Ok((mut s, _)) = listener.accept() {
                    let _ = s.set_nonblocking(false);
                    let _ = read_http_request(&mut s);
                    hits_bg.fetch_add(1, Ordering::SeqCst);
                    let body = "{\"ok\":true}";
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                        body.len(),
                        body
                    );
                    let _ = s.write_all(resp.as_bytes());
                } else {
                    thread::sleep(Duration::from_millis(5));
                }
            }
        });
        (addr, hits, stop)
    }

    fn send_post(addr: &str) -> String {
        let mut s = TcpStream::connect(addr).unwrap();
        let req = "POST /dispatch HTTP/1.1\r\nHost: localhost\r\nContent-Length: 2\r\nConnection: close\r\n\r\n{}";
        s.write_all(req.as_bytes()).unwrap();
        let mut resp = String::new();
        let _ = s.read_to_string(&mut resp);
        resp
    }

    #[test]
    fn fail_after_forward_executes_upstream_then_returns_500() {
        let (up_addr, hits, stop) = spawn_mock_upstream();
        let mut proxy =
            EgressProxy::start("127.0.0.1:0", &up_addr, EgressFault::FailAfterForward, 1).unwrap();
        let resp = send_post(&proxy.listen_addr);
        assert!(resp.starts_with("HTTP/1.1 500"), "got {}", resp);
        assert_eq!(hits.load(Ordering::SeqCst), 1, "upstream must have executed side effect");
        assert_eq!(proxy.events().len(), 1);
        assert!(proxy.events()[0].forwarded);
        proxy.stop();
        stop.store(true, Ordering::SeqCst);
    }

    #[test]
    fn duplicate_fault_delivers_twice() {
        let (up_addr, hits, stop) = spawn_mock_upstream();
        let mut proxy =
            EgressProxy::start("127.0.0.1:0", &up_addr, EgressFault::Duplicate, 0).unwrap();
        let resp = send_post(&proxy.listen_addr);
        assert!(resp.starts_with("HTTP/1.1 200"), "got {}", resp);
        assert_eq!(hits.load(Ordering::SeqCst), 2, "upstream should receive 2 deliveries");
        proxy.stop();
        stop.store(true, Ordering::SeqCst);
    }
}
