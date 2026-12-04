//! HAR 1.2 / GraphQL traffic capture loader (`everystate race --from-har <file.har>`).
//!
//! Converts real recorded browser/API requests (including authenticated GraphQL mutations)
//! into a 2-actor concurrent `AppScenarioSpec` without hand-authoring JSON specs.

use crate::pg::app::{AppScenarioSpec, HttpRequestSpec};
use serde::Deserialize;
use std::collections::BTreeMap;

#[derive(Debug, Deserialize)]
struct HarRoot {
    log: HarLog,
}

#[derive(Debug, Deserialize)]
struct HarLog {
    #[serde(default)]
    entries: Vec<HarEntry>,
}

#[derive(Debug, Deserialize)]
struct HarEntry {
    request: HarRequest,
}

#[derive(Debug, Deserialize)]
struct HarRequest {
    method: String,
    url: String,
    #[serde(default)]
    headers: Vec<HarHeader>,
    #[serde(default, rename = "postData")]
    post_data: Option<HarPostData>,
}

#[derive(Debug, Deserialize)]
struct HarHeader {
    name: String,
    value: String,
}

#[derive(Debug, Deserialize)]
struct HarPostData {
    #[serde(default)]
    text: Option<String>,
}

fn url_to_path_and_query(url: &str) -> String {
    if let Some(scheme_end) = url.find("://") {
        let rest = &url[scheme_end + 3..];
        if let Some(slash) = rest.find('/') {
            return rest[slash..].to_string();
        }
        return "/".to_string();
    }
    if url.starts_with('/') {
        url.to_string()
    } else {
        format!("/{}", url)
    }
}

fn is_replayable_header(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    if lower.starts_with(':') {
        return false;
    }
    !matches!(
        lower.as_str(),
        "host" | "content-length" | "connection" | "accept-encoding" | "transfer-encoding"
    )
}

#[derive(Debug, Clone)]
pub struct HarOptions {
    pub match_filter: Option<String>,
    pub app_cmd: Vec<String>,
    pub app_port: u16,
    pub setup_sql: String,
    pub tables: Vec<String>,
}

/// Extract the first matching mutating/API request from a `.har` file and build a
/// 2-actor concurrent `AppScenarioSpec` (`A` and `B`).
pub fn scenario_from_har_str(har_json: &str, opts: &HarOptions) -> Result<AppScenarioSpec, String> {
    let root: HarRoot =
        serde_json::from_str(har_json).map_err(|e| format!("invalid HAR JSON: {}", e))?;

    let mut chosen: Option<&HarRequest> = None;
    for entry in &root.log.entries {
        let req = &entry.request;
        let method = req.method.to_ascii_uppercase();
        if method == "OPTIONS" || method == "HEAD" {
            continue;
        }
        let body_text = req
            .post_data
            .as_ref()
            .and_then(|p| p.text.as_deref())
            .unwrap_or("");
        if let Some(ref flt) = opts.match_filter {
            if !req.url.contains(flt.as_str()) && !body_text.contains(flt.as_str()) {
                continue;
            }
            chosen = Some(req);
            break;
        }
        // Without an explicit --match filter, prefer the first mutating request (POST/PUT/PATCH/DELETE).
        if matches!(method.as_str(), "POST" | "PUT" | "PATCH" | "DELETE") {
            chosen = Some(req);
            break;
        }
    }

    let req = chosen.ok_or_else(|| {
        match &opts.match_filter {
            Some(f) => format!("no HAR entry matched '{}'", f),
            None => "no mutating (POST/PUT/PATCH/DELETE) entry found in HAR".to_string(),
        }
    })?;

    let path = url_to_path_and_query(&req.url);
    let mut headers = BTreeMap::new();
    for h in &req.headers {
        if is_replayable_header(&h.name) {
            headers.insert(h.name.clone(), h.value.clone());
        }
    }
    let body = req.post_data.as_ref().and_then(|p| p.text.clone());

    let req_a = HttpRequestSpec {
        actor: "A".to_string(),
        method: req.method.to_ascii_uppercase(),
        path: path.clone(),
        headers: headers.clone(),
        body: body.clone(),
    };
    let req_b = HttpRequestSpec {
        actor: "B".to_string(),
        method: req.method.to_ascii_uppercase(),
        path: path.clone(),
        headers,
        body,
    };

    Ok(AppScenarioSpec {
        name: format!("har-race-{}", path.trim_start_matches('/').replace('/', "_")),
        app_cmd: opts.app_cmd.clone(),
        app_port: opts.app_port,
        health_path: None,
        setup_sql: opts.setup_sql.clone(),
        tables: opts.tables.clone(),
        invariants: Vec::new(),
        allow_crash: false,
        detect_deadlocks: true,
        auto_serializability: true,
        requests: vec![req_a, req_b],
        real_check_sql: None,
        effects_log: None,
        once_effects: Vec::new(),
        egress_upstream: None,
        egress_fault: None,
        egress_on_call: 0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_graphql_mutation_from_har_into_two_actor_scenario() {
        let har = r#"{
          "log": {
            "entries": [
              {
                "request": {
                  "method": "OPTIONS",
                  "url": "https://app.example.com/graphql"
                }
              },
              {
                "request": {
                  "method": "POST",
                  "url": "https://app.example.com/graphql?op=Transfer",
                  "headers": [
                    { "name": "Host", "value": "app.example.com" },
                    { "name": "Content-Type", "value": "application/json" },
                    { "name": "X-Demo-Token", "value": "tok-123" }
                  ],
                  "postData": {
                    "text": "{\"operationName\":\"Transfer\",\"variables\":{\"amount\":50}}"
                  }
                }
              }
            ]
          }
        }"#;
        let opts = HarOptions {
            match_filter: Some("Transfer".to_string()),
            app_cmd: vec!["node".to_string(), "server.js".to_string()],
            app_port: 3000,
            setup_sql: "DELETE FROM accounts;".to_string(),
            tables: vec!["accounts".to_string()],
        };
        let spec = scenario_from_har_str(har, &opts).unwrap();
        assert!(spec.auto_serializability);
        assert_eq!(spec.requests.len(), 2);
        assert_eq!(spec.requests[0].actor, "A");
        assert_eq!(spec.requests[1].actor, "B");
        assert_eq!(spec.requests[0].path, "/graphql?op=Transfer");
        assert_eq!(
            spec.requests[0].headers.get("X-Demo-Token").map(|s| s.as_str()),
            Some("tok-123")
        );
        assert!(!spec.requests[0].headers.contains_key("Host"));
    }
}
