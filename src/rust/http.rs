// SPDX-License-Identifier: MPL-2.0
// Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>

//! Web clients for the services that echidna asks.

use reqwest::{Client, ClientBuilder, Url};
use std::net::IpAddr;

/// A client for the service at `url`. What goes to this machine stays on it: a
/// proxy (`HTTP_PROXY` and the like) is used for other machines only. `reqwest`
/// would send a request for `127.0.0.1` through the proxy too, and with it the
/// goal of a proof, unless `NO_PROXY` says otherwise.
pub fn client_for(url: &str) -> ClientBuilder {
    if on_this_machine(url) {
        Client::builder().no_proxy()
    } else {
        Client::builder()
    }
}

fn on_this_machine(url: &str) -> bool {
    let Ok(url) = Url::parse(url) else {
        return false;
    };
    let host = url.host_str().unwrap_or_default();
    let address = host.trim_start_matches('[').trim_end_matches(']');
    host == "localhost" || address.parse::<IpAddr>().is_ok_and(|a| a.is_loopback())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every client is made here, but the one for ConceptNet, a public service.
    #[test]
    fn no_other_code_makes_a_client() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let (mut dirs, mut others, mut files) = (vec![root], Vec::new(), 0);
        while let Some(dir) = dirs.pop() {
            for entry in std::fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() && !path.ends_with("tests") {
                    dirs.push(path);
                } else if path.extension().is_some_and(|e| e == "rs")
                    && !path.ends_with("rust/http.rs")
                    && !path.ends_with("integrations/conceptnet.rs")
                {
                    files += 1;
                    let text = std::fs::read_to_string(&path).unwrap();
                    let code = text.split("#[cfg(test)]").next().unwrap();
                    if [
                        "reqwest::Client::new()",
                        " Client::new()",
                        "Client::builder()",
                        "reqwest::get",
                    ]
                    .iter()
                    .any(|made| code.contains(made))
                    {
                        others.push(path);
                    }
                }
            }
        }
        assert!(files > 100 && others.is_empty(), "{others:?}");
    }

    #[test]
    fn only_loopback_is_this_machine() {
        for url in [
            "http://127.0.0.1:8090",
            "http://127.1.2.3/x",
            "http://LOCALHOST:7700",
            "http://[::1]:8090/health",
        ] {
            assert!(on_this_machine(url), "{url}");
        }
        for url in [
            "http://127.0.0.1.example.org",
            "http://localhost.example.org",
            "http://127.0.0.1@example.org",
            "http://10.0.0.1:8090",
            "https://example.org/?at=127.0.0.1",
            "127.0.0.1:8090",
            "",
        ] {
            assert!(!on_this_machine(url), "{url}");
        }
    }
}
