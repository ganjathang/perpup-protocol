// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
//! `tx-size <account-list.json>...`: prints one measurement per list. Exit code 1 when a
//! transaction exceeds the size limit, 2 when a list cannot be built.

use std::process::ExitCode;

use generation_3_harness::tx_size::{measure, AccountList, Measurement};

fn measure_file(path: &str) -> Result<Measurement, String> {
    let text = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let list: AccountList = serde_json::from_str(&text).map_err(|e| e.to_string())?;
    measure(&list)
}

fn main() -> ExitCode {
    let paths: Vec<String> = std::env::args().skip(1).collect();
    if paths.is_empty() {
        eprintln!("usage: tx-size <account-list.json>...");
        return ExitCode::from(2);
    }
    let mut code = 0;
    for path in &paths {
        match measure_file(path) {
            Ok(m) => {
                println!("{}", serde_json::to_string_pretty(&m).expect("measurement serializes"));
                if !m.fits {
                    eprintln!("{path}: {} bytes exceed the limit of {} by {}", m.bytes, m.limit, -m.margin);
                    code = code.max(1);
                }
            }
            Err(e) => {
                eprintln!("{path}: {e}");
                code = 2;
            }
        }
    }
    ExitCode::from(code)
}
