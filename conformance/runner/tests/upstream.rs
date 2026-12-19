// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors
use std::path::Path;
use std::process::Command;

use conformance_runner::fixture::{Fixture, Kind};
use serde_json::{json, Value};

const GAIN: &str = include_str!("../../fixtures/upstream-core/core.refresh-leg.gain.json");
const REOPEN: &str = include_str!("../../fixtures/curve-first-1/launch.reopen.success-at-600-seconds.json");

fn problems(input: &Value) -> Vec<String> {
    serde_json::from_value::<Fixture>(input.clone()).unwrap().validate()
}

#[test]
fn accepts_upstream_provenance_and_omits_reference_hash_on_roundtrip() {
    let fixture: Fixture = serde_json::from_str(GAIN).unwrap();
    assert_eq!(fixture.kind, Kind::Upstream);
    assert!(fixture.validate().is_empty());
    let json = serde_json::to_value(fixture).unwrap();
    assert!(json["programs"][0].get("referenceSha256").is_none());
    assert_eq!(json["source"]["generator"], "tools/gen_refresh.py");
}

#[test]
fn rejects_bad_provenance_or_wrong_reference_hash_presence() {
    let original: Value = serde_json::from_str(GAIN).unwrap();
    let mut f = original.clone();
    f.as_object_mut().unwrap().remove("source");
    assert!(problems(&f).iter().any(|p| p.contains("source provenance")));

    f = original.clone();
    f["source"]["commit"] = json!("short");
    f["source"]["generator"] = json!("../bad.py");
    f["source"]["vector"] = json!("/bad.antt");
    for key in ["source.commit", "source.generator", "source.vector"] {
        assert!(problems(&f).iter().any(|p| p.contains(key)));
    }

    f = original.clone();
    f["source"]["extra"] = json!(1);
    assert!(problems(&f).iter().any(|p| p.contains("unknown field")));

    f = original;
    f["programs"][0]["referenceSha256"] = json!("a".repeat(64));
    assert!(problems(&f).iter().any(|p| p.contains("referenceSha256")));
    f["programs"][0]["referenceSha256"] = Value::Null;
    assert!(serde_json::from_value::<Fixture>(f).is_err());

    let mut recorded: Value = serde_json::from_str(REOPEN).unwrap();
    assert!(problems(&recorded).is_empty());
    recorded["programs"][0].as_object_mut().unwrap().remove("referenceSha256");
    assert!(problems(&recorded).iter().any(|p| p.contains("referenceSha256")));
}

#[test]
fn reference_run_requires_a_reference_hash_before_loading_the_executable() {
    let runner = env!("CARGO_BIN_EXE_conformance-runner");
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let output = Command::new(runner)
        .current_dir(dir)
        .args(["run", "../fixtures/upstream-core", "--elf", "core=Cargo.toml", "--require-reference-hashes"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert_eq!(stdout.matches("role core has no reference executable hash").count(), 4, "{stdout}");
    assert!(stdout.contains("0 passed, 4 failed, 0 skipped of 4"), "{stdout}");
}
