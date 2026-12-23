// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The decision table of section 11.3, read from the file that the proofs use too
// (sources/wrapper/proofs/decisions.json). What a row asks about is measured here on the accounts, with
// the rules of sections 11, 11.2 and 8.4 written down independently of the program.

const TABLE: &str = include_str!("../../../sources/wrapper/proofs/decisions.json");

/// What the rows of the table ask about one request in one state.
#[derive(Clone, Copy, Debug)]
struct Situation { active: bool, age: u64, q_cancel: bool, q_execute: bool, outage: bool, armed: bool, usable: bool }

struct Decision { row: String, value: serde_json::Value }

impl Situation {
    fn of(world: &World, p: &Pool, request: Address) -> Self {
        let (slot, now) = world.now();
        let (d, e, f) = (world.data(request), world.data(p.price()), world.data(p.reference()));
        let since = |last: u64| slot.saturating_sub(last);
        let (asked, asked_at) = (u64_at(&d, req::SLOT), u64_at(&d, req::TIME) as i64);
        let newer = |posted: u64, time: u64| posted > asked && time as i64 > asked_at;
        let armed_for = i128::from(now) - i128::from(u64_at(&f, 136) as i64);
        let armed = f[13] == 1 && (0..1_200).contains(&armed_for);
        let q_execute = newer(u64_at(&e, 125), u64_at(&e, 93));
        // Publish shows a reference in units that are up to eight digits finer, at most 10^12.
        let digits = i32::from(e[232] as i8) - i32::from(f[10] as i8);
        let shown = (0..=8).contains(&digits) && u64_at(&f, 48) <= 1_000_000_000_000 / 10u64.pow(digits as u32);
        let age = since(asked);
        let quiet = since(u64_at(&f, 72)) >= OUTAGE_AFTER_SLOTS && (f[13] == 0 || since(u64_at(&f, 204)) >= OUTAGE_AFTER_SLOTS);
        let (time, signed) = (u64_at(&e, 93) as i64, u64_at(&e, 208));
        let ahead = i128::from(time) - i128::from(now);
        Self {
            active: world.market_state(p) == MarketState::Active, age, q_execute, armed,
            q_cancel: q_execute || (f[9] == 1 && newer(u64_at(&f, 72), u64_at(&f, 64)) && shown),
            outage: f[9] == 1 && age >= OUTAGE_AFTER_SLOTS && quiet,
            usable: e[264..288] == f[112..136] && u64_at(&e, 93) == u64_at(&f, 64) && (-60..=30).contains(&ahead)
                && signed <= slot && slot - signed <= EVIDENCE_AGE_SLOTS && !armed,
        }
    }
    fn first(&self, rows: &str) -> Decision {
        let table: serde_json::Value = serde_json::from_str(TABLE).unwrap();
        let holds = |(key, value): (&String, &serde_json::Value)| match key.as_str() {
            "from" => self.age >= value.as_u64().unwrap(),
            "below" => self.age < value.as_u64().unwrap(),
            flag => value.as_bool().unwrap() == match flag {
                "active" => self.active, "qCancel" => self.q_cancel, "qExecute" => self.q_execute, "outage" => self.outage, "usable" => self.usable,
                _ => panic!("unknown condition {flag}"),
            },
        };
        let row = table[rows].as_array().unwrap().iter().find(|row| row["when"].as_object().unwrap().iter().all(holds)).expect("a row matches every state");
        Decision { row: row["row"].as_str().unwrap().into(), value: row.clone() }
    }
    /// The row and the code of a cancellation; 0 cancels.
    fn cancel(&self, by_owner: bool) -> (String, u32) {
        let Decision { row, value } = self.first("cancel");
        let armed = value.get("ownerWhileArmed").filter(|_| self.armed);
        let code = if by_owner { armed.unwrap_or(&value["owner"]) } else { &value["other"] };
        (row, code.as_u64().unwrap() as u32)
    }
    /// The row of an execution, and its code, `returned` or `priced`.
    fn execute(&self) -> (String, String) {
        let Decision { row, value } = self.first("execute");
        let result = &value["result"];
        (row, result.as_str().map_or_else(|| result.to_string(), str::to_string))
    }
}

impl World {
    fn cancel_row(&self, p: &Pool, caller: &Keypair, request: Address) -> (String, u32) {
        Situation::of(self, p, request).cancel(key_at(&self.data(request), req::USER) == caller.pubkey())
    }
    fn execute_row(&self, p: &Pool, request: Address) -> (String, String) { Situation::of(self, p, request).execute() }
}

impl Suite {
    /// The last case landed in `row`, and the table says what the case expects.
    fn landed(&mut self, row: &str, agrees: bool) {
        self.rows.last_mut().unwrap().check(agrees, &format!("row {row} of 11.3 decides, with this result"));
    }
    /// Every row has a case, and all but those reached by direct writes have one without any.
    fn every_row_is_reached(&mut self, letter: &str, count: usize) {
        self.group = "LP-TABLE";
        let missing: Vec<String> = (1..=count).map(|i| format!("{letter}{i}")).filter(|row| {
            let mark = format!("ok row {row} of 11.3");
            !self.rows.iter().any(|r| r.constructed.is_empty() && r.checks.iter().any(|c| c.starts_with(&mark)))
        }).collect();
        self.sequence(&format!("rows {letter}1 to {letter}{count}"), "Every row of the decision table is reached by transactions alone", |steps| {
            steps.check(missing.is_empty(), format!("each row decided a case {}", missing.join(" ")).trim_end());
        });
    }
}
