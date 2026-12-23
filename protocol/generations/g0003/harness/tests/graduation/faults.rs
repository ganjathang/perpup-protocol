// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// Wrappers with one fault each (sources/wrapper/testing/faults.mjs) behind the real Curve, Core and
// Verifier: the transaction fails and the curve stays full.

fn fault_cases(s: &mut Suite) {
    s.group = "GRAD-FAULTS";
    for (role, name, expect, condition) in [
        ("FAULT_PRICE", "opens the market one atom above the evidence", Expect::Code("Verifier", 1307), "the market's price is not that of the price account"),
        ("FAULT_CEILING", "sets the open-interest ceiling one unit lower", Expect::Code("Verifier", 1360), "the ceiling is not that of the policy"),
        ("FAULT_INVENTORY", "allows one unit more inventory", Expect::Code("Verifier", 1323), "the inventory is not that of the policy"),
        ("FAULT_REWARD", "names the payer as reward recipient", Expect::Code("Verifier", 1313), "the market would pay its rewards to the payer"),
        ("FAULT_MARGIN", "asks one basis point more margin", Expect::Code("Verifier", 1386), "the margin is not that of the policy"),
        ("FAULT_UNBOUND", "leaves the portfolio without a matcher", Expect::Code("Verifier", 1320), "the portfolio trades with no matcher"),
        ("FAULT_RECORD", "records another migration price", Expect::Code("Verifier", 1517), "the pool record shows another price"),
        ("FAULT_RECEIVER", "leaves the empty receiver open", Expect::Code("Curve", 1149), "the reserve receiver still exists"),
        ("FAULT_EMPTY", "takes the money and opens nothing", Expect::Code("Curve", 1148), "the DEX's vault did not receive reserve and buffer"),
        ("FAULT_NOTICED", "leaves the portfolio without a matcher but looks at the result", Expect::Code("Wrapper", 1410), "the Wrapper's own look at Core's result"),
    ] {
        let world = World::ready_with(&[("WRAPPER", role)]);
        s.graduation(&world, &format!("a Wrapper that {name}"), &world.graduation(), expect, condition);
    }
    let world = World::ready_with(&[("WRAPPER", "IDLE")]);
    s.graduation(&world, "a Wrapper that does nothing", &world.graduation(), Expect::Code("Curve", 1117), "no handover took place");
}
