// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The Verifier's part of a graduation by itself.

impl World {
    /// The graduation succeeds; returns the call of the Verifier that it made. Everything the call reads is as the
    /// graduation left it, so it can be sent again by itself.
    #[track_caller]
    fn asserts(&mut self, graduation: &Graduation) -> Instruction {
        self.sim.expire_blockhash();
        let tx = transaction(&self.sim, &keeper(), &[], &graduation.ixs());
        let mut keys = tx.message.static_account_keys().to_vec();
        let loaded = tx.message.address_table_lookups().unwrap_or_default();
        let table = |k: &Address| self.sim.lookup_tables().iter().find(|t| t.key == *k).expect("known lookup table").clone();
        for l in loaded { keys.extend(l.writable_indexes.iter().map(|i| table(&l.account_key).addresses[usize::from(*i)])); }
        for l in loaded { keys.extend(l.readonly_indexes.iter().map(|i| table(&l.account_key).addresses[usize::from(*i)])); }
        let meta = self.sim.send_transaction(tx).expect("graduation");
        let calls: Vec<Instruction> = meta.inner_instructions.iter().flatten()
            .filter(|inner| keys[usize::from(inner.instruction.program_id_index)] == verifier())
            .map(|inner| Instruction { program_id: verifier(), data: inner.instruction.data.clone(),
                accounts: inner.instruction.accounts.iter().map(|i| r(keys[usize::from(*i)])).collect() })
            .collect();
        let [call] = calls.try_into().expect("one call of the Verifier");
        call
    }
}
