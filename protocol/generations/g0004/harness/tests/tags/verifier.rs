// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The Verifier reads all three tags of the pool's four escrows at a graduation, and the delegate and the close
// authority of Core's vault at a graduation and at a release.

const ERR_VAULT_DELEGATE: u32 = 1527;
const ERR_VAULT_CLOSE: u32 = 1528;

fn verifier_call() -> (World, Instruction, Pool) {
    let mut world = World::reserved();
    let graduation = world.graduation();
    let call = world.asserts(&graduation);
    (world, call, graduation.pool)
}

#[test]
fn the_escrows_of_a_graduation() {
    let (world, call, pool) = verifier_call();
    world.clone().takes("as the graduation left them", &[call.clone()], &[]);
    for (name, escrow, errors) in [
        ("deposit", pool.deposit_escrow, 1530), ("share", pool.share_escrow, 1540),
        ("release", pool.release_escrow, 1550), ("fee", pool.fee_escrow, 1560),
    ] {
        assert!(call.accounts.iter().any(|a| a.pubkey == escrow), "{name}");
        for (tag, error) in [(DELEGATE, 4), (NATIVE, 5), (CLOSE, 6)] {
            for value in SET {
                world.tagged(escrow, tag, value).refused_untouched(&format!("{name} escrow, tag {tag} = {value}"), &[call.clone()], &[],
                    Expect::Code("Verifier", errors + error));
            }
        }
    }
}

#[test]
fn the_vault_at_a_graduation() {
    let (world, call, _) = verifier_call();
    assert!(call.accounts.iter().any(|a| a.pubkey == vault()));
    for (tag, error) in [(DELEGATE, ERR_VAULT_DELEGATE), (CLOSE, ERR_VAULT_CLOSE)] {
        for value in SET {
            world.tagged(vault(), tag, value).refused_untouched(&format!("tag {tag} = {value}"), &[call.clone()], &[], Expect::Code("Verifier", error));
        }
    }
    world.tagged(vault(), NATIVE, 1).takes("native", &[call], &[]);
}

#[test]
fn the_vault_at_a_release() {
    let world = World::with_head(&[]);
    // AssertRelease: interface 1, schema, number of components.
    let data = [&[1u8, 1, 0][..], &SCHEMA.to_le_bytes(), &[3]].concat();
    let call = Instruction { program_id: verifier(), data,
        accounts: [wrapper(), feed(), quote(), vault(), dex(), core(), adapter_program(), matcher_program()].map(r).to_vec() };
    world.clone().takes("no tag", &[call.clone()], &[]);
    for (tag, error) in [(DELEGATE, ERR_VAULT_DELEGATE), (CLOSE, ERR_VAULT_CLOSE)] {
        for value in SET {
            world.tagged(vault(), tag, value).refused_untouched(&format!("tag {tag} = {value}"), &[call.clone()], &[], Expect::Code("Verifier", error));
        }
    }
    world.tagged(vault(), NATIVE, 1).takes("native", &[call], &[]);
}
