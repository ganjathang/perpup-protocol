// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

// The Curve reads the delegate and the close authority of the accounts it pays into, not the native tag. The Token
// program reads the native tag where it matters to it. The source of a sale needs the holder's signature only.

const ERR_USER_ACCOUNT: u32 = 1175;
const TOKEN_NATIVE: u32 = 10;

fn curve_with_shares() -> (World, Site) {
    let mut world = World::with_head(&[]);
    let site = site_a();
    world.bound(&site);
    (world, site)
}

#[test]
fn the_destination_of_a_buy() {
    let (world, site) = curve_with_shares();
    let alice = wallet("alice");
    let ix = ix_buy(&world, &site, "alice", 1_000_000);
    let account = ix.accounts[3].pubkey;
    assert_eq!(account, shares_of("alice", site.shares(0)));
    for tag in [DELEGATE, CLOSE] {
        for value in SET {
            world.tagged(account, tag, value).refused_untouched(&format!("tag {tag} = {value}"), &[ix.clone()], &[&alice], Expect::Code("Curve", ERR_USER_ACCOUNT));
        }
    }
    // The Curve accepts it; the Token program mints into no native account.
    world.tagged(account, NATIVE, 1).refused_untouched("native", &[ix.clone()], &[&alice], Expect::Code("Token", TOKEN_NATIVE));
    world.clone().takes("no tag", &[ix], &[&alice]);
}

#[test]
fn the_destination_of_a_sale() {
    let (world, site) = curve_with_shares();
    let alice = wallet("alice");
    let shares = world.tokens(shares_of("alice", site.shares(0))) / 3;
    let ix = ix_sell(&world, &site, "alice", shares, false);
    let account = ix.accounts[6].pubkey;
    assert_eq!(account, quote_of("alice"));
    for tag in [DELEGATE, CLOSE] {
        for value in SET {
            world.tagged(account, tag, value).refused_untouched(&format!("tag {tag} = {value}"), &[ix.clone()], &[&alice], Expect::Code("Curve", ERR_USER_ACCOUNT));
        }
    }
    let mut native = world.tagged(account, NATIVE, 1);
    let before = native.tokens(account);
    native.takes("native", &[ix], &[&alice]);
    assert!(native.tokens(account) > before);
}

#[test]
fn the_source_of_a_sale() {
    let (world, site) = curve_with_shares();
    let alice = wallet("alice");
    let account = shares_of("alice", site.shares(0));
    let shares = world.tokens(account) / 3;
    let ix = ix_sell(&world, &site, "alice", shares, false);
    assert_eq!(ix.accounts[3].pubkey, account);
    // The holder signs: a delegate or a close authority takes nothing from them.
    for tag in [DELEGATE, CLOSE] {
        let mut world = world.tagged(account, tag, 1);
        let held = world.tokens(account);
        world.takes(&format!("tag {tag}"), &[ix.clone()], &[&alice]);
        assert_eq!(world.tokens(account), held - shares);
    }
    world.tagged(account, NATIVE, 1).refused_untouched("native", &[ix], &[&alice], Expect::Code("Token", TOKEN_NATIVE));
}
