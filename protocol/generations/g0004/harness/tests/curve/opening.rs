// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2026 The PerpUp Authors

/// The opening of this line names the target and the fee that the config holds when it is built.
fn ix_open(world: &World, site: &Site) -> Instruction {
    let config = world.data(config_key());
    ix_open_with(world, site, &[u64_at(&config, 176), u64_at(&config, 184)])
}
