# vrand-core

Partial Verus verification of `rand_core` 0.10.1. The reference source is in `upstream/`.

**What is proved**

- `TryRng::try_next_u32` carries abstract pre/postcondition specifications (`try_next_u32_requires` and `try_next_u32_ensures`).
- `utils::next_u64_via_u32` either propagates the error from the first or second `try_next_u32` call, or combines two consecutive `u32` outputs `(x, y)` in little-endian order into `pack_le_u32s(x, y) == ((y as u64) << 32) | (x as u64)` whose low and high 32-bit halves recover `x` and `y`.

**Trust and limits**

The proofs rely on Verus and `vstd` with no crate-local trusted code (`0` `unsafe`, `0` `assume`, `0` `admit`, `0` `external_body`, `0` `assume_specification`). They cover only `TryRng::try_next_u32` (abstract contract) and `utils::next_u64_via_u32`, not `Rng` blanket impls, `UnwrapErr`, `SeedableRng`, `BlockRng`, `Word`, or the remaining helpers in `utils`.

**Reproduce**

```sh
cargo vk check-all
rustfmt --edition 2024 --check src/lib.rs src/block.rs src/seedable_rng.rs src/unwrap_err.rs src/utils.rs src/word.rs
```
