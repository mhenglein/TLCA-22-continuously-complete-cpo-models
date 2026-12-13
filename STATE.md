# TLCA 22 · Verification state

**Both answers are negative.** [C001](research/claims/C001.md) records Xuyang Peng's result. [Honsell's question](research/problem.md) requires all Scott-continuous self-maps. The same closed equation works even when the carrier has no designated bottom and application rows may have multiple representatives.

- [Plan](research/PLAN.md) and [sources](sources/README.md)
- [Independent checks](reviews/2026-12-13.md) and [clean replay](results/verification.md)
- [Registry](research/INDEX.md) and [current checks](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/actions)

No open mathematical obligation for this scope. No assertion about chain-only variants, arbitrary applicative structures without λ-model laws or the separate omega-rule theorem.

## Direct proof

[C002](research/claims/C002.md) proves compact prime separation in the original order and gives a second proof of the same equation. [Review](reviews/direct.md) and [fresh Lean and Nanoda replay](results/direct.md) passed at a25ef68. Both paths remain in the audit. [Issue 5](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/5) records integration. No file claims retained.

## Original integration

13 December 2026. The proof check is pinned to [1e0736d](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/1e0736d5166759d37d0fc95aa946a249ed42ed59). [4d76a67](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/4d76a674264db7a7d35187f5dcd4d34bf818af73) changes only the CI installer. The integration adds documents and review evidence. The [issue log](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/1) records the final main revision, CI and release of scope and verification claims. No continuing ownership.

## Independent route

[Standalone proof](research/claims/C004.md) · [Syntax](research/claims/C003.md) · [PDF](research/claims/TLCA22.pdf) · [Verification](results/standalone.md) · [Reviews](reviews/standalone.md)

[C003 and C004](research/INDEX.md) give a self-contained proof of both exclusions. For the counter T the common equation is T K = T I. The proof uses Lean 4.36.0 and Std only. It was informed by Peng's strategy and assumes none of his lemmas. [A005](research/approaches/A005.md) records the failed conditional proof and its repair.

The [checked source](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/85d51c3e67d01abb54cb7796d01cb7b4464e27f8/standalone) passed 24 exact axiom checks and both kernel replays. There is no remaining mathematical gap for these model laws. [Issue 6](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/6) records integration and CI. No continuing file claims.
