# Standalone proof verification

13 December 2026 · [source and checker, 85d51c3](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/85d51c3e67d01abb54cb7796d01cb7b4464e27f8/standalone) · [24 roots](../standalone/Audit.lean) · [local transcript](standalone.txt)

## Reproduce

Install Python 3.11 or later and the official Lean 4.36.0 release with its command-line tools on PATH. With elan the included toolchain file selects the release in the isolated build. From a source checkout run

```sh
python3 standalone/check.py
```

The [checker](../standalone/check.py) copies the listed Lean sources and two configuration files to a new temporary directory. It sets LEAN_PATH to that directory and builds in dependency order with warnings fatal. All project imports start at Std and local sources. No Lake package, Mathlib download, cached project object or file in the earlier formalization is required. The command also works with only [this directory](../standalone). The verifier checks the source list, allowed imports and exact axiom set of each listed root. It exports the transitive proof dependencies with leanexport, replays them with leanchecker in a fresh process, then checks the same export with Nanoda. Its policy rejects undeclared axioms.

## Checked result

A clean clone at `85d51c3e67d01abb54cb7796d01cb7b4464e27f8` started and ended clean. Host Lean was 4.36.0, arm64-apple-darwin24.6.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. All 24 audits matched. Both kernels accepted the export. Nanoda checked 2,140 declarations. SHA-256 of this export was `4b7d981006ed223e81214e019fcea1877fa3510cba73348a306e767035b53b9c`. The digest identifies this run. Acceptance does not depend on export ordering.

* [Independent.noBeta](../standalone/Result.lean#L23), [noBetaEta](../standalone/Result.lean#L27), [noExtensional](../standalone/Result.lean#L31), [pointed](../standalone/Result.lean#L35) and [the equation](../standalone/Evaluate.lean#L105) use exactly propext, Classical.choice and Quot.sound.
* [Syntactic separation](../standalone/Head.lean#L226) and the infinite trace use propext and Quot.sound. The syntax proof uses no choice.
* The singleton model, rejection of a free variable as closed, reduction under a binder and open η example use no axioms. The negative control K versus I uses propext and Quot.sound.

The verifier also rejected three altered reports in a local negative test. One omitted a required root, one added an undeclared axiom, and one removed an expected axiom.

The [model](../standalone/Model.lean#L16) separates interpretation from the [order](../standalone/Order.lean) and [application](../standalone/Machine.lean). The carrier has an arbitrary universe. Families of the carrier's universe suffice because subsets have that size. The proof also reindexes other families by their ranges. Membership in the exact theory quantifies over all closed pairs and all environments. No restriction to term-generated environments is used. The review covers the mathematical reading separately from kernel acceptance.

## Paper

[PDF](../research/claims/TLCA22.pdf) · [Main argument](../research/claims/C004.md) · [Syntax appendix](../research/claims/C003.md)

For a new rendering, install ReportLab (tested with 4.4.9), then run `python3 research/render_paper.py /path/to/dejavu` with a directory containing the regular and bold DejaVu Sans and Serif TTFs and DejaVuSansMono.ttf. This step is separate from proof checking. The PDF links to the checked Lean revision. The six pages comprise five pages of mathematics and a one-page syntax appendix.
