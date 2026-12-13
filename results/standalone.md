# Standalone proof verification

This record covers the earlier standalone proof. See the [current check](../results/context.md) and [new reviews](../reviews/context.md).

13 December 2026 · [initial clean run, 85d51c3](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/85d51c3e67d01abb54cb7796d01cb7b4464e27f8/standalone) · [24 roots](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Audit.lean) · [local transcript](standalone.txt)

## Reproduce

Install Python 3.11 or later and the official Lean 4.36.0 release. Put lean or its elan shim on PATH. With elan the included toolchain file selects the release in the isolated build. From a source checkout run

```sh
python3 standalone/check.py
```

For the Mac layout used in this review, the default shell selects older versions. This one command selects the installed tools for this run only.

```sh
PATH="$HOME/.local/share/lean/4.36.0/bin:$PATH" python3.12 standalone/check.py
```

The [checker](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/check.py) copies the listed Lean sources and two configuration files to a new temporary directory. It sets LEAN_PATH to that directory and builds in dependency order with warnings fatal. All project imports start at Std and local sources. No Lake package, Mathlib download, cached project object or file in the earlier formalization is required. The command also works with only [this directory](../standalone). The verifier checks the source list, allowed imports and exact axiom set of each listed root. It exports the transitive proof dependencies with leanexport, replays them with leanchecker in a fresh process, then checks the same export with Nanoda. Its policy rejects undeclared axioms.

## Checked result

A clean clone at `85d51c3e67d01abb54cb7796d01cb7b4464e27f8` started and ended clean. Host Lean was 4.36.0, arm64-apple-darwin24.6.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. All 24 audits matched. Both kernels accepted the export. Nanoda checked 2,140 declarations. SHA-256 of this export was `4b7d981006ed223e81214e019fcea1877fa3510cba73348a306e767035b53b9c`. The digest identifies this run. Acceptance does not depend on export ordering.

* [Independent.noBeta](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Result.lean#L23), [noBetaEta](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Result.lean#L27), [noExtensional](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Result.lean#L31), [pointed](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Result.lean#L35) and [the equation](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Evaluate.lean#L105) use exactly propext, Classical.choice and Quot.sound.
* [Syntactic separation](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Head.lean#L226) and the infinite trace use propext and Quot.sound. The syntax proof uses no choice.
* The singleton model, rejection of a free variable as closed, reduction under a binder and open η example use no axioms. The negative control K versus I uses propext and Quot.sound.

The verifier also rejected three altered reports in a local negative test. One omitted a required root, one added an undeclared axiom, and one removed an expected axiom.

The [model](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Model.lean#L16) separates interpretation from the [order](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Order.lean) and [application](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Machine.lean). The carrier has an arbitrary universe. Families of the carrier's universe suffice because subsets have that size. The proof also reindexes other families by their ranges. Membership in the exact theory quantifies over all closed pairs and all environments. No restriction to term-generated environments is used. The review covers the mathematical reading separately from kernel acceptance.

## Linux replay correction

The [first Linux run](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/actions/runs/49053019727) compiled the proof, then could not launch leanexport. The local shell exposed the whole release directory. The runner put only elan's launchers on PATH. The [current checker](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/check.py) obtains the release directory from `lean --print-prefix` and uses that installation's leanexport, leanchecker and nanoda_bin directly. No Lean source, axiom expectation or kernel policy changed. [Issue 6](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/6) records the repeat check and final revision.

## Dependencies and shared ideas

The mathematical result belongs to [Peng](https://hexagonmath.org/pdf/2612.01328v1). Independent here means that every needed lemma has a proof in this development. Reading Peng influenced the choice of obstacles, the finite tests and the loop. No claim of independent discovery follows from the import audit.

| Step in Peng | Corresponding standalone argument |
| --- | --- |
| §2 and Proposition 5.3 | Derive the normalized code from β and ξ. The paired test for monotonicity and the directed-limit argument share Peng's strategy. |
| Lemmas 2.1 and 2.2 | Two bounds K and S plus idempotence suffice. The proof constructs stable first choices, uses first failures to obtain infima of small points, and projects ambient bounds by application. |
| Lemma 3.1 and §3 | Direct finite tests in D give compact separation. Two-valued tests prove hereditary compactness and stabilization without a principal complete lattice or finite lower-set theorem. |
| Lemma 4.1 and Proposition 4.2 | The two codes and the disconnectedness contradiction have precedents here. [The diagonal](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Cone.lean#L18) uses the cut t t ≤ c and returns t t on the overlap. This removes the maximal disjoint family, Zorn step and need to find a least element of each cone. Classical choice is still used elsewhere. |
| Lemma 5.1 and §5.2 | A separate comparator on Scott numerals and a two-argument guard replace the depth numerals and guard. The [stage predicates](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Clock.lean#L30) test earlier states inside one fixed closed invariant. They require neither a closure of each tail nor a tail lemma. |
| §5.3 and the syntax library | The pair here is T K versus T I. [Indexed parallel reduction](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/standalone/Parallel.lean) proves the diamond and reflects weak-head termination for the de Bruijn syntax in this directory. |

All comparisons refer to the [pinned preprint and source notes](../sources/README.md). The proof does not address the omega-rule complexity theorem.

## Paper

[PDF](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/research/claims/TLCA22.pdf) · [Main argument](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/research/claims/C004.md) · [Syntax appendix](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/research/claims/C003.md)

For a new rendering, install ReportLab (tested with 4.4.9), then run `python3 research/render_paper.py /path/to/dejavu` with a directory containing the regular and bold DejaVu Sans and Serif TTFs and DejaVuSansMono.ttf. This step is separate from proof checking. The PDF links to the checked Lean revision. The six pages comprise five pages of mathematics and a one-page syntax appendix.
