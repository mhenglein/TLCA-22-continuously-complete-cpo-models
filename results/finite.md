# Checking the finite range and homomorphism theorems

13 December 2026 · [C010](../research/claims/C010.md) · [Proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/3a6a882898d3d6a6b7d628375cb7c534ff51ad36/standalone) · [Transcript](finite.txt) · [Review](../reviews/finite.md)

Use Lean 4.36.0 and Python 3.11 or later at the repository root.

```sh
python3 standalone/check.py
```

The script copies standard Lean sources to a new directory, checks the import order and exact module list, rejects proof escapes, builds with warnings as errors, checks the axiom sets for all audited roots, exports once and replays that export in Lean and Nanoda. No external Lean packages are used.

## Proof readback

- In [FiniteRange](../standalone/FiniteRange.lean#L12), list length bounds the number of outputs, even if there are duplicates or unused entries. Maxima and witnesses must be actual outputs. The [seven-point obstruction](../standalone/FiniteRange.lean#L109) needs no finite enumeration.
- In [Glue](../standalone/Glue.lean#L109), normalized codes use [Core.Ordered](../standalone/Core.lean#L56). The [stated specialization](../standalone/Glue.lean#L167) takes a parameterized interpretation and pointwise reflection. Fullness, directed completeness and a continuous meet operator are absent from both proofs.
- The [negative control](../standalone/FiniteControls.lean#L36) instantiates bounded and two-output representation in C009 and refutes the three- and six-output properties. [The singleton](../standalone/Result.lean#L49) is a full model. No nontrivial instance with first failure at seven is claimed.
- [RigidHom](../standalone/RigidHom.lean#L11) takes [Binary](../standalone/Context.lean) on the source. The proof uses only the lower sets of individual points and outputs 0,z. The target operation is arbitrary. For the C009 self-map, onto gives two different images. Apply injectivity and then [rigidity](../standalone/Rigid.lean#L86). The constant map to bottom passes the application law and fails injectivity.

## Evidence

A fresh local clone of `3a6a882898d3d6a6b7d628375cb7c534ff51ad36` stayed clean before and after replay. Standalone tree `3b96ed4bbf6ad9600a8d56fe9f6f6ee20f305e6a`. All 150 exact axiom checks passed. The 22 new checks include two with empty axiom sets. The other 20 use propext, Classical.choice and Quot.sound. Lean accepted the export and Nanoda checked 3,141 declarations. Export SHA-256 `3d158e4b607a042f592229fd8347404685c20aef6e57f14c71aa7cd6614bc957`.

Run `python3 results/finite_control.py` and compare with [finite_orders.txt](finite_orders.txt). The script fixes a linear extension and enumerates all possible forward comparisons with the least point fixed. It tests transitivity, the overlap condition and the shape of every failure directly. On six points 0 of 357 orders block reduction. On seven points 8 of 4,824 do, all isomorphic to the proper subsets of three labels. This counts presentations. It checks the combinatorial example only.

Render with `python3 research/render_paper.py /path/to/dejavu C010` using ReportLab and DejaVu Serif and Sans regular and bold plus Sans Mono. The three pages were inspected after rendering. All 16 distinct embedded targets matched the source. The 14 Lean links resolve to declarations at the proof revision. PDF SHA-256 `d3563804751e92efd921677d03c745c6f49b702ce4a982a5fc9b129286a891b7`.

See [issue 30](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/30) for the integration revision, repository checks and remote readback. The repository infrastructure check is separate from the standalone replay.
