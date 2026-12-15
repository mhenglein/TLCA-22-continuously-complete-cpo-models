# Checks for the finite spectrum investigation

14 December 2026 · [A040](../research/approaches/A040.md) · [Scope and independent readings](../reviews/omission_rank.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174)

**The general inequality and spectrum remain open.** These checks support the reductions, special cases and counterexamples to stronger assertions. The first undecided interval under the model hypotheses remains 111–126.

## Formal checks

The final [standalone transcript](omission_rank_lean.txt) uses the standalone sources committed at `64e3f5440abb714956573d495e3e8401696ae9f5`, tree `3432f53722d7373e15d0dec570f16d08ea4f8672`. The tree is unchanged through the [working evidence revision](#direct-controls). With the pinned tools available, run `LEAN_NUM_THREADS=1 python3 standalone/check.py`. The checker uses fresh build directories. It compiles the standalone proof, compares each axiom report with its exact policy, exports the audited declarations and checks the export with both the Lean kernel and Nanoda.

| Added scope | Commit | Exact axiom checks | Declarations checked by Nanoda |
|---|---|---:|---:|
| [Uniform count and models](../standalone/OmissionRank.lean) | `7eb6f6b` | 1,076 | 6,773 |
| [Graph condition](../standalone/OmissionGraph.lean) | `36856bc` | 1,094 | 6,812 |
| [Single winners](../standalone/OmissionWinners.lean) | `c9fc6c9` | 1,148 | 6,971 |
| [Loss two and model obstruction](../standalone/OmissionTwoModels.lean) | `f5da6b6` | 1,248 | 7,116 |
| [Two losses and forced answers](../standalone/OmissionTwoTreeAssignment.lean) | `b0cc1c6` | 1,323 | 7,242 |
| [Ordered questions](../standalone/OmissionOrder.lean) | `64e3f54` | 1,345 | 7,285 |

These are cumulative PASS counts. The final version used Python 3.12.4 on arm64 macOS and Lean 4.36.0 release `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Only propositional extensionality, quotient soundness and classical choice are permitted. There were 1,051 checks before the work here. No theorem in this table assumes the proposed all-ranks bound without making that premise explicit.

- The SHA256 of the final export is `6f4e061d9080d20c72644f0c58ce56d0bf773658a5f63653f06dd8adc05b8c54`. The transcript SHA256 is `7b0d3228282a9defd6246ece846c4f6998948f0a21aba7cbe340904b42b9d971`.
- An intermediate export omitted all 54 new single-winner roots even though the exporter exited with status zero. **FAIL** for that run. [The repair](../notes/2026-12-14-omission-winners.md#formal-scope-and-audit) and [negative test](omission_rank_export.py) prevent treating that diagnostic as success. The table uses the corrected export.
- The [two-loss audit](../notes/2026-12-14-omission-two.md#formal-proof-and-audit), [tree audit](../notes/2026-12-14-omission-tree.md) and [order audit](../notes/2026-12-14-omission-order.md) identify the individual source revisions and read back their predicates. The final report has one entry per checked name.

## Direct controls

At `0808b4dc4fd2040905aaf1f6a809233e14cc1289` the A040 record includes 43 Python controls and their expected transcripts. Each note gives its input family, seeds where applicable, limits and the boundary of the conclusion. Run `python3 -B results/omission_rank_NAME.py` from the repository root, replacing NAME with the suffix, and compare with the adjacent `.txt`. Keep assertions enabled. The exporter control requires the pinned formal tools. [SHA256 manifest](omission_rank_sources.sha256) covers these files, the relevant working notes and the new Lean sources and audit files. To compare bytes run `shasum -a 256 -c results/omission_rank_sources.sha256` on that revision with the manifest present.

The checks were made as the investigations progressed. The six scripts assembled from component checks for [tiling](omission_rank_tiling.txt), [three losses](omission_rank_three.txt), [sparse lists](omission_rank_sparse.txt), [matroids](omission_rank_matroid.txt), [candidate intervals](omission_rank_candidates.txt) and [exterior projection](omission_rank_spectral.txt) were also checked in their combined forms at that revision. All six exited zero with byte-identical transcripts.

The latest [tournament check](omission_rank_marks.txt) calculates the weighted sum directly for all maps through four vertices, reducing upper maps by fibre partitions. It separately checks 25,437 payments in two examples and 480 samples with seed 1742201. The [two-loss falsification](omission_rank_skewcheck.txt) checks the complete 21-state transition graph and the actual rank-six contraction by symmetry in its 21 fixed labels. These two arguments are ordinary mathematics with finite controls. The Lean proof of the two-loss count is independent of this later failed weighted test.

The repository's infrastructure and experiment runner has a different scope from these per-note scripts and from the standalone kernel audit. A successful infrastructure check by itself establishes no mathematical result.

At `79c32c28e4ea402812d2a4babc7ecedd60063e88` a clean `python3 -B scripts/reproduce.py --output DIR` run on Python 3.12.4 returned infrastructure PASS and gate PASS. Both commands exited zero. It recorded zero research experiments scheduled, research NOT_RUN and formal NOT_RUN, giving the overall scope INFRASTRUCTURE_ONLY. SHA256 of that run's `receipt.json` was `d763c48c6354e827fddfffb9d14cc37340f885ed982beef9cdebd8cc8838e5a8` and of `checks.json` was `ac933daddb9688754fd985de909c786425b37b28a8632d3780fc019202007bd3`. The receipts include run-specific data.

## Seven further controls through d3cef0a

The [supplemental manifest](omission_rank_supplement.sha256) contains seven notes with their programs and transcripts. This brings the total to 50 controls. Run `shasum -a 256 -c results/omission_rank_supplement.sha256` for the additional files.

* [Triangle](omission_rank_triangle.txt) and [empty input](omission_rank_empty.txt) test the projection count and its exceptional inputs. An example has 624 traces at four triangles, refuting a proposed lower bound of 625. The corrected lower bound of 558 still suffices there.
* [Slices](omission_rank_slice.txt) test separation on consecutive layers, including failing sections.
* [Feedback](omission_rank_feedback.txt) enumerates small simultaneous choices. [Scalar](omission_rank_scalar.txt) checks the affine argument and separates a small relaxed table from its much larger monotone realization.
* [Variation](omission_rank_vary.txt) checks all 4,096 binary triples. All 4,080 satisfying the deletion criterion pass the direct tree test, including 3,592 cyclic systems. Twelve ternary cases also pass.
* [Transfer](omission_rank_transfer.txt) checks 8,192 lifted intervals across eight tournaments. This is a finite test of the point extension used in the [ordinary proof](../notes/2026-12-14-omission-transfer.md). It gives no general lower bound by itself.

At `69e89e4ebb07c0778455f4bb35c0d958da4b8819` the clean archive matched all 164 files then covered by the two lists. A clean run of `python3 -B scripts/reproduce.py --output DIR` on Python 3.12.4 gave infrastructure PASS and gate PASS, both commands exiting zero. Scope was INFRASTRUCTURE_ONLY with zero experiments scheduled, research NOT_RUN and formal NOT_RUN. SHA256 of receipt.json was `82215b11bc30808aee21255ab6f0818ecec4423f132b685ae1a9b6b917710503` and of checks.json was `ac933daddb9688754fd985de909c786425b37b28a8632d3780fc019202007bd3`. This precedes the separately checked transfer and handoff records. The standalone tree remains `3432f53722d7373e15d0dec570f16d08ea4f8672`.
