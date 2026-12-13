# Checking the count of shared outputs

13 December 2026 · [Paper](../research/claims/C021.pdf) · [Source](../research/claims/C021.tex) · [Approach](../research/approaches/A028.md) · [Readers](../reviews/complement.md) · [Public release](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/113)

## Clean formal check

[Proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/ec9516d8fba9e208b12bc338fa721b7d71d66043) `ec9516d8fba9e208b12bc338fa721b7d71d66043`, standalone tree `19ea95391fd0c243856488bb6d9e0daae424f9a2`. Lean 4.36.0, revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, on arm64 macOS. Python 3.12.5, one Lean thread, no external Lean libraries. Use the pinned release on PATH. Run from the repository root.

```sh
unset LEAN_PATH
LEAN_NUM_THREADS=1 python3 standalone/check.py
python3 results/complement_control.py | cmp - results/complement_control.txt
```

A clean source clone stayed unchanged. [Transcript](complement.txt) PASS, 823 exact axiom sets, Lean default kernel accepted the export, Nanoda checked 6,095 declarations. Export SHA-256 `dadcf72d38ca6ba2c505b18c618c78446134308dd3b957bd15ceec987ab59965`. Transcript SHA-256 `664aed64e8827427aa22c8e23c149abfcb76f8f19500ca05b6d2cab147ff459c`.

The [eight additional roots](complement.txt#L825-L832) use no axioms for Simultaneous, Varies, binary and controls. The proofs last, two and regular use propositional extensionality, classical choice and quotient soundness. The proof clash uses propositional extensionality and quotient soundness. [SharedOutputs](../standalone/SharedOutputs.lean) proves conditional steps in Lemma 2.2 and §4. The representation corollary in [C021](../research/claims/C021.md) is on paper. The earlier [end-to-end representation bound](../standalone/EndpointBound.lean#L68) is unchanged.

## Falsification tests

[Code](complement_control.py) · [Output](complement_control.txt). Use Python with assertions enabled. These checks are separate from the proof and have no search cutoff or random seed.

- Compute the weights from the selected rows using exact fractions. Generate the five-class weight by enumerating subsets of the five classes. Check all eight label counts, the exceptional cases, the intersection contradiction and the larger allowance at 61. This is a numerical check of the deduction and says nothing about existence at 61.
- At budget 61 on nine labels, check the four scaled weights and the possible numbers of blocks, extra positions and deficits. Fix a full block and two disjoint-from-it full blocks by relabelling. Enumerate all fourth blocks and smaller endpoint sets. The eight cross pairs would require at least four nonfull blocks. The argument in §5 allows at most two.
- On eight labels, keep empty and singleton inputs fixed. At larger inputs adjoin the successors of the labels of two disjoint directed triangles. The other two labels have no successors. Check all 219 inputs and 792 immediate inclusions, the absence of a free five-set and all 18 ordered choices in the complement argument. For every choice of two further distinct singleton projections in addition to the initial row, the check finds a distinct row at a doubleton. The paper only requires a fourth row through size four. The table has 99 outputs.
- On twelve labels group the eleven partners of a central label into two groups of four and three singletons. Orient a tournament on the eight grouped labels using differences 1, 2, 4 modulo seven and break the one tie from 0 to 7. For each nonsingleton nonempty input add the center and within-group out-neighbors. If the center was present, complete any touched group. If the three singletons were present, also add across-group out-neighbors. Check all 1,586 inputs and 6,744 immediate inclusions. There is no free five-set. The five possible omission counts are 1, 1, 1, 4 and 4. All 16 choices of representatives are checked. This table has 364 outputs.
- For the identity on eight labels all 56 five-sets are free. The no-free-set argument does not apply.

Every inclusion between short inputs is a chain of immediate inclusions. These finite assignments test the local hypotheses. They are not asserted to realize any first missing size.

## Publication check

[Revised article](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/618317c4ddf772fa9c64d189e853101f607259b1) `618317c4ddf772fa9c64d189e853101f607259b1`. The new seven-page paper replaces the [initial six-page draft](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/8d2c3d1e31927d286cfb6fba6b7e507d58352a0f) on the working branch. All conclusions and all 15 link targets of that draft remain. Section 3 now derives the six-partner bounds and makes clear that a fourth distinct value through size four suffices. Section 4 separates the positions in the cost calculation. Section 5 adds the nine-label exclusion at 61. The fifteen previously published articles have identical TeX and PDF files. All 18 entries in the preceding archive are unchanged.

Use Python 3.11 or later, Tectonic 0.17.0 and Poppler. The publication check requires a full Git history. With a preloaded TeX bundle run

```sh
python3 research/render_paper.py --cached
python3 results/publication_check.py
python3 scripts/check.py
python3 scripts/reproduce.py --output "$(mktemp -d /tmp/TLCA-22-complement.XXXXXXXX)/receipt"
```

[Build instructions](../research/claims/BUILD.md) include first-time and standalone builds. An interrupted packaging attempt stopped before producing the revised archive. A complete sequential build from a clean source clone then reproduced all 16 PDFs byte for byte. A fresh extraction of the new source ZIP and `python3 render_paper.py --cached C021` reproduced the new PDF exactly. All seven pages were inspected as images. No significant warnings, missing glyphs or broken references. The publication check found 99 pages, 482 external targets counted per article, 217 earlier targets retained from the original comparison and 340 Lean references. It checked all 19 source package entries and the README links to all papers. The reference checks verify repository targets, not the availability of all third-party sites.

- C021.tex SHA-256 `dc3c5a43e39c7a966d0c7bc545d8a513dacf503972ed08dd5172c10d17964502`
- C021.pdf SHA-256 `a883a874735decd53e8a999012894e18c11eacaac5db7936a3a4e589a6243c9e`
- ZIP SHA-256 `6a62900bf9e8a8781423ca071b7663adbfc358508833a745cc3580c9bf2ccd60`

The [integration record](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/113) collects the final SHA, infrastructure reproduction, separate proof replay and public readback. The registry and repository tests check research records and tooling, not mathematical validity.
