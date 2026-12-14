# Verification of counting omissions

14 December 2026 · [C030](../research/claims/C030.md) · [A038](../research/approaches/A038.md) · [Reviews](../reviews/avoidance.md) · [Integration and public verification](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174)

## Lean

A clean clone of the [proof commit](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/51a163068c7564d8598df2b3ade2f1f1f6d13c16) used Python 3.12.5, one Lean thread and the arm64 macOS Lean 4.36.0 release `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The standalone tree is `8c53f090c6d9487762be46bb7fbe782237554c34`. The [transcript](avoidance.txt) includes **1,025 exact axiom sets**, 29 added here. The default Lean kernel accepted the fresh export and Nanoda checked **6,690 declarations** without errors. The six new declarations Row, Sub, Site, insertAt, erase and Free depend on no axioms. The remaining 23 new declarations use propositional extensionality, classical choice and quotient soundness.

- [Data](../standalone/BoundaryLift.lean#L60) assumes an ordinary extensive monotone proper assignment G on short inputs, including every witness there. It requires the displayed separation, size and containment relations on the witnesses and their two distinguished subsets. To read list counts as cardinalities use a complete list of labels without repetitions. The abstract conditions do not assert that the listed subsets are immediate predecessors. They include the precise relations the proof uses.
- [Fixed inputs](../standalone/BoundaryLift.lean#L89), [uniqueness](../standalone/BoundaryLift.lean#L95), [activation](../standalone/BoundaryLift.lean#L117), [ordinary inputs](../standalone/BoundaryLift.lean#L127), [the local formula](../standalone/BoundaryLift.lean#L136), [monotonicity](../standalone/BoundaryLift.lean#L146) and [properness](../standalone/BoundaryLift.lean#L199) cover arbitrary short inputs. [Forced](../standalone/BoundaryLift.lean#L216) identifies the value of a short witness as the complement of the intersection of the two omitted sets and the union of the two selected values. For the paper construction all other immediate subsets contribute only subsets by monotonicity.
- [Retention](../standalone/BoundaryLift.lean#L249) uses a reserve disjoint from all witnesses with size greater than the cutoff a and less than r−a. The old input is also disjoint from all witnesses and adjoining the reserve leaves its ordinary value unchanged. [Transfer](../standalone/BoundaryLift.lean#L303) sends a free set of size strictly between a+2 and r to a free set of G, using the no-repetitions hypothesis and t ≤ a. For G in the paper this implies every label in the free set belongs to K.
- Constructing the witnesses by packing, verifying these hypotheses for the whole family, counting exceptional values, the product arguments, the entropy estimate, the two reductions and the application to models are ordinary mathematics. No end-to-end spectrum proof is claimed. The [Lean bound](../standalone/EndpointBound.lean#L76) is through 56, the [paper bound](../research/claims/C028.pdf) through 110.

## Direct tests

[Code](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/92d5b93ba524b9221c071c174c7f5535cbaf6580/results/avoidance_control.py) · [Results](avoidance_control.txt). The tests are deterministic. They do not search arbitrary maps for a minimum.

1. Twelve products of cyclic triangles and identity coordinates give 28,761 short inputs. Test value counts, each label's omission count, all one-step inclusions and the bound on sizes of free sets.
2. With two disjoint witnesses at rank six, exhaust all 27,896 short inputs on 21 labels. Test the predecessor inclusions and properness, the fixed layer, both unions, all five rule cases, retention of all 99 ordinary values and the absence of free five-sets. There are 369 values. Testing the enlarged input gives a full value. Equal extra omissions spoil one forced union. Two witnesses with excessive intersection share a large nearby input.
3. For rank eight on 357 labels take affine lines over the field of order seven. Check all chosen witnesses and 2,499 immediate predecessors, trigger extensions and all 399 ordinary values. This test checks selected inputs. The smaller local cutoffs here and in (2) test the rule outside the large numerical parameters of the paper.
4. In the four-coordinate identity extension at rank seven, check 247 short inputs and eight predecessor unions, including four omissions among the new coordinates. In Example 4.3 and its square check every short input, all free sizes, omission counts and the twelve forced unions for the square. At rank eight, 300 < 312 rules out half the actual number. It exceeds 128, the absolute count sought in the first-failure projection.
5. [Puncturing check](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/92d5b93ba524b9221c071c174c7f5535cbaf6580). For each of 64 words and 575 targets of sizes one through three, test the resulting length, disjointness and containment. The targets can include unselected letters, two old labels and one reserve. All nine pairs of target size and possible intersection size occur.
6. Use exact integers to check the binomial estimates, packing and final inequalities at 20 parameter pairs. Check the largest extra pool remainder at t = 4, 5, 12. These are arithmetic controls for the paper proofs.

## Publication

The [eight-page edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/fff8462186542101c112a142c9c054e6c18331bd) adds one paper to the [preceding collection](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/4b202e3f7d455f862565faf71945c82c2b38d8bb/research/claims). The [first revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/945a88129bd2f53874faa29d6304d9eff7ad6681) adds two explicit inequalities. The [final revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/045d7f7094435a5f0bfdfe05147a8ad366adb0f2) specifies deletion of letters lying in the target and any remaining positions needed. Tectonic 0.17.0 rebuilt all 25 PDFs and the ZIP from clean source with no warnings. All matched byte for byte. Both revisions of the new article built identically from separate clean clones and their unpacked archives. The 24 unchanged PDFs were compared to the clean build. All 27 earlier ZIP entries remain unchanged. The package now has 25 editable articles, one style, build instructions and the build script.

I inspected all eight rendered pages, then compared the rendered images and inspected all changed pages, 3, 5 and 7 in the first revision and 3 and 8 in the last. The final version retained all 21 initial targets. Pages 1–2 state the question, test and model assumptions. Pages 3–4 give the rule, counterexample to changing the trigger, and start of the product proof. Pages 5–6 contain the two estimates and the averaging limitation. Pages 7–8 contain the example, formal scope, reproduction steps and sources. The [publication check](publication_check.py) covers 170 A4 pages and 680 targets counted per paper, including 217 retained and 441 Lean links. The new paper has 22 targets, 11 to Lean. All paper links in README and 28 archive entries passed.

| Artifact | SHA-256 |
| --- | --- |
| [BoundaryLift.lean](../standalone/BoundaryLift.lean) | `73bd43f7276853eaa8f941c2fb91dfd3288c5b866437df94fd7eff3bf3453cda` |
| Lean export | `df3a22da21093664b758c0c11e0d629408992504342794be7e455f22f2f8e104` |
| [Replay](avoidance.txt) | `529d232df4e36236659aeaa911c3054b6f8a65676b20f6b099b06bf98e53ad56` |
| [Controls](avoidance_control.py) | `41add55432dc94718a097174df58d3cd35823ca2d809d051fd0797c499cdebc5` |
| [Output](avoidance_control.txt) | `326d96739e4cc36d53b8e4e09d3a72afbff2c4502412bf8f0a5a035d63f0fce9` |
| [C030.tex](../research/claims/C030.tex) | `8aec8275e33e49889ccba7d543abc2661a428aabf32e59dcdae5a4ebc1144b87` |
| [C030.pdf](../research/claims/C030.pdf) | `8e91b574faa8e93014715190757b884f1e7d1f221a996718590e87bb64fb57a2` |
| [Source package](../research/claims/TLCA22-sources.zip) | `92b0cd3d784ce96c52c6c4d5709e51e6fd02e2779f6f02fbd125d8bcf3372ea4` |

## Clean reproduction

Use a fresh checkout of the integration revision, Python 3.12, Lean 4.36.0, Poppler and Tectonic 0.17.0. Omit `--cached` on the first build if the TeX resources are absent. The [base checks](../scripts/reproduce.py) cover infrastructure. The standalone command checks proofs separately.

```sh
set -eu
out="$(mktemp -d /tmp/TLCA-22-avoidance.XXXXXXXX)"
LEAN_NUM_THREADS=1 python3 standalone/check.py
python3 -B results/avoidance_control.py > "$out/direct"
cmp "$out/direct" results/avoidance_control.txt
python3 research/render_paper.py --cached --output "$out/papers"
cmp "$out/papers/C030.pdf" research/claims/C030.pdf
cmp "$out/papers/TLCA22-sources.zip" research/claims/TLCA22-sources.zip
unzip -q "$out/papers/TLCA22-sources.zip" -d "$out/src"
python3 "$out/src/render_paper.py" --cached C030 --output "$out/zip"
cmp "$out/zip/C030.pdf" research/claims/C030.pdf
python3 results/publication_check.py
python3 scripts/reproduce.py --output "$out/receipt"
```
