# Verification of overlapping failures

14 December 2026 · [C029](../research/claims/C029.md) · [A037](../research/approaches/A037.md) · [Independent readings](../reviews/common_core.md) · [Release and public readback](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/166)

## Lean and scope

The [proof](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/bb9c23ad1a81c8c196bb698a2a595a03c8d5855b) adds 27 audited declarations. In a clean clone of that revision I used Python 3.12.5, one Lean thread and the official arm64 macOS Lean 4.36.0 release `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [log](common_core.txt) gives **996 exact axiom sets**. Lean's default kernel accepted the fresh export and Nanoda checked 6,610 declarations without errors. The standalone tree is `874129f346f66fd129b93e50a713dfe18aab19ee`. The only permitted axioms are propositional extensionality, classical choice and quotient soundness.

- The [assignment](../standalone/CommonCore.lean#L38) represents two flags and sets of four kinds. The core labels, partners and holes are separate copies of one index type. The basic construction has X = T, R = J and a = d. [Extensivity](../standalone/CommonCore.lean#L46) and [monotonicity](../standalone/CommonCore.lean#L49) need no axioms. The latter assumes that the given map increases with inclusion.
- [Properness](../standalone/CommonCore.lean#L90) assumes contractivity, a positive core length and the bound on sizes of inputs with empty output. It applies to mixed inputs as well. Entries in the two lists count with multiplicity. Use complete lists without repetitions to recover ordinary sizes. [Shortness](../standalone/CommonCore.lean#L128) and [recovery](../standalone/CommonCore.lean#L142) cover the encoded inputs. The [trace](../standalone/CommonCore.lean#L215) and [exclusion](../standalone/CommonCore.lean#L221) use a core member.
- [The equivalence for lists](../standalone/CommonCore.lean#L234) assumes a monotone contraction fixing the full set and differing from the identity. A list covering the entire image has length at least n+1 exactly when a list covering the encoded values must have length at least n. Both statements quantify over all covering lists and permit repetitions. A proper nonempty input already supplies the empty output because of [an erased singleton](../standalone/CommonCore.lean#L160). Only the top must be restored. The trace uses propositional extensionality and quotient soundness. The comparison, properness, shortness, recovery and exclusion use all three allowed axioms.

The cover argument, the conditional bound at general rank, its optimality, reduction to a top-fixing map, the Theorem 4.2 modifications and the transfer from the uniform bound use ordinary proofs. The [end-to-end Lean implication](../standalone/EndpointBound.lean#L76) reaches 56. [C028](../research/claims/C028.pdf) reaches 110 on paper.

## Direct tests

1. [Assignment checks](common_core_control.py) · [output](common_core_control.txt) · [revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/07f655c3b8d60c0eb1731953e28be6e5ed8d9d4f). The script checks every short input of 111 sharp examples, 427,755 inputs in all. It enumerates all 216 monotone contractions on three labels using the earlier [generator](chain_control.py). Of these, 124 are nonidentity maps fixing the full set. Allowing each budget from actual loss through two gives 199 embeddings, with 200,689 inputs. The misplaced partner forces the full value on a mixed input of size five at rank six.
2. [Tests without large free sets](common_core_free.py) · [output](common_core_free.txt) · [revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/8fd07c9d2b9459d52ac3317b198a48c93b0459ce). Before the final coatom modification, take d = 7, 8 and s = d+2. The contraction erases inputs of size at most d and fixes larger ones. At the two largest input sizes, test all core patterns with zero or one input partner, the two distinguished labels, counts inside and outside the three-element set, the partner's corresponding hole if present and the remaining hole count. There were 854,115 representative inputs at ranks 18 and 20 and 381,780 tests for a recovered deletion. Also check the entire encoded family and the largest listed inputs. Replacing the residues 1, 2, 4 by 1, 2, 3 forces the full value at both ranks.
3. [Coatom checks](common_core_coatom.py) · [output](common_core_coatom.txt) · [revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/2c930f91d4f7ca668df281c21a7d3af52897227f). Across twelve parameter pairs, test 14,964 nonempty partner patterns. At each of 516 distinct witness inputs within the respective assignments, check absence of the designated label after all inherited insertions. There were 13,114 immediate subsets counted with multiplicities. The earlier all-partner rule fails on every designated partner omission. The test checks the changed rule on the affected witnesses and the recovery of a partner after deletion. The other input types are covered by the proof.

These controls check the specified examples. They do not search for a smallest assignment, classify all possible outputs or decide the spectrum.

| Artifact | SHA-256 |
| --- | --- |
| [CommonCore.lean](../standalone/CommonCore.lean) | `a4fc825a02e30f1a6f216e1ca80b758bcf9c3a236f9040907f3b4ac1c608dadc` |
| Lean export | `24a21a98f026b5d2d07c5aeecb8810690b6ee906042430aebaefce4422fcc250` |
| [Audit and replay](common_core.txt) | `305e77d25a3818eeec9b89be4c26cf5817536a5f2376669d321ae6d167ef7e99` |
| [Assignments](common_core_control.py) | `460c2c4a91b28f7a94decdd845b7511196e946b27cd10ad2e8a5c6e1d57af949` |
| [Assignment output](common_core_control.txt) | `3104edabbb13bb79efcaac9ae77e3f6d065854e9d87013834ecce869b934a74b` |
| [Deletions](common_core_free.py) | `fb3020a5b9cfa52ad5ecea20ad6bcd94cd98459a34370451cc092dae722a8659` |
| [Deletion output](common_core_free.txt) | `03c409ffdb586eddee567f66bb89b8b725dff2a82b69d5a3afb4c815c9f7917b` |
| [Coatoms](common_core_coatom.py) | `8500762878d0a3f1b2a34f0da1bb04163eb11c736985f462b40294eae3f8e1b0` |
| [Coatom output](common_core_coatom.txt) | `ff11457d8ad02f2bb97063de34296de631d376495c93061edb7cc6d051e36384` |

## Publication

The [first six-page draft](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6ee9fa4fbe5ed75a4dc247fea4bd238478e71a5b) added one article to the [previous edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/9206f730f01660450025d9ee73d83864aba31eab/research/claims). Tectonic 0.17.0 rebuilt all 24 papers and the archive from clean source. Every PDF and the ZIP matched. The [eight-page draft](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/2c8871ebec217bbfda31f2a251af9785bb64f366) added Theorem 4.2 and Example 4.3, retaining all 18 earlier targets and adding four. The [revision after review](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/41a87b7fe74817e8fa920eb837a69a78d98b431b) expands the loss argument and adds Remark 4.4. The [final version](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/fd2b61e15adbe20f5e5cc6048fe4b79f84742f41) gives the product and insertion formulas, the number of omitted core labels and the rule on inputs without partners. Both revisions retain all 22 targets. Each eight-page edition built without warnings from a fresh clone and from its unpacked ZIP. The two PDFs for each revision matched the tracked PDF. All 26 earlier ZIP entries and all 23 earlier manuscripts and PDFs remain unchanged.

I inspected all pages of C029 through the revision adding Remark 4.4. I compared all page images in the last revision. Pages 1–5 matched pixel for pixel and I inspected the changed pages 6–8. In the current edition pages 1–2 state the hypotheses and bounds, pages 3–5 give the counting and lift arguments, pages 5–7 give the restrictions, limitation and model consequence, and page 8 covers the formal scope and references. The [publication audit](publication_check.py) covers 162 A4 pages with 658 targets counted per paper, including 217 retained from the original audit and 430 Lean targets. C029 has 11 Lean targets. The audit checks 27 ZIP entries and all paper links in README.

| Artifact | SHA-256 |
| --- | --- |
| [C029.tex](../research/claims/C029.tex) | `51dad6ce6078ada1d3922e94e5c3c9d30546f99e375550d04297ab493aaa394d` |
| [C029.pdf](../research/claims/C029.pdf) | `fb32e0c05e6d9eef93e591c7a58d26e7d3c44751f05404f885747215f572bfc9` |
| [Source package](../research/claims/TLCA22-sources.zip) | `a854c04c9d684c0218819f4ab81039afe03ebe524345ae3c3c36d12d893cc064` |

## Clean reproduction

Use a full clone with Python 3.11 or later, Lean 4.36.0 and its tools on PATH, Poppler and Tectonic 0.17.0. Omit `--cached` on the first paper build if the TeX bundle is not cached. The last command checks the project infrastructure separately.

```sh
set -eu
out="$(mktemp -d /tmp/TLCA-22-common-core.XXXXXXXX)"
LEAN_NUM_THREADS=1 python3 standalone/check.py
for name in common_core_control common_core_free common_core_coatom
do
    python3 -B "results/$name.py" > "$out/$name"
    cmp "$out/$name" "results/$name.txt"
done
python3 research/render_paper.py --cached --output "$out/papers"
cmp "$out/papers/C029.pdf" research/claims/C029.pdf
cmp "$out/papers/TLCA22-sources.zip" research/claims/TLCA22-sources.zip
unzip -q "$out/papers/TLCA22-sources.zip" -d "$out/src"
python3 "$out/src/render_paper.py" --cached C029 --output "$out/zip"
cmp "$out/zip/C029.pdf" research/claims/C029.pdf
python3 results/publication_check.py
python3 scripts/reproduce.py --output "$out/receipt"
```
