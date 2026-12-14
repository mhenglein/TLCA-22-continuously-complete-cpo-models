# Verification of exceptional values

14 December 2026 · [C028](../research/claims/C028.md) · [A036](../research/approaches/A036.md) · [Readings](../reviews/one_extra.md) · [Release and public readback](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/162)

## Formal statements

The [first proof](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/9dcbbdfa10c03c5fe49bc3370b488b8e32f9bf1a) added ten exact axiom checks. The [nonempty-input proof](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/94777c3e62e33d6088175c6bb1c8ee640adb871a) added one. The final standalone tree is `9cb8d38a8bef8b4e9bbc498760f859568824bd56`. In a clean clone I used Python 3.12.5, one Lean thread and the official arm64 macOS Lean 4.36.0 release `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [complete log](one_extra.txt) reports **969 exact axiom sets**. The Lean default kernel accepted the export and Nanoda checked 6,553 declarations with no errors.

- The [propagation theorem](../standalone/OneExtra.lean#L15) uses [Table](../standalone/PrivateFree.lean#L11), inclusion of the listed traces in their indices, monotonicity of the list, the single possible exception and room to extend J. The [outside pair](../standalone/OneExtra.lean#L65) gives the two absences from the indicated missing label and exclusivity. Each uses propositional extensionality and quotient soundness.
- The [cost functions](../standalone/OneExtra.lean#L84) and [comparison](../standalone/OneExtra.lean#L126) use no axioms. They reuse the integer scale 363896953291872000. The [consequence](../standalone/OneExtra.lean#L128) assumes membership in the cost list and the average inequality. The [test at fifteen labels](../standalone/OneExtra.lean#L142) gives a row inside that list and checks that omitting its extra payment loses the strict margin. It does not claim that an assignment realizes the row.
- The [nonempty half-cube theorem](../standalone/OneExtra.lean#L155) composes the [tournament proof](../standalone/Tournament.lean) with an observation on arbitrary actual values. The observation is monotone, supported on the given list, contained in the input and nonempty on each pair. The cover is required only when the input meets the list. If the empty observation is absent from the cover, all singleton observations must be fixed. Fix one label present and project it away to count the others. This proof, the consequence and the boundary test use propositional extensionality, classical choice and quotient soundness. No other axioms occur.

The construction of the observation from actual pairs, the general lower-rank reduction, the covering, cost and multiplicity arguments and the corollary for Scott domains are ordinary proofs. The end-to-end [Lean implication](../standalone/EndpointBound.lean#L76) reaches 56.

## Arithmetic and witnesses

[The exact calculation](one_extra_control.py) uses fractions and retains the baseline formulas of [C027](repricing_control.py) except where the bounds change. For the seven-colour case with no extra it enumerates index sets directly. For seven-cover counting it retains a stronger 7u+t when available. Lean and the paper use the common lower estimate 8u on that row. The [follow-up controls](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/f84167d25c8b1546c08043f486b2555368ae6dd4) check explicitly that the six-cover calculation gives the common weaker row used by both cases in Lean. Both calculations retain optional projected rows at seven indices. They are not needed for coverage. The [1,358 comparisons](one_extra_control.txt) have minimum excess 7/88 over 110. Outside 13–19 labels it is 31/30. Each of the five older estimates under test has a nonpositive margin at some m. This identifies the limits of those estimates.

The controls build actual assignments, checking extensivity, properness and inclusion at single-label extensions. One exception forces all pair values into the output on J. Two exceptions or an index of size k−3 need not. For the outside pair the test uses only the relevant nonfree set and shows the effect of dropping exclusivity. In 34 sharp examples at ranks six to nine it compares all observed deletions with the intended set and counts actual distinct extensions. Four further tests take s = 1, λ = 2, where the half bound is one and no hypothesis at rank zero is used. These are abstract lists. Neither the examples nor the computation assert the existence of an assignment reaching 111.

| Artifact | SHA-256 |
| --- | --- |
| [OneExtra.lean](../standalone/OneExtra.lean) | `a5287ebc1ff2d5acbfe2b0f0422a7e047b8036ac2a18ed86692a15f427b57044` |
| Lean export | `15e9ea38aaf05d734f2c430aabcad14f1f134a508c183374cd4db0493a860baf` |
| [Audit and replay](one_extra.txt) | `2cf71dbe9f89bff3634b505b8cbcdc077e37f0eedf04b345fb760cfd5c68f398` |
| [Calculation](one_extra_control.py) | `38c38a02f89a91c2786b0bb6d2b819bdad02fa2e221d9d75eb40b0e419957762` |
| [Output](one_extra_control.txt) | `83301b263561608ec1e03e9060e40e4d05b698fb1e7b34220eb3671a1ad1402d` |

## Publication

The [first draft](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/3f0ac9215691a0683854eba04387903cb9f85f55) added seven pages to the [previous edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/b79b9b9781e8322f6656ce59fb3741f59d689b76/research/claims). Tectonic 0.17.0 rebuilt all 23 papers and the package from clean source. All matched byte for byte. The 25 earlier archive entries remain unchanged. The [eight-page version](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/c8a9dc60b773fe493e1839803a4da566382f7b64) added Theorem 2.3 and Example 2.4 and retained all 19 link targets, adding two. The publication check found control characters in Poppler's text for large delimiters. The [corrected edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/7da85f63ce53e9e9988361d4816c8a05bd53ddf4) expresses the same complement size as m minus the size of the union. Only page 2 changed in the rendered pages. Both revisions built without warnings from clean source and from the extracted ZIP. C028 and the archive matched byte for byte each time. The [reviewed clarification](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/b832f9e6be4e59645844b27cfdf8dd10426377f1) now spells out the monotonicity inference in Lemma 4.1. Its clean builds from source and the ZIP again matched without warnings. I inspected both changed pages, 6 and 7. The other six were pixel-identical at the inspection resolution. All 21 targets were retained. The preceding 22 articles and the build script were unchanged.

I inspected every page of the first and expanded editions, then compared every rendered page after the correction and inspected the changed page. Pages 1–3 cover the statement, list, example and exponent. Pages 3–5 give the cover proof and the first table. Pages 6–7 give the second table and comparison. Page 8 gives formal scope and references. The [publication check](publication_check.py) verified 154 A4 pages and 636 targets counted separately per paper, including 217 retained from the original audit and 419 Lean links. C028 has 21 targets including eight Lean links. All 26 package entries and all paper links in README passed.

| Artifact | SHA-256 |
| --- | --- |
| [C028.tex](../research/claims/C028.tex) | `3b4f96f8cccc2424da0c4e3bfa577c317d5898ed87ad661a9ce88b74cdb4bb0c` |
| [C028.pdf](../research/claims/C028.pdf) | `6d15da3615b9ec809645f4a95920c7e43b3bfb0986156390794cd55da9d5d8e6` |
| [Source package](../research/claims/TLCA22-sources.zip) | `7092a8d9c6cd609fbc4d11385a72250f892ee91ec49adb586fee78db6f807c1f` |

## Clean reproduction

Use a full clone with Python 3.11 or later, Lean 4.36.0 and its tools on PATH, Poppler and Tectonic 0.17.0. Omit `--cached` if the TeX bundle is not yet cached. The final command checks the project infrastructure separately.

```sh
out="$(mktemp -d /tmp/TLCA-22-one-extra.XXXXXXXX)"
LEAN_NUM_THREADS=1 python3 standalone/check.py
python3 -B results/one_extra_control.py > "$out/control"
cmp "$out/control" results/one_extra_control.txt
python3 research/render_paper.py --cached --output "$out/papers"
cmp "$out/papers/C028.pdf" research/claims/C028.pdf
cmp "$out/papers/TLCA22-sources.zip" research/claims/TLCA22-sources.zip
unzip -q "$out/papers/TLCA22-sources.zip" -d "$out/src"
python3 "$out/src/render_paper.py" --cached C028 --output "$out/zip"
cmp "$out/zip/C028.pdf" research/claims/C028.pdf
python3 results/publication_check.py
python3 scripts/reproduce.py --output "$out/receipt"
```
