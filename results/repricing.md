# Verification of common omissions

14 December 2026 · [C027](../research/claims/C027.md) · [A035](../research/approaches/A035.md) · [Readings](../reviews/repricing.md) · [Release and public readback](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/156)

## What was checked

The [standalone development](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/561cd419957e22ee2fb271215bc9489167691940) has tree `e91f9d09720dfec5b937692dee32aaec41da36bf` under `standalone`. I used a clean clone, Python 3.12.5, one Lean thread and the official arm64 macOS Lean 4.36.0 release `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [complete audit](repricing.txt) checks 958 exact axiom sets, including 18 new ones. Only propositional extensionality, classical choice and quotient soundness are permitted. The default Lean kernel accepted the export. Nanoda checked 6,532 declarations with no errors.

[Repricing](../standalone/Repricing.lean) imports [IncidenceCost](../standalone/IncidenceCost.lean) and uses [PrivateFree.Table](../standalone/PrivateFree.lean#L11). The [outside omission](../standalone/Repricing.lean#L13) uses nonfreeness. [The two partners](../standalone/Repricing.lean#L41) need both pair values to contain the complement. [The common omission](../standalone/Repricing.lean#L69) uses only the trace inclusion needed in the proof. Every actual choice has to occur on the list. It need not occur at its own index. The [exchange](../standalone/Repricing.lean#L202) uses the first witness, exact traces, monotonicity, nonfreeness of the exchanged set, listed original inputs of the maximum required size and listed inputs containing the new label with k−4 original ones. The [first proof](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6b76555d527ae0542863f0e32254c1347aa22bc5) had 957 axiom checks. The [exchange revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/561cd419957e22ee2fb271215bc9489167691940) also exposes the first witness directly in the conclusion of the common omission. The earlier numerical checks and the original witness argument are unchanged.

[The reserve checks](../standalone/Repricing.lean#L111) cover 4 ≤ j ≤ r−2 for each 7 ≤ r ≤ 11 with r < m. [Local bounds](../standalone/Repricing.lean#L148) take the smaller of some alternatives. [The comparison](../standalone/Repricing.lean#L174) uses the scale 363896953291872000 from C026 for all m from 9 through 33. [The conclusion](../standalone/Repricing.lean#L176) assumes a listed cost and the average budget. [The boundary case](../standalone/Repricing.lean#L190) gives an inhabited numerical row at m = 15. Dropping the additional gain there fails to rule out 109. It is a cost, without a claim that a table realizes it.

The paper derives the cover and complement conditions, selects and sums the positions, and passes to ordered combinatory algebras using C018. Neither the full table theorem nor its application is an end-to-end Lean result.

[The calculation](repricing_control.py) uses exact fractions. It reuses the earlier endpoint formula and subset generator, counts subsets on five and six colours directly and splits the alternatives. There are 1,258 comparisons. The [least excess](repricing_control.txt) over 109 is 3/44. Outside 13–18 labels it is 3137/2464. The finite controls check inclusion, properness, all one-step input extensions and the relevant output counts. A rank-six example with every position used on the paying and receiving values tests the full transfer for r = 7 to 11. The common omission tests at ranks 5–9 assume nonfreeness only on the specified set. For the [two exchange rules](../research/approaches/A035.md#after-exchanging-two-labels) the tests enumerate the inputs and possible second witnesses at ranks 6–9. In the first rule exactly the intended second witness works. In the second, dropping the mixed list premise allows no second witness. Another example has a free five-set and five maximum exclusive pairs through one label. The tests are deterministic. They make no assumption that a local example extends to an extremal global assignment.

| Artifact | SHA-256 |
| --- | --- |
| [Repricing.lean](../standalone/Repricing.lean) | `bc0d964007311ff621c92389a6d8ac37bc7247e91422ea468c0095a91a1280de` |
| Lean export | `220b382ae03bdcb25d112d717be045268250cab382d1bafac3c1ae9ba08366cc` |
| [Audit and replay](repricing.txt) | `e1425b9dbb0a3d5237e6e8f25d549232a08e64ef8256ee434bf51046eaa58b43` |
| [Calculation](repricing_control.py) | `12b28c79772225deb86300076dc969b888961439badf4a10041e76b251f050f2` |
| [Output](repricing_control.txt) | `1e3dc3b4c79b7f663c8dc802587c65068c50f74c4313937167d904d47a56ad52` |

## Paper and source package

[The first draft](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/9ea0832674da060dc42425be031bcf5689c2048a) adds eight pages to the [previous edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/02b2faa260b720f440d8d15ca0673b3633860419/research/claims). Tectonic 0.17.0 rebuilt all 22 articles from clean source, without warnings. Each PDF and the source package matched byte for byte. Of the 25 entries, all 24 previous entries are unchanged. Extracting the package and building C027 from it gave the same PDF. I fixed one overfull line before the first draft. A [nine-page revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/ad18011c6badcbcb4f4e288956584857a318f9f9) added the exchange, clarified the list and expanded the unequal weights argument. It retains all 22 draft link targets and adds the exchange and its tests. I rebuilt this paper from a clean clone and again from the extracted package. Both PDFs matched and the archive was reproducible. I inspected all pages of both editions. In the revision pages 1–3 give the main statement, definitions, exchange and example. Pages 4–5 cover the tournament and projection. Pages 6–7 give the free case and the second payment. The final comparison and verification appear on page 8 and references on page 9. The [final clarification](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/780010fadac374491a2d7ed98d6be4c8350a5168) adds a direct link to the first witness and states the original list condition. A further clean build from source and from the ZIP gave the same final PDF. I inspected the new statement on page 3 and checked the link on page 8. All rendered pages except page 3 were pixel-identical to the reviewed version. No preceding article changed.

The publication check caught that the paper-only commit lacked the new README links. With the updated README, [publication checks](publication_check.py) found 146 A4 pages, 615 link targets counted separately per paper, 217 retained targets from the audit baseline, 411 Lean targets, all package entries and all README paper links. C027 contributes 25 targets, including 13 in Lean.

| Artifact | SHA-256 |
| --- | --- |
| [C027.tex](../research/claims/C027.tex) | `ab78ce71930aed60f96c8bcee53b1d3e676517e91a27f57fd383f53829692094` |
| [C027.pdf](../research/claims/C027.pdf) | `324527169145af7ea3ea4e106532e423674e78f0e71cb324d919beaec2bd7157` |
| [Source package](../research/claims/TLCA22-sources.zip) | `d9a3752b0ac0c345fb20fbd7252ee5f514347577c19e3942e0f76dc2e5c43cbf` |

## Clean reproduction

Use a full clone with Python 3.11 or later, Lean 4.36.0 and its tools on PATH, Poppler and Tectonic 0.17.0. Omit `--cached` if the TeX bundle is not yet cached. The final command checks the project infrastructure separately.

```sh
out="$(mktemp -d /tmp/TLCA-22-repricing.XXXXXXXX)"
LEAN_NUM_THREADS=1 python3 standalone/check.py
python3 -B results/repricing_control.py > "$out/control"
cmp "$out/control" results/repricing_control.txt
python3 research/render_paper.py --cached --output "$out/papers"
cmp "$out/papers/C027.pdf" research/claims/C027.pdf
cmp "$out/papers/TLCA22-sources.zip" research/claims/TLCA22-sources.zip
unzip -q "$out/papers/TLCA22-sources.zip" -d "$out/src"
python3 "$out/src/render_paper.py" --cached C027 --output "$out/zip"
cmp "$out/zip/C027.pdf" research/claims/C027.pdf
python3 results/publication_check.py
python3 scripts/reproduce.py --output "$out/receipt"
```
