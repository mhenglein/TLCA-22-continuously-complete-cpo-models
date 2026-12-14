# Verification of entropy loss under monotone deletion

14 December 2026 · [C031](../research/claims/C031.md) · [A039](../research/approaches/A039.md) · [Independent readings](../reviews/entropy.md) · [Integration and remote checks](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/180)

## Lean

A clean clone of [1d2b5d7](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/1d2b5d7dae219e7074f2da8a0272180a37b5cf6f) used Python 3.12.5, one Lean thread and the arm64 macOS Lean 4.36.0 release `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The standalone tree is `fa4abe9ba63d19e3532c8fcad518345dc3389296`. The [transcript](entropy.txt) records **1,051 exact axiom checks**, 26 added here. The Lean kernel accepted a fresh export. Nanoda checked **6,723 declarations** without errors.

In EntropyLoss, total, bound, Row, Map, force, join, fails, inc, contract, lost and down use no axioms. The two declarations factor and constSum use propositional extensionality. The declarations addSum and swap also use quotient soundness. The other eleven use these two axioms and classical choice.

- [lossBound](../standalone/EntropyLoss.lean#L69) bounds every loss set by the bound for inputs giving empty output. It uses monotonicity and contraction on all inputs. For cardinalities take a complete list of the labels without repetition.
- [down](../standalone/EntropyLoss.lean#L76) gives the decreasing event. [square](../standalone/EntropyLoss.lean#L98) counts all ordered pairs of suffix entries whose union loses the forced bit. Each component must lose it, so there are at most the square of the single count.
- [Balanced](../standalone/EntropyLoss.lean#L120) gives an integer equality for each test on a sample with one coordinate forced. In probability terms the unforced coordinate has density a/b independently of the others. [average](../standalone/EntropyLoss.lean#L128) uses the event of losing this coordinate and the maximum loss. [localCost](../standalone/EntropyLoss.lean#L155) and [aggregate](../standalone/EntropyLoss.lean#L169) combine the estimates for any integer costs whose squares are at most n² times the corresponding pair counts. Repetitions implement rational weights. The probabilistic interpretation uses positive denominators and nonempty sample lists.
- The product sampling, distribution of the union, limiting operation, random reveal, entropy inequalities, calculus, sharper mean estimate and list theorem are paper arguments. The formal result supports [§3.1](../research/claims/C031.pdf#page=4). It does not give the paper's 2.499 constant or resolve the [spectrum](../research/approaches/A019.md).

## Direct checks

[Final code](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/f5127305e7106a21e8d34115df0a546eac13c445/results/entropy_control.py) · [Output](entropy_control.txt) · [Finite generator](chain_control.py#L85). No random sampling, floating-point acceptance test, solver or timeout.

1. Bound each logarithm by a rational series through the 39th power with an explicit tail bound. Check the direction of each rounded comparison and the two integral bounds 1.383 and 1.116.
2. On all 216 contractions on three labels take earlier flag probability 1/2 and suffix density 1/4. The mixed one-copy input has density 3/8. Check 41,472 conditional cases with multiplicities and the summed bounds. Reusing a suffix gives 12 ordered successes where the square is nine. Replacing the marginal with 1/2 also fails. A nonmonotone map gives seven successes where the square is one.
3. For each of 2, 9, 216 and 160,000 maps on one through four labels respectively, check every one-bit inclusion, contractivity, and the conditional entropy via integer powers of the fibre sizes. Among them 37,350 have conditional entropy greater than d. None exceed 2d. The last comparison is bounded evidence only.
4. Evaluate ordered deletion on 4d labels at d = 1, 2, 8, 32, 128 by classifying fibres by the first survivor. Directly enumerate the two smallest cases. For the two-bit AND, the ratio to the peak expected loss is strictly between 2.377 and 2.378.
5. For (m,d) = (4,1), (6,2), (9,3), (10,4) take every block and every s from 0 to d. Check the image, monotonicity, loss, entropy and equality for s = d on 618 choices with 171,744 inputs. Test the prefix inequality under every allowed heavy pattern through d = 6 in 246,584 cases. These tests do not range over all joint probability distributions.

## Paper checks

The [first edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/0f5d8b297c46ed7c52778126db0145ee45d0aa8b) added a new article. Tectonic 0.17.0 rebuilt the 26 papers and the source package from clean source. [The list theorem](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/693efbea899dc6fca615f5ffa9111c463fd68772) followed. [The correction](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/4d9a04002832d79db43c2d77a01067764d17cbac) replaces a mistaken inference from a sublinear error to a square-root error with an application of the linear deficit under failure. [The final edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/e6b9f5ad12b4d51304bfbe43d9bf312607186411) includes the review clarifications. See [the review record](../reviews/entropy.md) for the old and corrected arguments.

The final clean clone reproduced C031 and the source package byte for byte. The unpacked archive reproduced C031 again. The other 25 PDFs matched the earlier clean rebuild. All 28 previous source entries stayed byte-identical and the new TeX is entry 29. There were no significant typesetting warnings. All eight pages were rendered and inspected, including the revisions. The original link targets remain. Pages 1–3 give the theorem and reduction to the biased measure. Pages 4–5 give the constants, criterion and lower examples. Pages 6–7 prove the list result. Pages 7–8 explain Lean, direct checks and sources.

The [publication checker](publication_check.py) covers 178 pages, 695 targets counted per paper, 217 preserved historical targets and 449 Lean links. C031 has 15 targets including eight Lean links. The preliminary pass detected unsupported control characters in extracted delimiters, then the pending README links. Both were corrected and the full check passed.

| Artifact | SHA-256 |
| --- | --- |
| [EntropyLoss.lean](../standalone/EntropyLoss.lean) | `0c24e7dedd46b0affa52d05af311ad5a22f147eaaf935afbbe3119000599828a` |
| Lean export | `0a9d046edb4b8a3d11ba22b16db825f742c2e2802168c55f28e7a5018a383639` |
| [Replay](entropy.txt) | `7168c13d36d10608ec46c2218dc6b6b02f1b88b47b115df71f5ca44785a8e103` |
| [Controls](entropy_control.py) | `477961c565c133d28094a055bdf5aa7fef211ee4f506f37e2124f39f59841ad7` |
| [Output](entropy_control.txt) | `00717ab2f02da6b15f9a0698ea3356149653ca3efda280d5bf535e5b62016e50` |
| [C031.tex](../research/claims/C031.tex) | `5c3d0558ea5c7c3789b02dc63f085f8a015ed595273474f923ad30281ebd09a3` |
| [C031.pdf](../research/claims/C031.pdf) | `ab7b3a231faae812d649a463e43ff8a50be06ba456676bf1760952ded521b308` |
| [Source package](../research/claims/TLCA22-sources.zip) | `fb0afb6288083e2ad4e39e7dc38fb5359f5b0f8d8f2b36b72617104ba81f2e3b` |

## Clean reproduction

Use a fresh checkout of the integration revision, Python 3.12, Lean 4.36.0, Poppler and Tectonic 0.17.0. Omit `--cached` on the first build if the TeX resources are absent. The [base checks](../scripts/reproduce.py) cover infrastructure. The standalone command checks proofs separately.

```sh
set -eu
out="$(mktemp -d /tmp/TLCA-22-entropy.XXXXXXXX)"
LEAN_NUM_THREADS=1 python3 standalone/check.py
python3 -B results/entropy_control.py > "$out/direct"
cmp "$out/direct" results/entropy_control.txt
python3 research/render_paper.py --cached --output "$out/papers"
cmp "$out/papers/C031.pdf" research/claims/C031.pdf
cmp "$out/papers/TLCA22-sources.zip" research/claims/TLCA22-sources.zip
unzip -q "$out/papers/TLCA22-sources.zip" -d "$out/src"
python3 "$out/src/render_paper.py" --cached C031 --output "$out/zip"
cmp "$out/zip/C031.pdf" research/claims/C031.pdf
python3 results/publication_check.py
python3 scripts/reproduce.py --output "$out/receipt"
```
