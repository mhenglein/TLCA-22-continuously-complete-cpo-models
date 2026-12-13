# Replaying the uniform construction

13 December 2026 · [C013](../research/claims/C013.pdf) · [Source record](../sources/uniform.md) · [Reviews](../reviews/uniform.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/50)

## Proof

The [clean revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/a3e3e12219d6a55e19c80a4d892bb3622eb1ac84/standalone) is `a3e3e12219d6a55e19c80a4d892bb3622eb1ac84`. Its standalone tree is `e99c3c4d314589712c6bc65b255811aee1c89707`. From the repository root, run the checker with Python 3.11 or later and Lean 4.36.0.

```sh
python3 standalone/check.py
```

The local run used arm64 macOS, Python 3.12.5 and LEAN_NUM_THREADS=2. A fresh clone had no local changes before or after checking. The checker copied all sources into an empty directory, enforced import order, rejected proof escapes and compared the exact axiom set for each of 468 declarations. All matched, including 174 new entries. Both Lean and Nanoda accepted the export. Nanoda checked 4,572 declarations. Export SHA-256 was `f46988c80d860e7e76e91adec03bee0cc773ac875512d4402bb46849b296bcd9`. [Transcript](uniform.txt).

[The main theorem](../standalone/Uniform.lean#L46) takes n and 2 ≤ n. It uses exactly propositional extensionality, classical choice and quotient soundness. [The interpretation](../standalone/UniformBind.lean#L167) uses arbitrary assignments. [The result](../standalone/UniformResult.lean#L52) includes the proper lower bound on coherence, the exact two ranges, the unrepresented map and the surjective endomorphism test. The [worked arities](../standalone/Uniform.lean#L57) spell out the concrete two/three, six/seven and fourteen/fifteen boundaries.

## Independent finite tests

```sh
python3 results/uniform_control.py
```

[Code](uniform_control.py) · [Output](uniform_control.txt). At arities 2, 3 and 4, the script checks every ordered tuple from the finite starting order. It tests the union and each deletion directly. It checks monotonicity and all exceptional tuples for each movement, the two range witnesses and one exchange per nonempty point. A bounded tuple stays bounded under any monotone map. It checks every permutation of the labels on the resulting movement graph.

| Arity | Ground points | Ordered tuples | Unbounded with bounded deletions | Permutations preserving moves | If tests are isolated | Range |
| --- | --- | --- | --- | --- | --- | --- |
| 2 | 4 | 16 | 6 | 1 | 2 | 3 |
| 3 | 11 | 1,331 | 24 | 1 | 6 | 7 |
| 4 | 26 | 456,976 | 120 | 1 | 24 | 15 |

Isolated tests allow one exceptional face each. These counts concern the finite movement graph. The proof that every automorphism of the whole model is the identity uses [the infinite projection argument](../standalone/UniformRigid.lean#L54). The finite checks alone cannot establish this or classify other models.

## Publication

Use the [same setup](publication.md) as the other papers. From the source checkout with the DejaVu font directory set and the TeX bundle cached, run

```sh
python3 research/render_paper.py "$FONTDIR" C013 --cached
```

[Editable LaTeX](../research/claims/C013.tex) · [Style](../research/claims/tlca22.sty) · [Reading PDF](../research/claims/C013.pdf). The five-page paper has 31 distinct link destinations including 27 pinned proof references. The infrastructure receipt covers the registry and scripts only. The separate kernel and finite checks are above. See [issue 50](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/50) for the clean publication comparison, public main revision and hosted checks.

The final five pages were inspected after the review edits. SHA-256 digests follow.

- LaTeX `ccf233b3fd6c1725d99246cdfe4d1abab2b41afee856f5552378ea41297f1195`
- PDF `5f3dca4d8a3f5df8f8b293a5a7abe8634da2302336fea122fb8c07ff30ea1e8f`
