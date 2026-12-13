# TLCA 22 · Can a continuous model have exactly λβ or λβη?

**No in both cases.** Xuyang Peng found one closed equation that every continuously complete CPO model satisfies. Neither conversion relation proves it.

[Honsell's question](https://tlca.di.unito.it/opltlca/problem22.pdf) · [Peng's paper, Theorem 1.3 and Proposition 5.3](https://hexagonmath.org/pdf/2612.01328v1) · [Upstream Lean proof](https://github.com/Galuisss/scott-models-and-the-complexity-of-the-omega-rule/blob/f4a96633fa508340a7f4743853e9401095ad109d/Scott.lean) · [Scope check](research/claims/C001.md)

Let I = λx.x. Peng constructs a closed term U that absorbs every closed argument. In particular **U = U I** in every model. Syntactically U has the form H K, where H never reaches an abstraction. Its last argument K survives reduction. The extra I in (H K) I survives too. They cannot reduce to a common term.

| Closed theory requested | Why it fails |
| --- | --- |
| λβ, allowing nonextensional models | U and U I have equal values but are not β-convertible. |
| λβη, including all extensional models | The same pair fails even βη-conversion. |

The result covers arbitrary directed joins and all Scott-continuous self-maps. Bottom follows from the model laws. Representatives need not be unique. The [1995 ω₁ construction](research/approaches/A003.md) uses different continuity requirements.

## A shorter route through the order argument

[The direct proof](research/claims/C002.md) performs Peng's finite tests in the original order. It removes the step that constructs a new complete lattice under each point and transfers compactness back. The same test gives a compact witness that detects any existing join of core elements. For models where the two Boolean selectors have a meet, [a separate shortcut](formal/Direct.lean#L310) gives the maximum immediately.

[Lean proof](formal/Direct.lean) · [Import check](formal/Imports.lean) · [Review](reviews/direct.md) · [Replay](results/direct.md)

## Check the result

With Python 3.11+, Git and Lean 4.36.0, run

```sh
python3 scripts/check_formal.py
```

[Direct Lean consequences](formal/TLCA22.lean) · [Reproduction](formal/README.md) · [Original verification](results/verification.md) · [Independent checks](reviews/2026-12-13.md) · [Sources and dates](sources/README.md) · [State](STATE.md) · [Index](research/INDEX.md)

This repository verifies Peng's result. [Hexagon](https://hexagonmath.org/abs/2612.01328v1) records the 12 December 2026 preprint as primarily AI-generated with no human understanding reported at deposit. The reviews here are independent AI checks. The formal result concerns the [stated λ-model laws](research/problem.md).
