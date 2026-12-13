# TLCA 22 · All conversion classes inside one semantic class

**Neither λβ nor λβη is the exact closed theory of a continuously complete CPO λ-model.** The closed terms T K and T I always agree, yet they differ even under βη-conversion.

[Paper](research/claims/TLCA22.pdf) · [Main theorem](standalone/Model.lean#L89) · [Both exclusions](standalone/Result.lean#L19) · [Verification](results/context.md) · [Reviews](reviews/context.md)

## Papers and editable sources

| Paper | LaTeX | PDF |
| --- | --- | --- |
| TLCA 22. All conversion classes inside one semantic class | [TLCA22.tex](research/claims/TLCA22.tex) | [TLCA22.pdf](research/claims/TLCA22.pdf) |
| C007. A λ-model with every binary test | [C007.tex](research/claims/C007.tex) | [C007.pdf](research/claims/C007.pdf) |
| C008. An extensional λ-model with a missing continuous symmetry | [C008.tex](research/claims/C008.tex) | [C008.pdf](research/claims/C008.pdf) |
| C009. A rigid extensional λ-model with a missing continuous map | [C009.tex](research/claims/C009.tex) | [C009.pdf](research/claims/C009.pdf) |
| C010. Three outputs suffice through six | [C010.tex](research/claims/C010.tex) | [C010.pdf](research/claims/C010.pdf) |
| C011. Testing full representation with finite cubes | [C011.tex](research/claims/C011.tex) | [C011.pdf](research/claims/C011.pdf) |

Each LaTeX file contains the full text and inline references. The papers use [tlca22.sty](research/claims/tlca22.sty). The [research plan](research/PLAN.md) separates the checked results from the open questions. In particular C010 leaves open a first failure at seven outputs.

Build with Python 3.11+, Tectonic 0.17.0, Poppler and the DejaVu Sans, Serif and Sans Mono TTFs. From the repository root, set the path to your DejaVu directory. On Debian with `fonts-dejavu-core` use

```sh
python3 research/render_paper.py /usr/share/fonts/truetype/dejavu
```

Append a paper name such as `C010` to compile just that paper. With the TeX bundle cached, append `--cached` to work offline. [Build and verification record](results/publication.md)

## What happens with two variables

Put B = T x₀ x₁. Then B x₀ and B x₁ have the same value in every environment, even if x₀ and x₁ have different values. They are distinct terms modulo βη.

For any finite context, apply T to its variables in order to make B. **Every B M has the same value** at the given environment. It is the least value of any term in that context. **B M and B R are βη-convertible exactly when M and R are.** This injects the βη classes into the set of βη classes represented among those equal terms. It makes no assumption that every η-conversion preserves values. This also works for arguments without normal forms. With no variables B is T.

- [Pages 1 and 2](research/claims/C005.md) define the counter, explain the assumptions and derive the general theorem.
- [Page 3](research/claims/C006.md) shows which hypotheses suffice for the counter. Only countably many two-valued maps are needed once the order and limit conditions hold. This [restricted theorem](standalone/Context.lean#L78) compiles before any proof using full representation.
- [Page 4](research/claims/C003.md) proves cancellation. [Pages 5 to 7](research/claims/C004.md) supply the order argument for full models. Compact descent replaces a well-order on arbitrary sets. Classical choice is still used.

## How much representation is enough?

**A finite bound suffices on n-coherent Scott domains.** [C011](research/claims/C011.md) assumes a pointed bounded-complete algebraic dcpo, continuous application, combinators and reflection of pointwise row order. A domain is n-coherent if every unbounded family has an unbounded subfamily of at most n points. For n ≥ 2, representing every continuous map with at most 2^n − 1 outputs then gives full representation.

Without a coherence bound, assume all two-valued tests. A continuous map has a code exactly when some row dominates it. If any continuous map is missing, some missing map factors through two continuous copies of a finite cube with the top removed. Its output count is 2^r − 1 for some r ≥ 2. The smallest missing size remains open in general.

[Four-page proof](research/claims/C011.pdf) · [Finite witness](standalone/WitnessCube.lean#L86) · [Quantitative theorem](standalone/Quantitative.lean#L53) · [Verification](results/cubes.md) · [Review](reviews/cubes.md) · [Sources](sources/cubes.md)

**Three outputs force four, five and six.** [C010](research/claims/C010.md) assumes a pointed order with binary meets, application and combinators, pointwise comparison of normalized rows and codes for all bounded continuous self-maps. Then representing every continuous map with at most three outputs suffices through six. The first possible failure above three has at least seven outputs. The existence of a first failure at seven still needs a model.

Every nonconstant application homomorphism out of the rigid model below is injective. Every surjective application endomorphism is the identity.

[Three-page proof](research/claims/C010.pdf) · [Finite range theorem](standalone/Glue.lean#L146) · [Rigidity](standalone/RigidHom.lean#L71) · [Review](reviews/finite.md) · [Sources](sources/finite.md) · [Remaining questions](research/PLAN.md)

**A rigid extensional model can still miss a continuous map.** In [C009](research/claims/C009.md), any bijection f satisfying f(p · x) = f(p) · f(x) fixes every point. The model is extensional. Every continuous self-map with an upper bound on its range has a unique representative. This covers every continuous map with at most two outputs.

Here is the smallest possible failure in this model. Write 0 for bottom.

| Map | a | b | c | Other inputs |
| --- | --- | --- | --- | --- |
| F, missing | a | c | 0 | 0 |
| P, represented | a | 0 | c | 0 |

Both maps are continuous and agree on every closed term value. No closed term names a, b or c. The proof recovers the three points by asking which pairs of inputs a row can send to which pairs of outputs. If we keep only the order, exchanging the first two arguments gives a nontrivial symmetry.

[Four-page proof](research/claims/C009.pdf) · [Rigidity](standalone/Rigid.lean#L86) · [Separation](standalone/RigidClosed.lean#L162) · [Comparison](standalone/RigidClosed.lean#L143) · [Order alone](standalone/RigidOrder.lean#L8) · [Review](reviews/rigid.md) · [Sources](sources/rigid.md)

### An extensional example with a symmetry

The earlier [C008 model](research/claims/C008.md) also separates the two assumptions. A reversible swap J fixes every closed value and preserves application, yet J has no representative. Changing one label relation removes that symmetry in C009. Both models have closed theories strictly containing λβη.

[Four-page proof](research/claims/C008.pdf) · [Text](research/claims/C008.md) · [Inverse laws](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/0c6d5c12847dc8023d4f69dfdfed39eb26890ef1/standalone/EtaGraph.lean#L128) · [Extensional model](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/0c6d5c12847dc8023d4f69dfdfed39eb26890ef1/standalone/EtaExample.lean#L144) · [Comparison](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/0c6d5c12847dc8023d4f69dfdfed39eb26890ef1/standalone/EtaSwap.lean#L246) · [Review](reviews/eta.md) · [Sources](sources/eta.md)

### A simpler non-extensional example

There is a nontrivial model with **every continuous two-valued map** and a **missing three-valued map**. Points are sets of tokens. If A occurs, return {A}. If B occurs, return {C}. Otherwise return the empty point. A and B cannot occur together. Every represented map preserves a relation linking {A} to {B}. These two outputs break that link.

The model has a least point, all nonempty directed suprema, meets and ordered abstraction. It represents every Scott-continuous self-map with an upper bound on its range. Even a reversible swap can fail to be represented. The model is non-extensional. This proves the assumptions used on page 3 can hold without full representation.

[Three-page proof](research/claims/C007.pdf) · [Text](research/claims/C007.md) · [Criterion](standalone/Cliques.lean#L124) · [Lean example](standalone/Example.lean#L158) · [Review](reviews/cliques.md) · [Sources](sources/cliques.md)

## Check it

With Python 3.11+ and Lean 4.36.0, the [standalone directory](standalone) is sufficient. From this checkout run

```sh
python3 standalone/check.py
```

The checker builds from Lean’s standard library, checks 186 exact axiom sets and replays one export in Lean and Nanoda. [Clean transcript](results/cubes.txt) · [Cube tests](results/cubes.md) · [Finite ranges](results/finite.md) · [Rigid model verification](results/rigid.md) · [Extensional model verification](results/eta.md) · [Earlier example](results/cliques.md) · [Context proof](results/context.md) · [Earlier check](results/standalone.md)

## Scope and attribution

[Honsell’s question](https://tlca.di.unito.it/opltlca/problem22.pdf) concerns all Scott-continuous self-maps and equations of closed terms. We allow arbitrary directed subsets, nonunique representatives and models without a designated bottom. The proof derives bottom. Neither exclusion assumes extensionality. [Exact definitions](research/problem.md) · [Different ω₁ convention](research/approaches/A003.md)

[Xuyang Peng, Theorem 1.3 and Proposition 5.3](https://hexagonmath.org/pdf/2612.01328v1) answered both questions. [Upstream Lean proof](https://github.com/Galuisss/scott-models-and-the-complexity-of-the-omega-rule/blob/f4a96633fa508340a7f4743853e9401095ad109d/Scott.lean) · [Scope check](research/claims/C001.md). His proof informed the approach. The standalone proof has no dependency on his lemmas or implementation, Mathlib or the earlier formalization here. No priority claim is made.

## A shorter route through the order argument

[The direct proof](research/claims/C002.md) performs Peng's finite tests in the original order. It removes the step that constructs a new complete lattice under each point and transfers compactness back. The same test gives a compact witness that detects any existing join of core elements. For models where the two Boolean selectors have a meet, [a separate shortcut](formal/Direct.lean#L310) gives the maximum immediately.

[Lean proof](formal/Direct.lean) · [Import check](formal/Imports.lean) · [Review](reviews/direct.md) · [Replay](results/direct.md)

## Check the earlier Peng-based proof

With Python 3.11+, Git and Lean 4.36.0, run

```sh
python3 scripts/check_formal.py
```

[Direct Lean consequences](formal/TLCA22.lean) · [Reproduction](formal/README.md) · [Original verification](results/verification.md) · [Independent checks](reviews/2026-12-13.md) · [Sources and dates](sources/README.md) · [State](STATE.md) · [Index](research/INDEX.md)

The two earlier proof paths verify Peng's result directly. [Hexagon](https://hexagonmath.org/abs/2612.01328v1) records the 12 December 2026 preprint as primarily AI-generated with no human understanding reported at deposit. The reviews here are independent AI checks. The formal result concerns the [stated λ-model laws](research/problem.md).
