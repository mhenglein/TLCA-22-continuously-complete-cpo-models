# TLCA 22 · Continuous completeness and closed equations

**[Honsell’s question](https://tlca.di.unito.it/opltlca/problem22.pdf)** asks whether a CPO λ-model representing every Scott-continuous self-map can have exactly λβ or exactly λβη as its theory on closed terms.

[Local tests within three swaps](notes/2026-12-14-omission-local.md) can force a minimal output contained in at least 2^(k−1) large outputs. The proof gives a necessary condition on every input of a counterexample. A [random-order argument](notes/2026-12-14-omission-prefix.md) finds a frequent label under weaker size tests. The general spectrum remains open.

[A theorem on nested sets](notes/2026-12-14-omission-matroid.md) forces a matroid basis among their labels. [Sparse examples](notes/2026-12-14-omission-sparse.md) show why the resulting tests alone cannot prove the sharp count. The general model spectrum remains open.

[Every fractional point cover on the tag examples](notes/2026-12-14-omission-tags.md) has weight at least 2ᵏ. A [second argument](notes/2026-12-14-omission-quotient.md) gives the cost of removing a label. The [tournament construction](notes/2026-12-15-a040-palettes.md) gives smaller covers on other examples, fractional at rank 49 and integral at rank 84. Every increasing selection on those examples still needs at least 2ᵏ values. The [cover argument and its assumptions](reviews/a040_overnight.md) explain why the general spectrum remains open.

**Both answers are no.** [Xuyang Peng, Theorem 1.3 and Proposition 5.3](https://hexagonmath.org/pdf/2612.01328v1) settled the question. See the [scope check](research/claims/C001.md) and [prior sources](sources/README.md).

[Free witnesses](notes/2026-12-14-omission-free.md) give a sharp bound of k. A separate [weighted argument](notes/2026-12-14-omission-cones.md) handles some families of empty sets. Both proofs are on paper. The general bound remains open.

For an increasing contraction on m labels with loss at most d < m, [each of two input sizes](notes/2026-12-14-omission-layers.md) gives at least m − d outputs. A [projection](notes/2026-12-14-omission-coatom.md) can lose d ranks. These ordinary arguments leave the middle layers open.

[A topological argument](notes/2026-12-14-omission-mesh.md) gives the sharp 2ᵏ − 1 count at every rank when each upper interval of the image is a lattice. The [loss-three argument](notes/2026-12-14-omission-three.md) handles disjoint empty triples or at most two of them. These ordinary proofs leave the unrestricted model spectrum open.

**Interim results · 14 December 2026.** Lean proves the sharp lower bound [with two extra labels](standalone/OmissionTwo.lean) at every rank, including a stronger [question-tree result](notes/2026-12-14-omission-tree.md). A [fixed order on labels](notes/2026-12-14-omission-order.md) gives the sharp count at any loss under a condition on which later labels are essential. The [finite checks](supplements/proof.md) count 61 completions of the prescribed rank-three slice. The general missing-range conjecture remains open.

[Read the main paper](research/claims/TLCA22.pdf) · [Edit the LaTeX](research/claims/TLCA22.tex) · [Lean theorem](standalone/Model.lean#L89) · [Both exclusions](standalone/Result.lean#L19)

**What the independent proof adds.** One prefix sends every term in a fixed finite context to the same value and still distinguishes all βη classes syntactically. In particular T K and T I always agree, though they differ even modulo βη. The [standalone proof](standalone) uses Lean’s standard library. It derives bottom, allows nonunique representatives and assumes no extensionality. See the [exact conventions](research/problem.md), [independent AI reviews](reviews/context.md) and [earlier proof paths](formal/README.md).

**Finite ranges.** The first missing size is the least number of values taken by an unrepresented Scott-continuous self-map of finite range, if one exists. Suppose all such maps with at most two values are represented. Under the [domain and application hypotheses](research/claims/C017.md), the only possible least missing sizes through 124 are **3, 7, 15, 31 and 63**. The [examples](standalone/Uniform.lean#L46) attain every size 2^n − 1 for n ≥ 2, represent all maps with bounded range and preserve the comparison on closed inputs.

**Current bounds.** Take a set of at least seven labels. Assign each subset of size at most six a proper subset of the full set that contains the input. If the assignment preserves inclusion, it takes [at least 125 distinct values](notes/2026-12-15-a040-donor125.md). The [rank-seven companion](research/claims/A040.pdf) explains how the final two cases use the [exact tables](results/a040_overnight_donor125.txt) and the [injection at seventeen labels](notes/2026-12-15-a040-saturated.md). The 125 bound is a written proof with finite checks. The proof strengthens the [bound of 124](notes/2026-12-15-a040-124.md) by comparing how omissions at one label constrain other labels. Under C017, representation through 63 therefore implies representation through 124. The proof uses [exact rational comparisons](results/a040_overnight_donor125.txt). [Exceptional values](research/claims/C028.pdf) proves that representation through 63 implies representation through 110. It also gives [a local bound at every rank](research/claims/C028.pdf#page=2) on how many values must lie outside a proposed list. [Omitted colours](research/claims/C022.pdf) gives the sharp jump from 31 through 62. These are paper proofs. Lean checks the [projection](standalone/FibreBound.lean), [omitted pairs](standalone/IncidenceCost.lean), [common omissions](standalone/Repricing.lean), [exception count and conditional bound](standalone/OneExtra.lean) and [tournament step](standalone/PartnerBound.lean). It proves [8–14](standalone/SpectrumGap.lean#L34), [16–30](standalone/SpectrumThirty.lean#L113) and [32–56](standalone/EndpointBound.lean#L76) end to end.

**Finite characterization.** [A first failure is exactly a finite minimum](research/claims/C018.pdf). Lean checks [extraction and realization](standalone/FamilyResult.lean#L66). For each proposed size this gives a finite test. The paper proves that the whole list is exhaustive exactly when every monotone assignment of proper supersets or equal sets on inputs of size below k takes at least 2^k − 1 values.

**How many outputs are guaranteed?** [Entropy loss](research/claims/C031.pdf) shows that an inclusion-preserving map deleting at most d of m labels has at least 2^(m−2.499d) outputs. The target is 2^(m−d). [Theorem 5.1](research/claims/C031.pdf#page=6) quantifies how many input distributions one proof strategy needs, even when the map has exactly the target count. These are paper proofs. [Lean](standalone/EntropyLoss.lean#L169) checks a finite inequality in the simpler argument.

**A smaller test for the full conjecture.** [Counting omissions](research/claims/C030.pdf#page=2) reduces the problem to one label when the number of extra labels grows arbitrarily slowly. The lower bound in this test remains open. A [rank-eight example](research/claims/C030.pdf#page=7) rules out one shortcut. Each label is omitted by 300 of 624 values, below half. [Lean](standalone/BoundaryLift.lean#L199) checks the change of assignment used in the reduction.

**An equivalent local question.** [Overlapping failures](research/claims/C029.pdf) counts one family of values outside a list generated by a minimum cover. Its general bound would settle the spectrum even with the [two extra restrictions](research/claims/C029.pdf#page=5) on the assignments tested. [Lean](standalone/CommonCore.lean#L234) verifies the count comparison for the basic construction. The full inequality remains open.

**Open question.** Can any other first size occur? The next [unresolved interval](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/57) is **125–126**. At rank seven the sharp target is 127 outputs. A smallest counterexample at either remaining size has [at most 27 labels](notes/2026-12-15-a040-outer126.md). At any first failing rank k, [Theorem 5.1](research/claims/C020.pdf#page=5) bounds the fewest labels m by **2(2m + 7)² < (2^(k−1) + m + 7)²**. See the [general question](research/approaches/A019.md).

**A limit on one proof strategy.** [Upward families](research/claims/C024.pdf) gives a 12-label map with 1,468 outputs. At most 971 inputs can form an upward family with distinct outputs, below the proposed 1,024. The [matching test](research/approaches/A031.md) still works on this map. [Lean checks the maximum](standalone/UpwardSelector.lean#L146).

**Disjoint intervals.** [The interval construction](research/claims/C025.pdf) has fewer than 2^137 disjoint intervals at rank 256. Its actual outputs realize all patterns on 65,280 labels. This rules out proving the general bound by finding 2^k disjoint intervals on every map. [Lean checks the recurrence and the comparison with 2^256](standalone/IntervalCode.lean#L268).

**Rigidity.** Every surjective application endomorphism of these examples is the identity. Yet [every nontrivial combinatory algebra contains disjoint proper copies](research/claims/C015.pdf) if only application must be preserved.

## Papers

[Download all LaTeX sources](research/claims/TLCA22-sources.zip) · [Build instructions](research/claims/BUILD.md) · [Current checks](results/entropy.md) · [Counting omissions](results/avoidance.md) · [Overlapping failures](results/common_core.md) · [Exceptional values](results/one_extra.md) · [Common omissions](results/repricing.md) · [Omitted pairs](results/incidence.md) · [Intervals](results/overlap.md) · [Selectors](results/selector.md) · [Rank seven](results/omissions.md) · [Previous checks](results/partner.md) · [Shared outputs](results/complement.md) · [Label bound](results/local-rank.md) · [Endpoint checks](results/endpoints.md) · [Earlier count](results/layers.md) · [Complementary pairs](results/tournament.md) · [Ten-paper edition](results/journal.md)

| Result | Reading copy | Source | Proof guide |
| --- | --- | --- | --- |
| One value for all conversion classes | [PDF](research/claims/TLCA22.pdf) | [LaTeX](research/claims/TLCA22.tex) | [Context theorem](research/claims/C005.md) |
| A model with all two-valued tests | [PDF](research/claims/C007.pdf) | [LaTeX](research/claims/C007.tex) | [C007](research/claims/C007.md) |
| An extensional model missing a symmetry | [PDF](research/claims/C008.pdf) | [LaTeX](research/claims/C008.tex) | [C008](research/claims/C008.md) |
| A rigid extensional model missing a three-valued map | [PDF](research/claims/C009.pdf) | [LaTeX](research/claims/C009.tex) | [C009](research/claims/C009.md) |
| Representation through three implies representation through six | [PDF](research/claims/C010.pdf) | [LaTeX](research/claims/C010.tex) | [C010](research/claims/C010.md) |
| Testing full representation with finite cubes | [PDF](research/claims/C011.pdf) | [LaTeX](research/claims/C011.tex) | [C011](research/claims/C011.md) |
| A rigid model with first failure at seven | [PDF](research/claims/C012.pdf) | [LaTeX](research/claims/C012.tex) | [C012](research/claims/C012.md) |
| Sharp finite tests for every arity | [PDF](research/claims/C013.pdf) | [LaTeX](research/claims/C013.tex) | [C013](research/claims/C013.md) |
| Gaps in the finite representation spectrum | [PDF](research/claims/C014.pdf) | [LaTeX](research/claims/C014.tex) | [C014](research/claims/C014.md) |
| Disjoint copies in combinatory algebras | [PDF](research/claims/C015.pdf) | [LaTeX](research/claims/C015.tex) | [C015](research/claims/C015.md) |
| Counting outputs by complementary pairs | [PDF](research/claims/C016.pdf) | [LaTeX](research/claims/C016.tex) | [C016](research/claims/C016.md) |
| From 31 through 56 by counting endpoints | [PDF](research/claims/C017.pdf) | [LaTeX](research/claims/C017.tex) | [C017](research/claims/C017.md) |
| A finite characterization of first failures | [PDF](research/claims/C018.pdf) | [LaTeX](research/claims/C018.tex) | [C018](research/claims/C018.md) |
| Pair counts through 58 and adaptive queries | [PDF](research/claims/C019.pdf) | [LaTeX](research/claims/C019.tex) | [C019](research/claims/C019.md) |
| Free sets and local covers through 59 | [PDF](research/claims/C020.pdf) | [LaTeX](research/claims/C020.tex) | [C020](research/claims/C020.md) |
| Counting shared outputs through 60 | [PDF](research/claims/C021.pdf) | [LaTeX](research/claims/C021.tex) | [C021](research/claims/C021.md) |
| Omitted colours and first failures through 101 | [PDF](research/claims/C022.pdf) | [LaTeX](research/claims/C022.tex) | [C022](research/claims/C022.md) |
| Counting omitted labels twice, through 107 | [PDF](research/claims/C023.pdf) | [LaTeX](research/claims/C023.tex) | [C023](research/claims/C023.md) |
| Upward families and the number of outputs | [PDF](research/claims/C024.pdf) | [LaTeX](research/claims/C024.tex) | [C024](research/claims/C024.md) |
| Disjoint intervals and the number of outputs | [PDF](research/claims/C025.pdf) | [LaTeX](research/claims/C025.tex) | [C025](research/claims/C025.md) |
| Counting omitted pairs, through 108 | [PDF](research/claims/C026.pdf) | [LaTeX](research/claims/C026.tex) | [C026](research/claims/C026.md) |
| Common omissions, through 109 | [PDF](research/claims/C027.pdf) | [LaTeX](research/claims/C027.tex) | [C027](research/claims/C027.md) |
| Exceptional values, through 110 | [PDF](research/claims/C028.pdf) | [LaTeX](research/claims/C028.tex) | [C028](research/claims/C028.md) |
| Counting overlapping failures at all ranks | [PDF](research/claims/C029.pdf) | [LaTeX](research/claims/C029.tex) | [C029](research/claims/C029.md) |
| Counting omissions with few or many extra labels | [PDF](research/claims/C030.pdf) | [LaTeX](research/claims/C030.tex) | [C030](research/claims/C030.md) |
| Entropy loss under monotone deletion | [PDF](research/claims/C031.pdf) | [LaTeX](research/claims/C031.tex) | [C031](research/claims/C031.md) |
| Rank seven forces at least 125 values | [PDF](research/claims/A040.pdf) | [LaTeX](research/claims/A040.tex) | [A040 proof and dependencies](notes/2026-12-15-a040-donor125.md) |

## Reproduce

Use Python 3.11 or later. With Lean 4.36.0, the first command builds in a fresh directory, checks 1,051 exact axiom sets and replays the proofs in Lean and Nanoda. The second command rebuilds the papers and ZIP with Tectonic 0.17.0.

```sh
python3 standalone/check.py
python3 research/render_paper.py
python3 results/omissions_control.py
python3 results/chain_control.py
python3 results/selector_control.py
python3 results/overlap_control.py
python3 results/incidence_control.py
python3 results/incidence_alignment.py
python3 results/repricing_control.py
python3 results/one_extra_control.py
python3 results/common_core_control.py
python3 results/common_core_free.py
python3 results/common_core_coatom.py
python3 results/avoidance_control.py
python3 results/entropy_control.py
```

The [trace controls](results/22-private/README.md) and [earlier integer counts](results/tables.md) run separately with the Python standard library.

[Proof transcript](results/entropy.txt) · [Counting omissions](results/avoidance.txt) · [Interval transcript](results/overlap.txt) · [Checks and limits](results/overlap.md) · [Selectors](results/selector.md) · [Rank seven](results/omissions.txt) · [Previous transcript](results/partner.txt) · [Earlier weights](results/partner.md) · [Earlier label count](results/local-rank.md) · [Earlier replay](results/22-private/README.md) · [Finite characterization](results/families.md) · [Previous spectrum checks](results/spectrum.md) · [Style](research/claims/tlca22.sty) · [Earlier edition](results/tidy.md) · [Uniform construction](results/uniform.md)

The project used AI for research, writing and independent internal readings. See the [omission review](reviews/avoidance.md), [interval review](reviews/overlap.md), [selector review](reviews/selector.md), [projection review](reviews/omissions.md), [omitted-colour review](reviews/partner.md), [shared output review](reviews/complement.md), [label bound review](reviews/local-rank.md), [free-set reviews](reviews/private.md), [counting and trace reviews](reviews/tables.md), [finite characterization review](reviews/families.md), [endpoint review](reviews/endpoints.md), [earlier proof review](reviews/layers.md), [complementary pairs review](reviews/tournament.md), [spectrum reviews](reviews/spectrum.md) and [manuscript comparisons](reviews/journal.md). They are internal checks.

[Current state](STATE.md) · [Plan](research/PLAN.md) · [Claims and evidence](research/INDEX.md) · [Earlier order proof](research/claims/C002.md) · [Contributing](CONTRIBUTING.md)
