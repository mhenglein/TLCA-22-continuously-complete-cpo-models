# TLCA 22 · Verification state

**Both answers are negative.** [C001](research/claims/C001.md) records Xuyang Peng's result. [Honsell's question](research/problem.md) requires all Scott-continuous self-maps. The same closed equation works even when the carrier has no designated bottom and application rows may have multiple representatives.

- [Plan](research/PLAN.md) and [sources](sources/README.md)
- [Independent checks](reviews/2026-12-13.md) and [clean replay](results/verification.md)
- [Registry](research/INDEX.md) and [current checks](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/actions)

No open mathematical obligation for this scope. The weaker result below has explicit extra hypotheses. We draw no conclusion about general chain-only variants, arbitrary applicative structures without λ-model laws or the separate omega-rule theorem.

## Current papers and checks

[Twenty-six papers](README.md#papers) share the [publication standard](AGENTS.md) and a [standalone source package](research/claims/TLCA22-sources.zip).

[A039](research/approaches/A039.md) and [C031](research/claims/C031.pdf) bound the entropy lost by monotone deletion at every rank. [Theorem 5.1](research/claims/C031.pdf#page=6) gives a sharp asymptotic bound for choosing an input law from a list on ordered blocks. The full count and the interval 125–126 remain open. Lean proves the spectrum bound through 56. [Evidence](results/entropy.md) · [1,051 exact axiom checks and two kernels](results/entropy.txt) · [Readers](reviews/entropy.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/180).

[A038](research/approaches/A038.md) and [C030](research/claims/C030.pdf#page=2) reduce the spectrum to one omission count when the excess of labels over rank grows arbitrarily slowly. [Evidence](results/avoidance.md) · [1,025 exact axiom checks and two kernels](results/avoidance.txt) · [Readers](reviews/avoidance.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174).

[A037](research/approaches/A037.md) proves a [local equivalent of the uniform problem](research/claims/C029.pdf#page=2). [Evidence](results/common_core.md) · [996 exact axiom checks and two kernels](results/common_core.txt) · [Readers](reviews/common_core.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/166).

[A036](research/approaches/A036.md) raises the [rank-seven bound to 111](research/claims/C028.pdf) on paper and bounds the number of unlisted values at all ranks under the local hypotheses of [Theorem 2.3](research/claims/C028.pdf#page=2). [Evidence](results/one_extra.md) · [969 exact axiom checks and two kernels](results/one_extra.txt) · [Readers](reviews/one_extra.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/162).

[A035](research/approaches/A035.md) raises the [rank-seven bound to 110](research/claims/C027.pdf) on paper. [Evidence](results/repricing.md) · [958 axiom checks and two kernels](results/repricing.txt) · [Readers](reviews/repricing.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/156).

[A034](research/approaches/A034.md) raises the [rank-seven bound to 109](research/claims/C026.pdf) on paper. [Evidence](results/incidence.md) · [940 exact axiom checks and two kernels](results/incidence.txt) · [Readers](reviews/incidence.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/150).

[A033](research/approaches/A033.md) gives a finite test for integral interval covers and the bound through rank three. At rank four it covers up to six labels. [Colour tests](results/palettes_control.txt) · [Six-label check](results/palettes_six.txt) · [Review](reviews/palettes.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/144). This supporting result uses ordinary mathematics and a finite check. It leaves the actual-output question unchanged.

[A032](research/approaches/A032.md) and [C025](research/claims/C025.pdf) show that even arbitrary disjoint intervals can fall exponentially short. This does not settle fractional covers or output counts. [Evidence](results/overlap.md) · [918 axiom checks and two kernels](results/overlap.txt) · [Readers](reviews/overlap.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/141).

[A031](research/approaches/A031.md) rules out the [upward selector strategy](research/claims/C024.pdf) even with two erasures. It preserves matching in the examples. [Evidence](results/selector.md) · [888 axiom checks and two kernels](results/selector.txt) · [Readers](reviews/selector.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/134).

[A030](research/approaches/A030.md) raises the [rank-seven lower bound to 108](research/claims/C023.pdf) on paper. [Evidence](results/omissions.md) · [855 axiom checks and two kernels](results/omissions.txt) · [Readers](reviews/omissions.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/123).

[A029](research/approaches/A029.md) proves the [rank-six and rank-seven bounds](research/claims/C022.pdf) on paper. [Evidence](results/partner.md) · [833 axiom checks and two kernels](results/partner.txt) · [Readers](reviews/partner.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/118).

[A028](research/approaches/A028.md) proves the [paper bound through 60](research/claims/C021.pdf). [Clean replay](results/complement.md) · [823 axiom checks and two kernels](results/complement.txt) · [Readers](reviews/complement.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/113).

[A027](research/approaches/A027.md) bounds the [labels at a first failing rank](research/claims/C020.pdf#page=5). [Clean replay](results/local-rank.md) · [815 axiom checks and two kernels](results/local-rank.txt) · [Readings](reviews/local-rank.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/109).

[A026](research/approaches/A026.md) proves the [paper bound through 59](research/claims/C020.pdf). [Clean replay](results/22-private/README.md) · [806 axiom checks and two kernels](results/22-private/lean.txt) · [Readings](reviews/private.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/106).

[A025](research/approaches/A025.md) combines the [rank-six and adaptive results](research/claims/C019.pdf). [Clean replay](results/tables.md) · [797 exact axiom checks and two kernels](results/tables.txt) · [Readings](reviews/tables.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/96).

[A024](research/approaches/A024.md) extracts and realizes [the exact finite minimum](research/claims/C018.pdf). [Replay](results/families.md) · [789 exact axiom checks and two kernels](results/families.txt) · [Reviews](reviews/families.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/87).

[A023](research/approaches/A023.md) proves the [jump from 31 through 56](research/claims/C017.pdf) in Lean. [Current checks](results/endpoints.md) · [646 exact axiom checks and kernel replay](results/endpoints.txt) · [Readings](reviews/endpoints.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/83).

[A022](research/approaches/A022.md) gives the [earlier proof through 53](standalone/LayerBound.lean#L75). [Checks](results/layers.md) · [600 exact axiom checks and kernel replay](results/layers.txt) · [Readings](reviews/layers.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/76).

[A021](research/approaches/A021.md) adds the [complementary pairs paper](research/claims/C016.pdf). [Checks](results/tournament.md) · [585 exact axiom checks and kernel replay](results/tournament.txt) · [Independent reviews](reviews/tournament.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/71).

[A020](research/approaches/A020.md) records the first ten articles. [Build checks](results/journal.md) · [Internal comparisons](reviews/journal.md) · [Integration and public readback](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/65).

## Minimum sizes, step 5 of 5

Assuming representation through two in the [C017 setting](research/claims/C017.md), the only possible first missing sizes through 124 are **3, 7, 15, 31, 63**. [C014](research/claims/C014.pdf) excludes 8–14 and 16–30. [C017](research/claims/C017.md) excludes 32–56 in Lean. The ordinary proofs [C019](research/claims/C019.md), [C020](research/claims/C020.md) and [C021](research/claims/C021.md) reached 58, 59 and 60. [C022](research/claims/C022.md) settles rank six and gives the bound of 102 at rank seven. [C023](research/claims/C023.md) raises 102 to 108. [C026](research/claims/C026.md) raises 108 to 109 and [C027](research/claims/C027.md) reaches 110. [C028](research/claims/C028.md) reaches 111. The [cross-label](notes/2026-12-15-a040-seven.md), [intersection](notes/2026-12-15-a040-intersection.md) and [repeated omissions](notes/2026-12-15-a040-114.md) arguments raise this to 112, 113 and 114 on paper. The [two-loss tree](notes/2026-12-15-a040-115.md) raises this to 115. [Deletion](notes/2026-12-15-a040-delete.md) and [strict increases on projection](notes/2026-12-15-a040-117.md) raise it to 117. Counting [shared pairs](notes/2026-12-15-a040-118.md), [ordered pairs](notes/2026-12-15-a040-119.md) and [pairs sharing two values](notes/2026-12-15-a040-120.md) gives 118, 119 and 120. The [triple comparison](notes/2026-12-15-a040-triples.md) and stronger projection bounds raise the minimum to [at least 121](notes/2026-12-15-a040-121.md). Counting [single and repeated pairs](notes/2026-12-15-a040-122.md) raises the minimum to 122. Counting [induced matchings](notes/2026-12-15-a040-123.md) raises it to 123. The [support and omission bounds](notes/2026-12-15-a040-124.md) give at least 124. The [comparison at 17 and 18 labels](notes/2026-12-15-a040-donor125.md) raises the minimum to 125. The finite comparisons were replayed for each step. Lean checks the [projection](standalone/FibreBound.lean), [pair exclusion](standalone/IncidenceCost.lean#L17), [common omission](standalone/Repricing.lean#L69), [propagation](standalone/OneExtra.lean#L15), [count on nonempty inputs](standalone/OneExtra.lean#L155) and [conditional comparison](standalone/OneExtra.lean#L128).

[A019](research/approaches/A019.md) remains active. [C018](research/claims/C018.md) proves extraction and realization at the minimum. Its Theorem 4.2 reduces the proposed spectrum in both directions to an inequality about all ranks. If the inequality fails, the least failing rank is at least seven. The fewest labels m must satisfy k+2 ≤ m and 2(2m+7)² < (2^(k−1)+m+7)² by [C020](research/claims/C020.pdf#page=5), and there can be no free (k−1)-set. The next interval is **125–126**. At rank seven a smallest counterexample at either remaining size has [at most 27 labels](notes/2026-12-15-a040-outer126.md). At budget 125 the [bounded draft](notes/2026-12-15-a040-focus125-limits.md) completes the crossing argument from [cross125](notes/2026-12-15-a040-cross125.md). An active centre would require 11–17 labels and six inactive marks. If all centres are inactive, 12–27 labels remain and shared incidents beyond the first must total at least eight over the unordered pairs. [Review and scope](reviews/a040_focus125.md). The [cover counterexamples](notes/2026-12-15-a040-palettes.md) rule out a stronger conjecture while leaving the image bound open. [C029](research/claims/C029.md) counts overlapping failures at one label with a common part. At a first failing rank all its premises hold. The unrestricted local bound would already imply the full inequality. The equivalence persists even with all coatoms and no free (k−1)-set. [C030](research/claims/C030.md) rules out averaging in general. [Test the small excess case](research/approaches/A038.md#remaining-test) with a sublinear loss in the exponent. Uniform greedy paths fall short on [five labels](research/approaches/A030.md). Continue the [fractional cover test](research/approaches/A032.md) and the [erasure question](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/94). [Numerical question](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/58) · [Models](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/57).

[C016](research/claims/C016.md) settles the finite count on k+1 labels for every k ≥ 2. It gives the earlier bound of [8 to 30 labels](standalone/TournamentTable.lean#L97) used in C017. Three [examples](results/tournament_control.txt) rule out shortcuts involving triples. They leave the bound open.

[C015](research/claims/C015.pdf) shows that any nontrivial total algebra with K and S admits pairwise disjoint proper application embeddings. This rules out strengthening surjective rigidity to all nonconstant endomorphisms. The embeddings omit bottom when the ordered assumptions hold. No conclusion follows for all strict embeddings or embeddings whose combinators work on the whole target.

[Checks and scope](results/spectrum.md) · [574 exact axiom checks and kernel replay](results/spectrum.txt) · [Reviews](reviews/spectrum.md) · [Sources](sources/spectrum.md). The issue log records the final commits and file releases. The open questions do not reserve write paths.

## Uniform sharpness, step 4 of 5

[C013](research/claims/C013.pdf) constructs a rigid extensional model for each n ≥ 2. Its first missing size is 2^n − 1. It represents all continuous maps with a bounded range. The missing map and a represented map below identity have the same range and agree on every closed input. Every smaller coherence level fails. The examples prove attainability. To classify the minima one must still show that every minimum has this form or exhibit a different one.

[Sharp theorem](standalone/Uniform.lean#L46) · [Precise scope](research/claims/C013.md) · [LaTeX](research/claims/C013.tex) · [Replay](results/uniform.md) · [Reviews](reviews/uniform.md) · [Sources](sources/uniform.md) · [A018](research/approaches/A018.md) · [Integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/50). The step 4 check covered 468 exact axiom sets and two kernels.

## Seven outputs, step 3 of 5

[C012](research/claims/C012.pdf) attains the bound from C011 at n = 3. A rigid extensional λ-model represents every bounded continuous map and every continuous map through six values. One continuous map with seven values is missing. A represented map below the identity has the same range and agrees on all closed inputs. Every surjective application endomorphism is the identity.

[Claim and declarations](research/claims/C012.md) · [LaTeX](research/claims/C012.tex) · [Fresh replay](results/seven.md) · [Reviews](reviews/seven.md) · [Sources](sources/seven.md) · [A016](research/approaches/A016.md). The clean standalone check covers 294 exact axiom sets. Both kernels accepted the export. See [issue 43](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/43) for the public readback.

C013 extends this result to n ≥ 2. A witness of some cube size does not determine the minimum. [C015](research/claims/C015.md) supplies proper injective application endomorphisms.

## Reading and verification

Earlier editions remain in Git history. Markdown claim pages index the results and evidence. [First six papers](results/tidy.md) · [Conversion audit](results/publication.md) · [Seventh and C011 update](results/seven.md) · [Uniform construction](results/uniform.md).

## Finite representation, step 2 of 5

[C011](research/claims/C011.md) proves the 2^n − 1 sufficiency bound for n-coherent Scott domains, a finite witness using two copies of a truncated cube, and the criterion by domination. C009 is sharp for n = 2. The [proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/2049ab056a9b87a7cc271fe22b39f08f2d026f3b/standalone) passed 186 exact axiom checks and both kernels.

[LaTeX](research/claims/C011.tex) · [PDF](research/claims/C011.pdf) · [Verification](results/cubes.md) · [Review](reviews/cubes.md) · [Sources](sources/cubes.md). A014 ownership released. C012 supplies the matching example at seven. The general spectrum is open.

## Finite ranges, step 1 of 5

[C010](research/claims/C010.md) proves the three-to-six implication with bounded representation, meets and comparison of normalized rows. The [rigid model](research/claims/C009.md) admits only the identity as a surjective application endomorphism. Every nonconstant application homomorphism from it is injective. See [prior work on simplicity](sources/finite.md).

[Paper](research/claims/C010.pdf) · [Review](reviews/finite.md) · [Clean replay](results/finite.md) · [Issue 30](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/30). The [proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/3a6a882898d3d6a6b7d628375cb7c534ff51ad36/standalone) passed all 150 axiom checks and both kernels. A013 ownership released. A first failure at seven still requires a model.

## Rigid extensional separation

13 December 2026. [C009](research/claims/C009.md) gives an extensional pointed dcpo model satisfying C006. Every bijection preserving application fixes every point. Every continuous map with an upper bound on its range has a representative. A missing continuous map and a represented one have the same three-element range and agree on every closed term value. The underlying order still admits argument exchange.

[Paper](research/claims/C009.pdf) · [Review](reviews/rigid.md) · [Verification](results/rigid.md) · [Issue 26](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/26). The [proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/d978561004ad5c0cc7d5b5e02d28211c6f0c62a4/standalone) passed all 128 axiom checks and both kernel replays, including the earlier examples. C008 uses the fork and C009 the chain in the shared construction. No continuing file ownership.

## Extensional separation

13 December 2026. [C008](research/claims/C008.md) gives a nontrivial extensional instance of C006 without full representation. Both inverse laws hold on the continuous maps preserving two named relations. Every bounded-range continuous map is represented and the smallest missing range has three values. An involution preserves order and application, fixes every closed value and still has no representative. Two continuous maps with the same range and the same action on all closed inputs can therefore differ in representability. The [βη soundness proof](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/0c6d5c12847dc8023d4f69dfdfed39eb26890ef1/standalone/EtaModel.lean#L152) and the C006 equation give strict inclusion of λβη in this model's closed theory.

[Paper](research/claims/C008.pdf) · [Review](reviews/eta.md) · [Verification](results/eta.md) · [Issue 21](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/21) · [Issue 23](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/23). The [final proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/0c6d5c12847dc8023d4f69dfdfed39eb26890ef1/standalone) passed 105 exact axiom checks and both kernel replays. No continuing file ownership.

## A nontrivial model without full representation

13 December 2026. [C007](research/claims/C007.md) satisfies the meet, ordered normalization, increasing sequence and binary hypotheses of C006 in every environment. Its points form a pointed dcpo. A self-map has a representative exactly when it is Scott-continuous and preserves the extra relation. Every continuous map with at most two outputs passes. A map with exactly three fails. The carrier has distinct points with identical rows. The extensional model above uses different points and an additional relation.

[Paper](research/claims/C007.pdf) · [Review](reviews/cliques.md) · [Clean replay](results/cliques.md) · [Issue 17](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/17). The [proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/30318f987ac4f10c5623c4f817dc61a7d9bd6ac6/standalone) passed 63 exact axiom checks and both kernel replays. No continuing file ownership.

## Finite contexts and restricted assumptions

[Context theorem](research/claims/C005.md) · [Binary tests](research/claims/C006.md) · [Paper](research/claims/TLCA22.pdf) · [Verification](results/context.md) · [Review](reviews/context.md)

13 December 2026. For each finite context a single prefix sends every term to the same least term value and preserves and reflects βη-conversion. The two closed exclusions follow at zero variables. A sequence of small points replaces the arbitrary family in the stopping proof. The new proof of bottom uses directed completeness.

The restricted result assumes ordered normalization of rows and continuous application for existing directed suprema. A meet of K and L suffices for the order argument. The counter needs only its binary tests and either increasing sequence suprema or N(x) ≤ x. C007 verifies the first alternative without full representation.

[1038fd6](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/1038fd6b8954b49bea2ee06ab0ed46c66622b3ec/standalone) passed 40 exact axiom checks and both kernel replays. [Issue 12](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/12) records main integration, remote checks and release of claims. Both independent readings are recorded. No continuing file ownership.

## Direct proof

[C002](research/claims/C002.md) proves compact prime separation in the original order and gives a second proof of the same equation. [Review](reviews/direct.md) and [fresh Lean and Nanoda replay](results/direct.md) passed at a25ef68. Both paths remain in the audit. [Issue 5](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/5) records integration. No file claims retained.

## Original integration

13 December 2026. The proof check is pinned to [1e0736d](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/1e0736d5166759d37d0fc95aa946a249ed42ed59). [4d76a67](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/4d76a674264db7a7d35187f5dcd4d34bf818af73) changes only the CI installer. The integration adds documents and review evidence. The [issue log](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/1) records the final main revision, CI and release of scope and verification claims. No continuing ownership.

## Earlier standalone proof

[Original text](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/74f5c969d5a957553dfee58f4b7030174d20567a/research/claims/C004.md) · [Syntax](research/claims/C003.md) · [Verification](results/standalone.md) · [Reviews](reviews/standalone.md)

[C003 and C004](research/INDEX.md) give a self-contained proof of both exclusions. For the counter T the common equation is T K = T I. The proof uses Lean 4.36.0 and Std only. It was informed by Peng's strategy and assumes none of his lemmas. [A005](research/approaches/A005.md) records the failed conditional proof and its repair.

The [checked source](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/85d51c3e67d01abb54cb7796d01cb7b4464e27f8/standalone) passed 24 exact axiom checks and both kernel replays. There is no remaining mathematical gap for these model laws. [Issue 6](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/6) records integration and CI. No continuing file claims.
