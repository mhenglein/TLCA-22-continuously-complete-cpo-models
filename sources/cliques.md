# Background on the two-relation model

13 December 2026 · [C007](../research/claims/C007.md) · [search task](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/18)

## What is being separated

Furio Honsell, [TLCA 22](https://tlca.di.unito.it/opltlca/problem22.pdf), p. 1, submitted 20 April 2007, sheet updated 4 February 2014. Full continuous completeness asks for a point representing each Scott-continuous map on the entire carrier. Thus one continuous function with no code suffices to refute that property for a particular model. The two questions about exact closed theories are separate. See the [original sources and attribution](README.md) and the [restricted theorem](../research/claims/C006.md).

## Why a second relation matters

1. Chantal Berline, [From computation to foundations via functions and application](https://doi.org/10.1016/S0304-3975%2800%2900057-8), Theoretical Computer Science 249 (2000), 81-161. [Text inspected](https://chorasimilarity.wordpress.com/wp-content/uploads/2026/10/berline-2000-untyped-lambda.pdf), §5.6.4, p. 139, Definitions 152-153. The continuous pcs construction uses a preorder, a coherence relation and codes indexed by a finite coherent demand and a result. The coherence condition for two codes tests output coherence when the demands can be combined.
2. Antonio Bucciarelli, Alberto Carraro and Antonino Salibra, [Minimal lambda-theories by ultraproducts](https://arxiv.org/pdf/1303.7329), EPTCS 113 (2013), 61-76, [DOI](https://doi.org/10.4204/EPTCS.113.8). See §2.4.1, p. 66, conditions (1) and (2) for pc-webs. Condition (1) makes this comparison explicit. The two demands {A}, {B} cannot coexist. Under that test alone, the codes with these demands and outputs A, C pass vacuously. In C007 they fail the extra test for R. This is a comparison of the specified token constructions. It makes no claim about every possible presentation of a domain.
3. LLHandbook project, [Handbook of Linear Logic](https://ll-handbook.pages.math.cnrs.fr/book/ll-handbook-public.pdf), early draft dated 6 March 2026. See §§5.2.1 and 5.2.3, pp. 147-149, Lemma 5.2.5 and Theorem 5.2.6 on traces of stable functions and evaluation on cliques. The authors flag this draft as incomplete. The comparison here concerns finite triggers. C007 takes every finite subpoint witnessing output membership. There is no minimality or uniqueness test on such demands.
4. Di Gianantonio, Honsell and Plotkin, [Uncountable limits and the lambda calculus](https://era.ed.ac.uk/items/ec42aaf4-b12e-4c40-ba2d-faa037450f7a), 1995, Definitions 3-4, §5 and Theorems 4-5. Logical relations also occur in the construction of a minimum theory there. See the [convention check](../research/approaches/A003.md). C007 uses ordinary directed suprema and a fixed relation on a single set of tokens. It neither takes an intersection of theories nor changes the meaning of continuity.

## Provenance and limits

The [outline](../research/approaches/A009.md) fixes the two relations before the proof. The [Lean development](../standalone/Web.lean) and [graph argument](../standalone/Cliques.lean) supply the construction directly. No lemma from these comparisons is required. The separate search and source check looked for coherent webs, stable function spaces and relation-preserving continuous maps in untyped models. We found related ingredients. We have no basis to claim priority for the example or the criterion.

SHA-256 of the PDF responses read on 13 December 2026, in order of Honsell, Berline, Bucciarelli et al. and the LLHandbook. The files are not redistributed. The earlier source guide covers the 1995 manuscript.

```text
14a6e75708a05d356f80a807e00774f3fc91e6e1aa3474a618d45aa0bd173921
6e0df21200843cccd4c56121e4808743ba45c3882881495effb04392277f460a
4d646df8f6ab02ea3c53f0b8b91367a6fddfef6318ec1ee3ef4c027fc706a9a3
33d8a9622e45afadab87f43fef7f8955c2645a211df681e3c72886f3dbc53116
```
