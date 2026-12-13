# Sources for rigid extensional separation

13 December 2026 · [C009](../research/claims/C009.md) · [Literature check](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/27) · [Earlier model comparisons](eta.md)

## Question and scope

Furio Honsell, [TLCA 22](https://tlca.di.unito.it/opltlca/problem22.pdf), p. 1, submitted 20 April 2007, revised sheet 4 February 2014. Full representation quantifies over every Scott-continuous endomap. The theory compares closed terms. C009 studies a weaker model. It misses a continuous map on three outputs even though the map agrees with a row at every closed term value. The two endomaps need not both denote terms. The [original answer](../research/claims/C001.md) is unchanged.

## Related results and limits

- Gordon Plotkin, [A Set-Theoretical Definition of Application, Part II, Theorem 7 and its consequence](https://homepages.inf.ed.ac.uk/gdp/publications/Set_Mod_lambda.pdf#page=73), PDF pp. 73-76. See the [Edinburgh record](https://era.ed.ac.uk/items/b938cdcd-3dae-493f-8007-40a162b48905) dated 5 November 2003 for the history of the two parts. Plotkin recovers order from application and equality for λβ models in CPO. His isomorphism consequence does not imply that every automorphism is trivial. C009 has only restricted representation. Its direct order test first identifies 0, then uses only cuts below a single point.
- Harold Schellinx, [Isomorphisms and Non-Isomorphisms of Graph Models](https://eprints.illc.uva.nl/id/eprint/1292/), ILLC ML-1990-01 (1990). The [abstract and Definition 1.1](https://eprints.illc.uva.nl/id/eprint/1292/1/ML-1990-01.text.pdf#page=5) describe the powerset setting. The literature reader points to Propositions 3.12-3.13 on automorphism groups, including rigidity for Pω. The present construction uses saturated coherent points, extensionality and two relations. A result about powerset graph models alone would not establish this conjunction. The repository record and opening pages were checked independently. A separate download of the full scan timed out, so this comparison uses no downstream premise about those propositions.
- Chantal Berline, [From computation to foundations via functions and application](https://doi.org/10.1016/S0304-3975%2800%2900057-8), TCS 249 (2000), Definitions 125-126, Proposition 127 and Example 132. See [C008 source notes](eta.md) on extensional ordered webs. The extra conditions on pairs of tokens in C009 restrict which continuous maps have graphs.
- Chantal Berline, Giulio Manzonetto and Antonino Salibra, [Effective λ-models versus recursively enumerable λ-theories](https://arxiv.org/pdf/0806.2264#page=14), arXiv:0806.2264v1, 13 June 2008. Definition 7.7 and Lemma 7.10(i), pp. 14-15, give a term transport inclusion for morphisms of partial pairs. Compare Theorem 4.1, p. 9, for isomorphisms. Our recolouring proof transports membership through a relation between points, with a separate check of coherence, entailment and generated inputs under abstraction. It never assumes that the change of leaves is a bijection or a function on all points.
- [Uncountable limits and the lambda calculus](https://era.ed.ac.uk/items/ec42aaf4-b12e-4c40-ba2d-faa037450f7a), Di Gianantonio, Honsell and Plotkin (1995), §5, Theorems 4-5. Keep the ω₁ setting distinct. All directed suprema and continuity tests here use arbitrary nonempty directed subsets.

## Provenance

The literature search covered applicative and graph-model automorphisms, determination of order, extensional webs, transport along morphisms and restrictions on continuous representation. The narrower comparison here makes no priority claim. These citations supply context. The [formal proof](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/d978561004ad5c0cc7d5b5e02d28211c6f0c62a4/standalone) starts with Lean's standard library.

The author-hosted Plotkin PDF yielded 387,507 bytes, SHA-256 `614b15f4ce038177c377ee2b6d454e00987067506e148d937d328031db21c659`. The [earlier source notes](cliques.md) and [C008 checksums](eta.md) cover Honsell, Berline and the arXiv text. No third-party paper is included.
