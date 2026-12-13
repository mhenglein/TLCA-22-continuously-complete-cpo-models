# Source guide

Checked 13 December 2026. Links point to the authors or public repositories. No paper is redistributed here.

## Question and resolution

- Furio Honsell, [TLCA 22](https://tlca.di.unito.it/opltlca/problem22.pdf), p. 1. Submitted 20 April 2007, sheet updated 4 February 2014. It specifies closed terms and all Scott-continuous self-maps. The [2014 anthology](https://tlca.di.unito.it/opltlca/opltlcase2.html) predates the resolution.
- Furio Honsell and Gordon Plotkin, [On the completeness of order-theoretic models](https://homepages.inf.ed.ac.uk/gdp/publications/Completeness_lambda.pdf), 2009, §2, manuscript pp. 4-5. They distinguish ω-chain and directed completeness, order and pointedness, and define retract models. Here we take the dcpo reading dictated by Scott continuity. No claim about a problem using only increasing countable chains.
- Xuyang Peng, [Scott Models and the Complexity of the Omega Rule](https://hexagonmath.org/pdf/2612.01328v1), [Hexagon 2612.01328v1](https://hexagonmath.org/abs/2612.01328v1), 12 December 2026. Theorem 1.3 (p. 2), §2 (pp. 3-4), Lemma 3.1 (p. 5), Lemma 4.1 and Proposition 4.2 (pp. 5-7), Lemma 5.1 (p. 7), (8) (p. 8), Proposition 5.3 (p. 9). Hexagon labels the text primarily AI-generated and reports no human understanding at deposit. This is a preprint. The source was flagged by the parent research thread on 13 December and located independently on Hexagon. No claim of a TLCA list update, peer review or new discovery here.
- [Author PDF at cc18822](https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/scott-models-and-the-complexity-of-the-omega-rule.pdf) and [Lean source at f4a9663](https://github.com/Galuisss/scott-models-and-the-complexity-of-the-omega-rule/blob/f4a96633fa508340a7f4743853e9401095ad109d/Scott.lean) both have Git commit dates of 12 December UTC. The two PDF texts agree in §§2-5 after removing whitespace (pdftotext -layout). The [author's run](https://github.com/Galuisss/scott-models-and-the-complexity-of-the-omega-rule/actions/runs/48910078574) built the larger development. Our check targets only the Scott result. See the [scope proof](../research/claims/C001.md).

## Boundaries of earlier results

- Di Gianantonio, Honsell and Plotkin, [Uncountable Limits and the Lambda Calculus](https://era.ed.ac.uk/items/ec42aaf4-b12e-4c40-ba2d-faa037450f7a), 1995, [manuscript](https://era.ed.ac.uk/bitstreams/839d0eb0-5e35-450b-98aa-07f86caa5d3d/download), Definitions 3-4 and §5. Theorem 4 constructs a minimum theory within their CPO category by a logical relation. Theorem 5 obtains exact λβη in CPO₁. Both categories have pointed carriers with ω and ω₁ chain joins. The latter requires morphisms to preserve only the ω₁ joins. [Definition 9 test](../research/approaches/A003.md).
- Peter Selinger, [Order-incompleteness and finite lambda reduction models](https://www.mathstat.dal.ca/~selinger/papers/cmaa.pdf), 2003, Theorem 2.3 and Corollary 2.4. Exactness forces distinct closed values to be incomparable. This alone does not place bottom among closed values.
- Alberto Carraro and Antonino Salibra, [LICS 2009, pp. 91-100](https://doi.org/10.1109/LICS.2009.22), [text](https://www.academia.edu/75203110/Reflexive_Scott_Domains_are_Not_Complete_for_the_Extensional_Lambda_Calculus). §II uses bounded-complete algebraic CPOs as Scott domains. Definition 14 and Example 17 describe iwebs and filter models. Theorem 42 excludes either exact theory for individual iweb-models, including the indicated filter models living in Cpo. Corollary 43 excludes exact λβη for extensional reflexive Scott domains. Theorem 44 gives a common extra equation for that extensional class. Do not extend Theorem 42 to arbitrary nonextensional retracts on the basis of the carrier alone.
- Bucciarelli, Carraro and Salibra, [Minimal lambda-theories by ultraproducts](https://arxiv.org/pdf/1303.7329), 2013. Theorem 3.1 requires the finite intersection and ultraproduct properties. Theorems 4.4 and 4.5 and the conclusion give applications to i-models and subclasses including filter models. Minimum within a class need not mean λβ. We use neither of these constructions to transfer Peng's result.

**Discovery limits.** Early keyword and repository searches missed the new title. A [citation query](https://api.openalex.org/works?filter=cites:W2136240238&per_page=10&select=title,publication_year,doi) for the LICS record returned eight indexed items. It missed Peng. Neither citation lists nor repository search establish priority.

## SHA-256 of retrieved files

| File | Digest |
| --- | --- |
| Original sheet | `14a6e75708a05d356f80a807e00774f3fc91e6e1aa3474a618d45aa0bd173921` |
| Peng, author PDF | `ff37dc5717ef4f336f03aafa8ba963f00e1b1ee45611d284f5b8dfb802a67cac` |
| Peng, Hexagon v1 with stamp | `8409668edeb1199ae649cacc7e94e55fcaafdfdeebd3df8e5ffd257f01440454` |
| Honsell and Plotkin | `9c1d5050bbf3e60a66b4d43fddcf9c29c2feaa31709253f0bec2807d6eb404d7` |
| Uncountable Limits | `bc2a5d4d7de78697cc15bfc0fea5c8f9cd2ea4fb88823a4b98e4c30ca77668de` |
| Selinger | `de6564164fba8bd1a59fb2926ac02b0c731728ad418a2bb4a693a9e6738e3ef0` |
| Ultraproducts | `4d646df8f6ab02ea3c53f0b8b91367a6fddfef6318ec1ee3ef4c027fc706a9a3` |
