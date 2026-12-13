# Compact steps, coherence and finite retractions

13 December 2026 · [Search scope](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/40) · [A014](../research/approaches/A014.md) · [C011](../research/claims/C011.md)

## Prior domain theory

Andrej Bauer, Gordon Plotkin and Dana Scott, [Cartesian Closed Categories of Separable Scott Domains](https://homepages.inf.ed.ac.uk/gdp/publications/Classification.pdf), author version dated 1 June 2013, Theoretical Computer Science 546 (2014), pp. 17–29. The pointers below use the PDF pages of the author version.

- Figure 1 and p. 3 give the truncated cubes. Removing the top of the powerset of n points gives exactly 2^n − 1 points.
- The discussion on p. 4 covers boundedness, minimal inconsistency and compact witnesses. Page 5 states the compact step basis for continuous function spaces. The step itself being compact in the full function space does not by itself say that its code is compact in a carrier. In [Step.compact](../standalone/StepCodes.lean#L65), evaluate the directed supremum at the trigger and use row order reflection.
- [Proposition 3.1 and the following remark](https://homepages.inf.ed.ac.uk/gdp/publications/Classification.pdf#page=5) link n-coherence, the size of minimally inconsistent sets and retractions of truncated cubes. By that point the authors work with separable domains. We use their terminology and prove the needed order statements directly, without separability. We test subfamilies of size at most n. For sets of size at least n, any smaller failing subfamily can be extended to size n. For smaller sets the at-most formulation includes the whole set.

## Representation

- [Furio Honsell, TLCA 22](https://tlca.di.unito.it/opltlca/problem22.pdf), submitted 20 April 2007, updated 4 February 2014, p. 1. Full representation here has the meaning used there. Our added domain and reflection hypotheses are specific to this follow-up.
- Furio Honsell and Gordon Plotkin, [On the completeness of order-theoretic models of the λ-calculus](https://homepages.inf.ed.ac.uk/gdp/publications/Completeness_lambda.pdf#page=4), 2009, PDF pp. 4–5. They distinguish order extensionality and chain versus directed completeness. Their retract model definition uses a retraction of the full continuous function space. The two retractions in C011 instead concern proper subsets of a finite index set.
- Fabio Alessi, Franco Barbanera and Mariangiola Dezani-Ciancaglini, [Tailoring Filter Models](https://users.dimi.uniud.it/~fabio.alessi/folder/Pubblicazioni/abd.pdf#page=8), TYPES 2003, LNCS 3085 (2004). PDF p. 8, Definition 13 and Lemma 2, and p. 9, Theorem 2(ii)(4), discuss representation via finite step tests and a beta preorder condition for filter models. We assume no type preorder. Examples missing step maps lack our binary premise.
- Giulio Manzonetto and Antonino Salibra, [Applying Universal Algebra to Lambda Calculus](https://www.irif.fr/~gmanzone/papers/ms08.pdf#page=25), author PDF p. 25, Proposition 5(i). Their binary cuts prove simplicity. See [C010 source notes](finite.md). Here a binary selector between codes lets us prove equality of a row at one chosen input.

## Provenance and limits

The 13 December draft proposed the size bound and a transfer between two copies. The checked argument simplifies the domination step by taking a meet of codes and uses an explicit outside test in the second projection. The independent search and the integrator's readback distinguished classical order results from the representation statements. No matching implication or finite transfer theorem was located in this search. It cannot establish priority. No result here classifies the smallest missing sizes or supplies a model sharp at seven.
