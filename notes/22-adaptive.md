# When can a membership query start a full tree?

13 December 2026 · [#92](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/92) · [Fixed traces](22-vc.md) · [Verification](../results/22-vc/adaptive.md)

**Partial answer.** Depth k always exists for m ≤ k+1. At k = 4 it also exists for arbitrary m when C fixes singletons. At k ≥ 5 even a query that occurs alone in the image need not work first. The universal statement remains open.

Take the table C of #58 on m labels V, with every input of size below k, including empty, and S ⊆ C(S) ⊊ V, increasing for inclusion. Extend by V on larger inputs. Write H(S) = V ∖ C(V ∖ S). This increasing map satisfies H(S) ⊆ S. It loses at most d = m−k elements of S. Otherwise a (d+1)-subset of lost elements would have empty output by monotonicity and contractivity, contrary to properness on the complementary input. Complementing outputs swaps the two answers to every query. Input complementation just reindexes rows.

A depth-k tree asks an output membership question at every internal node. Both children must support the remaining depth, with at least one output per leaf. Distinct leaves force distinct outputs. H includes empty, corresponding to the extra top of C, so success gives at least 2^k−1 proper values.

## One extra label, all ranks

At d = 0 the extended table is the identity. At d = 1 we prove the stronger statement for **every** increasing contractive H losing at most one element, even if it retains some singleton inputs. On n labels it supports depth max(n−1,0).

Induct on n. For n ≤ 1 use the empty query sequence. Otherwise choose any two labels. At least one, say i, survives in their pair. Query i. For the negative answer use only inputs omitting i and apply induction. For the positive answer insert i into every input on the remaining labels. Project outputs away from i. The projected map f still loses at most one. Only use inputs satisfying P, meaning i survives. This is upward closed, holds on some singleton, and any singleton failing P retains its own label under f.

Here is the conditional step on r < n labels, by induction on r. Under precisely those three conditions on P and the same map hypotheses, obtain depth r−1. Choose j with P({j}). At r = 1 use this witness.

- If any b different from j survives its singleton, query b. Fix that input bit to the answer, then project away b. This realizes both answers by monotonicity and contractivity. The projected problem in each child retains the good singleton j. A singleton failing the new condition already failed before adding b, so its own label survives. Recurse.
- Otherwise every singleton is good, and some singleton has empty projected output since r ≥ 2. Use the unconditional induction hypothesis on r labels. All nonempty input witnesses are good, and that erased singleton can replace any empty input witness.

This proves the conditional step without assuming an answer to the main induction at the current size. Both children of i have depth n−2. The [Lean proof](../standalone/TraceBoundAdaptive.lean) checks this argument for arbitrary finite lists of distinct labels. Its trees use input witnesses. The [cover lemma](../standalone/TraceBoundCover.lean#L13) puts each witness in the correct half of a covering list using agreement on active labels only. Taking one representative per distinct output gives the image bound.

## Rank four with fixed singletons

First reduce to all singleton and one-label-complement outputs in H. If C lacks V ∖ {x}, restrict inputs and intersect outputs with V ∖ {x}. Properness survives and every resulting tree lifts. The fixed singleton property survives too. Repeat until all one-label complements occur, which happens at the latest at m = k. Complementation now gives both layers in H. This reduction does **not** justify imposing fixed singletons on an arbitrary tree counterexample.

Write D(a,b) = H(V ∖ {a,b}) for distinct labels. Each such set has size at least two. Pick a label p and a largest possible class J of labels a ≠ p with a common value D(p,a) = W, maximizing over p too. Choose j in W. Then j lies outside J and differs from p. For some a in J we must have D(j,p) ≠ D(j,a). Otherwise at j the class containing p would contain all of J as well.

Choose x in H(V ∖ {j,p,a}), nonempty by the loss bound. Then x belongs to D(j,p), D(j,a) and W. Query x. The absent branch contains the restriction to inputs avoiding x. This map on m−1 labels still loses at most m−4 elements. It supports depth three by the [rank-three shattering proof](22-vc.md). With V′=V ∖ {x}, use V′ ∖ H(V′ ∖ T) for |T|<3 and V′ otherwise. The loss bound makes the short outputs proper. Top is witnessed by H(∅)=∅ after complementation. Every pattern therefore lifts with all queried bits preserved.

On the present branch query j.

- When j is absent use {x}, D(j,p), D(j,a), V ∖ {j}. The two middle sets are distinct, each strictly between the endpoints. A label distinguishing the middle sets splits the four rows two against two. One more question on each side suffices.
- When j is present use W, V ∖ {p}, V ∖ {a}, V. The questions p and a realize all four patterns.

An earlier attempt chose two distinct middle sets first. This missed the need for an output containing x,j while omitting both other labels. Maximizing the class gives that witness W.

## Two extra labels, an obstruction to arbitrary first queries

For m ≥ 7 let k = m−2, V = {0,…,m−1}, z = m−1. Define H as follows.

- Output empty up to size two and return the input at size m−1 or larger.
- On {0,1,2} return {0}. On {3,4,z} return {z}.
- Otherwise keep the input except that 0 requires both 1,2 and z requires both 3,4.

The ordinary rule is monotone. The two exceptional triples only discard labels and all smaller inputs give empty. The forced boundary layers preserve inclusion. Loss is at most two. Complementation gives an admissible C fixing singleton inputs. Every one-label complement occurs as an output. Indeed H realizes the singletons 0,z on the exceptional triples, and every ordinary label b alone on {0,b,z}. Thus for each i a triple U satisfies H(U)={i}, so C(V ∖ U)=V ∖ {i}. These witnesses have size m−3. The m−1 element inputs are outside the short domain.

Exactly 5 + 2^(m−4) + 2^(m−6) outputs contain 0. Apart from {0} and the two complements missing 1 or 2, they contain 012. Without z any subset of the m−4 remaining ordinary labels can be used (for 012 alone use input 012z). With z require 34 too, except for the two complements missing 3 or 4. Every listed value is attained by itself unless another input was specified.

This is below 2^(m−3) for m ≥ 7. Thus 0 fails as a first query despite being retained on a smallest nonempty input. The one-loss argument cannot generalize by simply picking any winner of a (d+1)-set. At m = 7 query 1 works by direct enumeration. More generally the m−2 ordinary coordinates realize every trace of size at least three using the trace itself. All their pairs occur as traces by adding 0 to a pair. Singletons and empty already occur. Thus these tables support full depth.

**Next gap.** Find a selection rule for a good first query at d = 2 without the fixed singleton assumption. Neither this obstruction nor the depth results give a numerical counterexample or a model under C017. No use of A024.
