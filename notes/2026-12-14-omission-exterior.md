# Both exterior tests can fail on the same middle layer

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof

Let H be an increasing contraction of loss at most d on m=k+d labels V. On inputs of size d+r, we ask for binom(k,r) distinct outputs. The [two linear tests](2026-12-14-omission-spectral.md) use vectors u_i in a k-space E, one per label. Work in its exterior algebra. In the natural label order set

    g_S = ∏_{i∈S}(1+u_i),           χ_j(S) = [g_S]_j,

where brackets take the homogeneous part of degree j. For every output Y on that layer use the point row χ_r(Y), or the color row χ_{k−r}(V−Y). In either case rank binom(k,r) would prove the count. Generic means using independent indeterminates for all vector entries.

**Result.** In characteristic two there are actual maps on which **both** generic ranks fall short at r=k/2, with k even and arbitrarily large. The same examples fail a third test, full rank 2^k of the g_Y across the entire image. No specialization can recover these ranks since the minors are polynomials. The point test fails even over arbitrary fields and even using each r-tuple in each row separately.

The image and layer counts on these maps are large. Thus this refutes proof methods for the [layer question](2026-12-14-omission-layers.md). The [model conjecture](../research/approaches/A040.md#model-scope) remains open.

## A pair obstruction

Start with k≥4 and a selector on the (d+1)-sets of V. Join different winners on sets differing by one swap in a graph G. Suppose

    δ = binom(k,2) − |E(G)| − k − 1 > 0.

The [sparse forbidden graph](2026-12-14-omission-avoid.md) gives such examples with δ at least a constant times md ln d for arbitrarily large d=o(k). Through size d+2 return the union of all winners in the input. On larger inputs return the entire input. This is increasing and contractive. It loses at most d labels because any d+1 lost labels would include their own winner. Every output on an input of size at most d+2 is a clique of G, including the empty and singleton cases.

At r=2 all individual wedges inside these cliques span dimension at most |E(G)|, over any field. We prove a complementary statement in characteristic two. **All** color rows χ_{k−2}(V−Y), even using outputs from the whole cube, span dimension at most 1+k+|E(G)|. Indeed large inputs give zero since their complements have size at most k−3. What matters is the following calculation for a clique.

## Complementary rows from cliques

First take k even. Fix a volume functional on the top exterior power. Write

    t_S = χ₁(S),       Ω_S = χ₂(S),       c_S = vol(χ_k(S)),
    B_S(z,w) = vol(z ∧ w ∧ χ_{k−2}(S)).

Regard Ω_S as a map E*→E by contraction, and B_S as a map E→E*. The correspondence between χ_{k−2} and B is a linear isomorphism, as seen by complementing basis indices. We claim

    B_S Ω_S = c_S I.

Indeed for a covector λ, contraction obeys the product rule with no signs in characteristic two. Since (1+u_i)²=1,

    ι_λ g_S = (λ(t_S) + ∑_{i∈S} λ(u_i) u_i) g_S.

In degree one this gives Ω_S λ = λ(t_S)t_S + ∑ λ(u_i)u_i. In degree k−1 use t_S∧χ_{k−2}(S)=χ_{k−1}(S), since each term occurs k−1 times. Thus ι_λ χ_k(S)=(Ω_S λ)∧χ_{k−2}(S). Wedging with z and applying volume gives the claim.

The map Ω_V is invertible generically since c_V≠0, witnessed by taking k basis vectors and all other vectors zero. Put Q=Ω_V^(-1), itself alternating. For S=V−Y the image of Ω_V−Ω_S is contained in

    L_Y = span({t_V} ∪ {u_i : i∈Y}),

since the difference is Ω_Y + t_S∧t_Y. Therefore

    B_S − c_S Q = Q (Ω_V−Ω_S) B_S

has image contained in Q L_Y, using also Ω_S B_S=c_S I by transposition. An alternating matrix with image inside a subspace W of E* belongs to the second exterior power of W, by extending a basis of W. For clique Y this leaves just

* the common matrix Q,
* the space Qt_V ∧ E* of dimension at most k−1,
* the wedges Qu_i ∧ Qu_j on edges of G.

This proves the desired upper bound, even with a unit to spare. It makes no assumption that Ω_S is invertible.

For k odd append a new basis vector z to E and include its label in every S and in V, never in Y. The same argument applies in dimension k+1. The new top coefficient at V is the old c_V times the chosen volume normalization and is still nonzero. Extracting the terms involving z from the new degree k−1 rows recovers χ_{k−2}(S). Thus the bound 1+k+|E(G)| holds in this case too.

In characteristic two multiplication by g_V is its own inverse and takes g_Y to g_{V−Y}. Consequently projection to degree k−2 after this multiplication is a surjective linear map on the full exterior algebra onto its degree k−2 part. Its image on the span of the g_Y misses at least δ dimensions. This proves the full rank defect already on the original ground set.

## Move both failures to the middle

Append f=k+2d−4 new labels. Preserve all selected new labels and apply H to the old part. The new rank is K=k+f and the middle degree is r=K/2=m−2. Use generic vectors in dimension K. The quotient by the span of the new labels gives generic vectors on the old labels in dimension k. Indeed over the field of the new entries the quotient is a fixed surjection, so the projected entries remain algebraically independent in any chosen basis. The quotient by the span of the old vectors has dimension K−m=r−2.

The two spaces of pulled-back covectors are disjoint, since the old and new vectors together span the ambient space. Wedge products of bases from these two spaces give independent tensors of the appropriate bidegree, by extending the combined basis. In particular wedging with any fixed nonzero form on the second quotient is injective on forms from the first quotient.

Take alternating 2-forms on the first quotient annihilating all old edge wedges, a space of dimension at least δ. Wedge each with a top form on the second quotient. On an r-tuple from an output at input size d+r this vanishes unless it contains exactly two old labels. In that case at least r−2 new labels were selected, so the old input had size at most d+2. The two old labels are an edge, giving zero again. This proves the point failure in all characteristics.

In characteristic two use the at least δ independent forms of degree k−2 killing all old complementary rows on the first quotient. Wedge each with any fixed nonzero degree-d form on the second quotient, possible since r−2≥d. The result has degree r. Evaluation on a new complementary row of degree r factors as the old complementary evaluation at degree k−2 times the degree-d evaluation on missing new labels. Indeed only that split of the labels contributes. The first factor always vanishes. This kills every color row at the middle, and in fact the complementary row of degree r at **every** input. Multiplication by the product over the entire enlarged alphabet now proves the full rank defect for the enlarged map as well.

## Check against actual counts

Fix any d+3 old labels present. All other bits are then visible. More strongly, on every input of size at least d+3 on the old part all selected bits survive. Since d=o(k), on the original ground these inputs and the ones containing any prescribed old label have sizes (1−o(1))2^m and (1−o(1))2^(m−1) respectively. Adding free bits preserves these proportions, also for each new label. The reset through total size d can be made if desired without changing any of the large outputs or increasing the ranks.

On the enlarged middle layer all but an o(1) fraction have at least d+3 old labels by the same hypergeometric estimate as for the [balanced sets](2026-12-14-omission-avoid.md#actual-outputs). Indeed the mean number of old labels is at least m/2 and the variance is at most m. These inputs alone give more than binom(K,r) distinct outputs, since binom(K+d,d+r)/binom(K,r) tends to infinity. This does not address the size of the original image on the pair layer.

## Controls and remaining question

[Code](../results/omission_rank_exterior.py) · [Transcript](../results/omission_rank_exterior.txt). Run `python3 -B results/omission_rank_exterior.py` with Python 3.11 or later and assertions enabled. With seed 142207 this checks 5,440 matrix identities in dimensions 2,4,6,8 and four synthetic families using a matching as the graph G. The algebra checks use manageable dimensions and prescribed cliques to test identities, independently of whether a selector can realize the clique pattern there. The large selectors exist by the probabilistic proof.

**Open.** Can a direct count on the middle layer use the extra rows contributed by large outputs that the exterior tests discard?
