# One distribution for all upward restrictions

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs and finite certificates

## Question

Let H be an increasing contraction on all subsets of V, with |V|=m. Write ↑P for the sets containing P and call P empty when H(P)=∅. The largest size d of an empty P equals the maximum loss, since every X∖H(X) is empty by monotonicity. For an upward family F of inputs, consider the following strengthening of [matching](../research/approaches/A031.md#one-remaining-matching-question).

    |H[F]| ≥ min over empty P of |F ∩ ↑P|.                           (1)

Indeed adjoining P has fibres of size at most 2^d. With F the full cube, (1) asks for 2^k outputs where k=m−d.

We prove (1) in several cases with one distribution on empty P working for every F. These include loss one, empty pairs sharing a label and ordered combinations at arbitrary loss. More generally the **universal** form of (1) is equivalent to a simultaneous estimate even allowing all monotone enlargements of H. The universal assertion (1) is open.

## Three forms of the estimate

A packing is a set S of inputs with pairwise disjoint intervals [H(X),X]. We will use the following sufficient condition. There are probability laws on a packing S and an empty P such that for every upward F,

    E |S ∩ F| ≥ E |↑P ∩ F|.                                          (2)

This sufficient condition cannot be universal. With F the whole cube, (2) would imply a packing of size at least 2^k, contradicted by [C025](../research/claims/C025.md). Only the two marginal laws matter. Thus for every nonnegative increasing function f the expected sum of f on S is at least that on ↑P, by summing on upper level sets. Any choice of a point R(X)∈[H(X),X] gives different points on S. Hence all such choices satisfy |R[F]|≥E |↑P∩F|. This also bounds the total weight of a fractional point cover of the intervals on F. Every counted interval must contain weight at least one.

In between (1) and (2), ask for a law on empty P such that for **every** increasing contraction K with K(X)⊇H(X) and every upward F,

    |K[F]| ≥ E |↑P ∩ F|.                                             (3)

For any fixed loss cap, (1) for all H of all finite sizes within the cap is equivalent to (3) for all such H. One implication takes K=H in (3). Here is the converse.

Suppose no law in (3) works for H. For each empty P take the vector with coordinates |F∩↑P|−|K[F]| indexed by (K,F). The convex hull of these vectors misses the closed nonpositive orthant. At its nearest point to that orthant, the positive part w of the point is nonzero. Its dot product with every vector in the hull is at least its squared norm, by differentiating the squared distance along a segment. Approximate w by nonnegative rational weights retaining the strict inequalities. After scaling we have a list (K_i,F_i), 1≤i≤s with repetitions, on which the sum of the differences is strictly positive for every empty P.

Add s disjoint sets of b marker labels. Return all selected markers. Let J comprise the indices for which the entire marker set is selected. On the old labels use H if J is empty, K_i if J={i}, and the identity for |J|≥2. The result is an increasing contraction with exactly the old empty sets and thus the same maximum loss. Take the upward family with old-label slice ⋃_{i∈J} F_i. Different marker selections give disjoint outputs.

For any empty P the cone count minus the image count, divided by the number of marker selections, is the average of the slice differences. Empty J contributes zero. With p=2^(−b), each single index occurs alone with probability p(1−p)^(s−1). All multiple indices together cost at most binom(s,2)p²·2^m in absolute value. The average is strictly positive for every P when b is large enough. This violates (1). The enlargement of the ground set is why this implication is stated across all sizes.

## A consequence of Kleitman's conjecture

Let S be upward on a nonempty set E and meet each complementary pair. Then for some probability weights λ_i on E,

    |S ∩ F| ≥ ∑_{i∈E} λ_i |↑{i} ∩ F|        (every upward F).          (4)

This uses the theorem of Chang, Liu and Liu in the form proved by Ellis, Filmus and Friedgut. See [Chang, Liu and Liu, *A proof of Chvátal’s conjecture via a sharp correlation inequality*](https://arxiv.org/abs/2609.19123) and [Ellis, Filmus and Friedgut, *Chvátal’s conjecture: a proof from The Book*, Theorem 2](https://arxiv.org/pdf/2609.28404#page=4). We give the specialization and recall the spectral argument to make the weights explicit.

The family of sets whose complements miss S is intersecting and upward. Indeed it is contained in S, and two disjoint members would put the complement of one back in S. Extend it to a maximal intersecting family U. This is upward, has exactly one set from each complementary pair, and lies in S, since any set outside S has its complement in the starting family. To see the pair assertion, if neither side is in U each nonempty side must miss some member of U by maximality, contradicting intersection. The full set always belongs to U. Apply the downward inequality below with D the complement of F as a family. Subtract from |U|=|↑{i}|=2^(|E|−1) to obtain (4).

Write h=2𝟙_U−1. With Walsh characters χ_A(B)=(−1)^|A∩B| take the normalized coefficients ĥ(A) given by averaging hχ_A. For each nonempty A choose any i(A)∈A and give weight ĥ(A)² to i(A). Parseval and ĥ(∅)=0 give total weight one. The claim needed above is

    |D ∩ U| ≤ ∑ λ_i |D ∩ ↑{i}|      (D downward).

The symmetric matrix M with entries ĥ(X△Y) is multiplication by h in the Walsh basis. Compress it to the rows and columns of D. For each B∈U∩D the indicator of subsets of B is supported in D. Its Walsh expansion uses only subsets of E∖B, all outside U. Multiplying that indicator by χ_E moves the expansion to supersets of B, all in U. These two vectors therefore give eigenvalues −1 and +1 for the compression. Each list is independent by triangularity in containment order.

Thus twice |U∩D| is at most the sum of squared entries of the compression. This sum equals

    ∑_{A≠∅} ĥ(A)² · |{X∈D : X△A∈D}|.

For each A pair up X and X△A. One member of each pair contains i(A). The braces therefore count at most 2|D∩↑{i(A)}|. This proves the required bound.

## Applying the estimate

Put E={i : H({i})=∅}. The labels outside E always survive when selected. If E is empty, H is the identity and (2) uses P=∅. Otherwise restrict to inputs in E. Suppose the restriction loses at most two labels and we can choose winners from each nonempty-output pair so that **every empty pair has a common victim in E**, a label beaten by both members. This includes all maps losing at most one, since in that case there are no empty pairs.

The [upward selector](2026-12-14-omission-upward.md#an-upward-selector-in-the-second-case) on E is a packing by the [interval proof](2026-12-14-omission-tree.md#an-arbitrary-upward-family). It meets every complementary pair. For |E|=1 take just E. Equation (4) supplies a law on empty singletons. Use the same packing on each fixed outside selection. Distinct outside selections separate, and on E monotonicity can only shrink the intervals. Applying (4) to each slice of F proves (2). Thus this case even has a fixed packing.

In particular for a map losing at most one with E nonempty the estimate holds with every counted input required to meet E. On E the selector can be the nonempty good tournament inputs. If a pair has a common victim only outside E, the preceding loss-two hypothesis requires a separate check on E. A label surviving on its singleton cannot serve as an empty singleton in (2).

## A marked tournament estimate

Let each pair of a tournament have a winner, who beats the other label. Partition the labels into a nonempty marked set J and the remaining set O. Suppose **every member of O beats some member of J**. Call X good when each outsider beats a selected label. Let S comprise the good inputs meeting J. There are probability weights λ supported on J such that

    |S ∩ F| ≥ ∑_{i∈J} λ_i |↑{i} ∩ F|    for every upward F.           (5)

Thus we can restrict both the witnesses and the weights. For any rule retaining the selected winners this S is a packing. Indeed two good inputs with meeting intervals would have each member of either difference beat a member of the opposite difference but no member of its own difference. Both differences must then be singletons, requiring opposite wins on one pair.

Here is the proof. For each nonempty B⊆J write g_B(P) for the indicator that P∩B is good within B. It implies P meets B. In any nonempty tournament the good inputs form an upward family meeting every complementary pair, since two opposite failures would give a pair with neither vertex winning. Hence (4) supplies weights on B for g_B. They work on all of J by fixing the other coordinates.

For u∈O let B_u be the marked labels it beats and let α_u be 2^(−1−r_u), where r_u counts those it beats in O. We first need

    ∑_{u∈O} α_u ≤ 1−2^(−|O|).

For any tournament on l vertices, 2^(−1−r_u) is the probability that u is the sink of a fair subset, meaning selected and beaten by all other selected vertices. At most one such sink exists. This proves the inequality.

Fix P⊆J and choose Z⊆O by fair independent bits. We prove the pointwise comparison

    Pr(P∪Z∈S) ≥ (1−∑ α_u) g_J(P) + ∑ α_u g_{B_u}(P).                (6)

If P is good within J, failure requires some u∈O outside Z beating nobody in Z or P. Its probability cost is at most α_u and it requires g_{B_u}(P)=0. A union bound proves (6).

Otherwise put L={u∈O:g_{B_u}(P)=1}. For each u∈L impose the following three requirements on Z.

* Select u.
* Omit every member of L beaten by u.
* Select every member of O∖L beaten by u.

This event has probability α_u. These events are disjoint, since u has to be the sink of Z∩L. Each suffices for P∪Z∈S. Indeed P meets B_u, and each missing marked label beats u or lies in B_u, where goodness suffices. A missing member v of L beats someone in P because P meets B_v. A missing member of O∖L beats u by the third requirement. This proves (6).

On each fixed P, the events P∪Z∈S and P∪Z∈F are upward in Z, hence positively correlated. Multiply (6) by the probability of the second event and sum over P. For each fixed outside selection, apply (4) on J to the functions g_B, which use just B. This gives (5) with the indicated mixture of the weight laws.

### An application to empty pairs sharing one label

If all empty pairs of H share a label x, (2) holds. Indeed no empty triple is possible. Remove the labels surviving on their singleton as before, and work on E. Choose a winner on every nonempty-output pair. Use the previous application of (4) unless some empty pair {x,b} lacks a common victim.

Fix x present. On the remaining labels put K(Y)=H(Y+x)∖{x}. Every pair retains a member in K, since all pairs there did so before adjoining x. Mark the labels J paired with x by an empty pair. They have empty singleton in K. Discard for now all K-singleton survivors. Each remaining unmarked label u loses to x on their pair and must beat b on the pair {u,b}, since b does not beat it. Retain these tournament choices on the remaining labels. The marked estimate applies, since b∈J.

Restore K-singleton survivors by arbitrary selections, which separate by themselves. Lift every packing input by adjoining x. Now (5) on the slices requiring x gives (2), with the law on empty pairs {x,i} using i∈J.

More generally fix **any** empty C and form K(Y)=H(Y∪C)∖C on V∖C. Suppose K loses at most one label. Mark all labels i outside C for which C+i is empty, requiring at least one. After removing K-singleton survivors suppose there is a choice of K-pair winners meeting the marked hypothesis. The same lift by C proves (2) using empty sets C+i. In this application a member of C might survive when other labels are present. The disjointness proof needs only the coordinates outside C.

## Composition

Consider ordered disjoint blocks, with the output on each block depending only on that block and earlier inputs. For every prefix input with empty prefix output, fix that input and consider the induced map on the next block. If all these maps satisfy (2), so does the whole map. In particular the exponent uses the actual global loss.

Take the first block A and write B for the rest. The case of no blocks is immediate. Let S and P have the two laws for A. For each P in the support, induction supplies laws on a packing T_P and an empty Q for

    L_P(Y)=H(P ∪ Y) ∩ B,        Y⊆B.

Write ν_P for the latter law. The empty-set law on the whole problem selects P then Q and returns P∪Q. Indeed B cannot activate anything in A.

For Z⊆A occurring in S, whenever assigned some P⊆Z from the support, lift T_P by adjoining Z. The lifted intervals on B are contained in the corresponding intervals of L_P. Different Z separate on A. **The choice of P for Z needs to work for all F at once.** To do this, the inequality (2) on A gives a transport of masses as follows.

* Give each pair (P,X) with P⊆X mass Pr(P), and each Z capacity Pr(Z∈S).
* Send the masses to Z⊇X. For any family of pairs the neighbor capacity is the sum over its upward closure in the X coordinate. By (2) this covers all the indicated mass. The finite fractional Hall theorem gives a transport.

For completeness, maximize the total mass sent subject to the stated supplies and capacities. From an unsatisfied pair follow allowed edges forward and edges carrying positive flow backward. A reached Z with spare capacity allows an increase along a simple path. Otherwise all reached capacities are filled from reached pairs, contradicting the neighbor inequality. This proves existence also for real masses.

Conditionally on Z occurring, use the proportions of incoming mass to select the corresponding P. Use any one input in the B block on excess capacity. For received mass from (P,X), the expected number on F above Z is at least

    ∑_Q ν_P(Q) |{Y⊇Q : Z ∪ Y ∈ F}|.

By upwardness this only decreases on replacing Z by X. Summing over the transported masses gives exactly the lower bound for the law of P∪Q in (2).

As in the [ordered tree argument](2026-12-14-omission-order.md#ordered-blocks), one may choose a winner from the last represented block on each inclusion-minimal input with nonempty output, whenever possible. Replace H by the union of these winners on contained inputs. The map so obtained depends only on the required earlier blocks, has the same empty sets and gives larger intervals. It suffices to check the local condition for that map. Arbitrarily many earlier labels can participate in a trigger.

## Two further classes of blocks

**Directed cycles.** A label survives when it and its predecessor are selected, on a directed cycle of length n≥2. For even n use the cone above an alternating empty set. The other labels are visible throughout this cone. For odd n=2a+1 use the fixed packing of inputs whose missing labels form an independent set in the undirected cycle. If the intervals of two distinct such inputs met, each difference label would have a predecessor missing in its own input and present in the other, by independence of the missing labels there. Iteration would force alternation around the odd cycle.

Take P uniformly among the n rotations of an independent a-set. Its complement K has one adjacent pair e and e determines K. In missing coordinates let D be the downward family corresponding to F. For each Y∈D put mass Pr(Y⊆K) on Y. A nonindependent Y of positive mass contains a unique adjacent pair e, so its mass is 1/n. Split that mass equally between the two faces obtained by deleting an endpoint. Both are independent. A nonempty independent Z receives at most 2|Z| such half-shares, one per incident edge at a retained endpoint. By considering any of its vertices its initial mass was at most (a+1)/n. The new mass is at most (a+1+|Z|)/n≤1. The empty set receives nothing extra. This proves (2).

The same argument works for directed graphs in which every vertex has at most one incoming arc, returning each selected vertex with a selected predecessor. Order the strongly connected components from earlier to later. In a cycle, fixing an earlier input cannot introduce more incoming arcs. Single vertices are immediate. Even with extra incoming arcs from earlier components a cycle works, since any new unconditional survivor replaces the need for its internal predecessor. Delete incoming arcs to that vertex and split the resulting path into singletons. In this last case the component test applies to the map with the extra survival included, so its new empty sets are respected.

**Up to four labels.** Every increasing contraction on at most four labels satisfies (2). This is a finite result. In fact on four labels choose just one winner per minimal nonempty-output set, as in the reduction above. Among the resulting 1,551 tables all but 206 have an empty P with every outsider i surviving on P+i. Use the cone ↑P as the packing in that case. On the remaining tables it suffices up to relabeling to use thirteen certificates, each consisting of two equiprobable empty masks and either one packing or a fair mixture of two. The [control](../results/omission_rank_cones.py) verifies all 168 upward families for each certificate and checks coverage by enumerating the minimal supports, their winners and the permutations. To pass to smaller blocks add identity labels. No empty set contains those labels. Use only packing members containing all extra labels and project them away, applying the estimate with these labels required.

## Counts by output size and omissions

Suppose (2) holds. Take F to require |X|≥d+j. A cone above any empty P contains the cone above a d-set extending P. Its intersection with F thus has at least

    B(k,j) = ∑_{s≥j} binom(k,s)

members, counting only 0≤s≤k in the sum. Every corresponding interval contains only points of size at least j. Hence any point cover has weight at least B(k,j) on points of size at least j, for every j≥0. The same conclusion holds for the image under (1). Only large inputs |X|>d are used for j≥1, so adjoining ∅ suffices for j=0 even after resetting H on the other inputs.

There is an independent sufficient condition for these tails. **Every forced tree of depth k gives the same estimates.** Indeed there are binom(k,s) leaves with exactly s positive answers, and their intervals separate and require all those positive labels. In the subtree above a positive answer at the root i this gives at least B(k−1,j−1) points containing i with size at least j. This last assertion requires a positive rank. It works with the same reset since the input missing precisely the no labels has size greater than d on such a leaf.

Consequently for 0<z≤1 the [weighted question of A019](../research/approaches/A019.md#a-weighted-question-at-all-ranks) has an affirmative answer in all these cases, including **every loss-two map** by the [tree theorem](2026-12-14-omission-tree.md) and all maps meeting the [order condition](2026-12-14-omission-order.md). In complementary notation D=V∖Y with Y the row, we have

    ∑_D z^|D| ≥ z^d(1+z)^k,     ∑_{D omitting i} z^|D| ≥ z^d(1+z)^(k−1).

The first sum is over distinct values including V. It follows by summing the tails against successive nonnegative increments of z^(m−|Y|). The second uses a viable root i and the subtree tails. At loss two there are at least k such labels simultaneously when k>0. The second estimate uses the tree hypothesis. An unrestricted incidence result does not follow here from (1).

## A limitation of tree proofs

The probabilities in (2) cannot in general be placed on the packings from full depth-k forced trees, even at loss one. Use labels of bit masks 1,2,4,8 and choose winners 2,1,4,1,8,8 on the pairs with masks 3,5,6,9,10,12 respectively. Return all winners of contained pairs. Equation (2) holds by (4).

For any tree of depth three, enlarge each leaf input to omit precisely the negative answers N. Enlargement can only help in (2). There are exactly 1,3,3,1 such masks at sizes 0,1,2,3. The cone law in (2) must use only singleton bases by the total count. In missing coordinates its random cone consists of all subsets of a triple K, with the very same counts per layer. Therefore domination on all downward families of missing masks forces equality at every mask in expectation. Indeed test all smaller layers together with a single mask and sum the individual inequalities over that layer. In particular the triple N₀ on the all-negative path has the same law as K.

Set c(1)=5, c(3)=2, c(5)=c(9)=−3, c(12)=1 and zero elsewhere. The direct recursion in the control gives, on every one of the 32 feasible trees,

    ∑_{leaves} c(N) − ∑_{T⊆N₀} c(T) = −1.

The recursion keeps a node with yes labels A and no labels N exactly when A⊆H(V∖N). It tries each remaining label, then both subtrees independently. This enumerates all possibilities by monotonicity. The expectation would have to be zero, a contradiction. This example excludes one type of certificate for (2). It satisfies the sharp count and the omission target.

## Checks and scope

Run `python3 -B results/omission_rank_cones.py` with assertions enabled. [Code](../results/omission_rank_cones.py) · [Output](../results/omission_rank_cones.txt). All checks are integral. The code also checks the weight construction (4) directly by a Walsh sum on cubes through five labels, including 81 maximal intersecting families against 7,581 upward families at five. It tests the two tail bounds by counting actual rows on all 144,690 maps of loss at most two on one to four labels. The tests group identical loss and image pairs before counting tails. The comparison (6) is checked pointwise on every tournament with every admissible marked set through five labels. An earlier test against all upward restrictions on the marked labels was stopped in the six-label case with five marked labels. That partial search supplies no conclusion at six. The recurrence for the full trees uses neither the spectral calculation nor the thirteen packing certificates.

The model question still requires the [uniform image bound](../research/approaches/A040.md#model-scope). No necessity of (1) for that bound is claimed. The immediate question is whether (1) holds for all maps losing at most two, including when the empty pairs have no shared label and one of them lacks a common victim. The separate question of identifying all high labels at larger losses is also open.
