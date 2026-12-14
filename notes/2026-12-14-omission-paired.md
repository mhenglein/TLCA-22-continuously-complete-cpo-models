# Which pairs of winners must appear together?

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs and a finite pattern test

Write s=d+1, m=k+d and k≥2. Choose one winner w(T)∈T on each s-subset of m labels. Join two **different** labels in G if they win on two s-sets differing by one swap. Equivalently the two winners occur among the facets of an (s+1)-set X. For a contraction H losing at most d labels we may choose each winner in H(T), in which case every such pair is contained in H(X).

**Through d=4, some label has at least k−1 neighbors, for every k.** The same holds after restriction to any m′≥d+2 labels, with k replaced by m′−d. A route by forbidden matchings stops exactly one step earlier. At every s≥5 there is a rule avoiding all mates of a prescribed perfect matching on 2s labels. This includes s=5 where the degree conclusion still holds.

## Consequences for counts and forms

In the proved degree range, G has at least binom(k,2) edges. For vectors u_i in a k-space over any field with every k independent, their wedges u_i∧u_j on the edges span the second exterior power. Indeed delete a vertex of degree at least k−1 and use induction on the remaining ground, starting with k=1 where no edges are needed. The new edges are all old ones. For the span, any alternating bilinear form vanishing on the old pairs has u_i of the deleted vertex in its radical since the vertex and k−1 neighbors give a basis. The form descends modulo u_i, and the remaining vectors there still have every k−1 independent. Apply induction.

This counts pairs **inside** outputs. Several of these can come from the same output. The [layer count](2026-12-14-omission-layers.md) concerns distinct outputs and the [linear test](2026-12-14-omission-spectral.md) uses a single sum of wedges per output. Neither follows from this span argument.

## A combinatorial proof through loss four

In fact G meets every nonempty graph A in which all nonisolated vertices have degree at least s. Otherwise restrict to its nonisolated vertices, so δ(A)≥s and G avoids A. The degree conclusion follows by taking A to be the complement if G has maximum degree at most k−2.

First, every winner i=w(T) belongs to a triangle of G **inside T**. If this fails, choose such a T minimizing the number of neighbors of its winner in T. Take x outside T adjacent to i in A, possible by the degree condition. The winner j of T−i+x must be a neighbor of i in T since it cannot be x. Consider T−j+x. Its winner cannot be i since i would still belong to no triangle inside the new set and would have fewer neighbors there. It cannot be x either. It therefore gives a third vertex of the required triangle inside T, as all three labels win on facets of T+x.

For s≤4 take s consecutive vertices of a path in A, extending greedily by minimum degree. That set has no independent triple of A, contradicting the triangle assertion.

Take s=5. The graph A has no triangle, since a triangle and a disjoint edge, available by minimum degree, would again have no independent triple. A longest path now has at least ten vertices. All five or more neighbors of its first vertex lie on the path, and no two are consecutive.

Use eight consecutive path vertices numbered 1 through 8. Strings denote sets. The winner of 23456 must be 6. Indeed, the only independent triple possible in five consecutive vertices consists of the first, third and fifth. We exclude 2 and 4 using the rule that sets differing by one swap cannot have consecutive winners.

* If 23456 has winner 2 then 12345 has winner 5. Hence 12346 and 13456 have winners 2 and 5 respectively. On either of 13467 and 13468 every member of 1346 is now excluded. This forces consecutive winners 7 and 8.
* If 23456 has winner 4 then 34567 has winner 7. The two known winners force 34568 to have winner 4. This and the winner of 34567 force 35678 to have winner 7. Now 13568 and 23568 must have consecutive winners 1 and 2.

Thus 23456 has winner 6. Reversing the eight vertices forces 34567 to have winner 3. Applying the first assertion to vertices 2 through 9 forces that same set to have winner 7. This completes the proof.

## The matching argument and its exact limit

When m≥2s, the minimum-degree premise implies the existence of s disjoint edges. Otherwise take two vertices left uncovered by a maximum matching. They are nonadjacent. Each matched edge receives at most two incidences from these two vertices since three would permit an augmentation, contradicting the degree sum of at least 2s.

At s=1 no selector avoids the matched pair. For s=2,3,4 the [finite check](../results/omission_rank_paired.py) rules out avoiding mates on 2s labels. Renumber pairs and orient them so the winner of the even transversal is 0. On changing 0 to its mate the next winner can be assumed to be 2 by permuting the remaining pairs. Propagate the exclusion of each forced winner's mate on all adjacent sets. Reject empty domains and branch on all choices at a remaining nonsingleton domain. This computation concerns just the matching statement. The degree proof above is independent of it.

For **every s≥5**, take two copies P and Q of the residues modulo s and pair i with i′. On residues draw i→i+1 and i→i+2. These arrows never go both ways between two labels. For an s-set apply the following rule, using ordinary order on the representatives from 0 to s−1.

* With no P-label use 0′. With at least three P-labels use the least of them.
* With just i in P use the first available of (i+1)′,(i+2)′. At most one Q-label is absent.
* With i,j in P use a member with no arrow to it from the other, breaking ties by the smaller index.

Mixed winners on the facets of an (s+1)-set require exactly two P-labels i,j in that set. Every P-winner is the same choice among i,j. Neither i nor j has an arrow to that choice. Hence no Q-winner is its mate.

In this example 0′ still co-wins with every other Q-label, by considering Q+i. It co-wins with a P-label as well, by taking the P-labels s−1 and 1 and all of Q except 1′. Thus its degree is at least s=k−1.

### Back to an actual assignment

Let H return exactly the union of these winners on all s-subsets of the input, using the empty union if necessary. This is increasing and contained in its input. It loses at most d=s−1 labels since any s lost labels would supply a winner.

There are at least **2^s+s·2^(s−2)** distinct outputs and each Q-label belongs to at least **2^(s−1)+s·2^(s−3)** of them. In particular the total and the absolute one-label target both hold at k=s+1.

To see this, every prescribed Q-trace R occurs. For full R take the full input. Each i′ wins with a single P-label i−1 by choosing a suitable s−1 of the Q-labels. Otherwise fix a missing j′ and use Q−j′ together with the P-labels

    B_R = {i−1 : i′∈R}.

Then exactly R occurs on Q. Indeed any Q-winner here arises from one P-label and the whole selected Q part. No P-label outside B_R occurs in this output.

For **each** j with j′ absent from R and (j+1)′ present, take this same input with the additional P-label j−1. Its one-P-label choice adds only (j+1)′, already in R. But j∈B_R and the pair j−1,j selects j−1. There are enough Q-labels to use this pair. Thus the P-trace includes exactly one label outside B_R, distinguishing this extra output from the baseline and from every other extra output for R. There are s·2^(s−2) pairs (R,j). With a fixed Q-label required in R, one j is impossible, one leaves 2^(s−2) choices and the other s−2 leave 2^(s−3) choices each. This proves the estimates.

## What an avoidance example would require

Suppose A is bipartite on L,R with minimum degree s and the winning side depends only on the number of L-labels. There must be a switch from R at a L-labels to L at a+1. Put b=s−a. Neither a=0 nor a=s−1 works. For a=0, replace one label of an all-R input by an L-neighbor of its winner. This forces an adjacent pair of winners in A. Interchange sides for the other endpoint.

At 1≤a≤s−2 no a-set B in L can have b−1 common neighbors in R. Otherwise let Y be b−1 such neighbors. On B+x+Y for every x∈L−B the winner has to be x. Indeed any winner i∈B would be adjacent to every possible winner on B+Y+z for some extra neighbor z of i outside Y. But now on B+Y+z for any extra R-label z, its winner is adjacent to some x outside B by minimum degree, a contradiction. This excludes a=1, and a=s−2 by symmetry. In particular the one-to-two switch in the matching construction cannot work here.

**Follow-up.** The [sparse forbidden graph](2026-12-14-omission-avoid.md) refutes the arbitrary-loss assertion that every selector has a vertex of degree at least k−1. The question was whether this degree bound always holds. Equivalently must its co-winner graph meet every nonempty A with all nonisolated degrees at least s? One can restrict to the nonisolated vertices, then apply the degree statement there. The counterexample leaves the [model conjecture](../research/approaches/A040.md#model-scope) open without a separate count failure.

[Checker](../results/omission_rank_paired.py) · [Transcript](../results/omission_rank_paired.txt). The examples are checked on the defining layers through s=9. Smaller instances also check the full images and the trace witnesses directly.
