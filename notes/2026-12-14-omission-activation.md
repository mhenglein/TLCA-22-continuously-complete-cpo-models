# When a selected predecessor forces survival

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · [Lean](../standalone/OmissionGraph.lean)

## A sharp count and one label at every rank

Let G be a directed graph on m labels. Loops and opposite arcs are allowed. Call a set independent if it contains no arc, including no loop. Assume that independent sets have size at most d. Put k=m−d ≥ 0. Let

    L(X) = {i ∈ X | some j ∈ X has an arc to i}.

For every input X of size **greater** than d require a row Y with L(X) ⊆ Y ⊆ X. Also require the empty row. The choice of row can vary with X and need not preserve inclusion. Then the row family has at least 2^k distinct members. For k positive some label is present in at least 2^(k−1) members and absent in at least 2^(k−1).

For an extensive assignment count omissions by taking Y to be the complement of an assignment value. The empty row comes from the added full value. A positive bit therefore counts a proper value omitting its label. The lower bound on proper values containing that label is 2^(k−1)−1. One sufficient test is that the contraction H contains L on inputs larger than d. It suffices to test the (d+1)-sets for increasing H. To force i on X, keep i, a selected predecessor and enough other labels of X to reach size d+1. If d=0 every vertex has a loop, and singletons suffice. Neither the test nor the theorem requires H to keep anything on the small inputs. This matters for [A038](../research/approaches/A038.md), which resets all of them to empty.

The bound is sharp. Give each of k labels a loop and leave the other d labels isolated. The row family can consist of all subsets of the loop labels. If d is exactly the maximum size of an independent set, L itself has maximum loss d. The missing labels X ∖ L(X) form an independent set, and any independent set gives the empty output.

## Proof with forced answers

A full binary tree of depth k asks about a label at each internal node. Require a witness X at each leaf with every yes label in L(X) and every no label outside X. Prove the stronger version in which all witnesses must meet a given set B whenever this requirement is imposed. In that case B is nonempty and meets every independent set of size d. Allow d to be only an upper bound, so the latter condition can be vacuous.

At k=0 take the whole vertex set as the sole witness. Otherwise pick x in B when required, and any vertex when unrestricted. On the remaining graph add loops at every successor of x still present, forming G′. Fixing x present will enforce each such loop. In particular a witness in the new graph can be enlarged by x, preserving all its forced answers.

If G′ has no independent d-set then d>0. Use unrestricted induction on G′ with bound d−1 and depth k, adjoining x to every witness. This meets the original requirement.

Otherwise G′ has an independent d-set. In the graph with x simply deleted the bound d holds, and the requirement to meet B passes to B ∖ {x} when imposed. This set is nonempty because it meets the independent d-set just found. Use this induction of depth k−1 on the no branch at x.

For the yes branch use G′ with bound d. If x has a loop, use unrestricted induction. Otherwise require all witnesses to meet the set of predecessors of x. Every independent d-set of G′ avoids all successors of x by the added loops. If it avoided the predecessors as well, adjoining x would give an independent (d+1)-set in G. Thus the new requirement is legitimate. Adjoining x to the resulting witnesses forces its survival and meets the original requirement. This completes the induction.

To read the tree using only the rows of the theorem, let N be the set of no labels on a path. If any yes answer occurs then |N|<k. The input V ∖ N contains the witness X, hence L(V ∖ N) contains all yes labels. Its chosen row realizes the answers. For an all-no path use the empty row. Two paths separate at their first differing answer, and the two subtrees at the root each have 2^(k−1) leaves when k>0. This proves both conclusions.

Equivalently the intervals [L(X),X] for these enlarged witnesses, with the empty input for the all-no path, are pairwise disjoint. The proof can be applied to any projection onto a subset of labels if the projected row family satisfies the same test there.

## Verification and a limitation of the induction

In [OmissionGraph.lean](../standalone/OmissionGraph.lean) the predicate `ArcFree` forbids every directed edge within a list of labels. This is independence in G. It is different from freeness for a general assignment. The theorem `guarded` proves the forced tree, allowing the empty requirement through an explicit flag. The hypothesis `ready` accounts for unattained bounds. Theorems `bound` and `oneLabel` use `Rows`, phrased in terms of lists N of fewer than k negative labels. Repeated labels cause no difficulty since at most the list length is missing. The ground list has distinct labels. An output cover may include extras or repetitions. Take a duplicate-free list of the actual outputs for the cardinality statements. The Lean results apply to any k+d ≤ m, with k+1 used for the positive rank of `oneLabel`. The translation to an assignment is an ordinary argument.

One might try allowing a requirement to contain a specified pair, still met by every maximum independent set. Even the resulting image bound is false. Take four labels a,b,c,d with arcs from c and d to both a and b, and d→c. The unique independent pair is {a,b}. Among inputs containing it there are just three outputs of L, namely ∅, {a,b} and {a,b,c}. The target is four. An activation needing two other labels can impose just this requirement on the positive branch.

## Does some projection always admit a graph?

For a family F of subsets containing ∅, let γ(F) be the largest rank s certified by the row theorem on **any** projection U. This means a graph on U of independence number at most |U|−s such that for every N ⊆ U of size less than s there is a projected row between L(U ∖ N) and U ∖ N. A shattered s-set gives such a graph using loops. A certificate at rank s also works at all smaller ranks on the same projection.

**A rank-five example has γ=4.** Use seven labels, identified with bits 1,2,4,8,16,32,64, with cyclic rotation multiplying a bit by two and wrapping 64 to 1. Choose one winner on each triple by rotating the five rules

    triple     7   11   13   19   21
    winner     2    1    8    1   16.

Return the union of the chosen winners within an input, or ∅ if none. This increases, has loss two and resets all inputs of size at most two. The [exact check](../results/omission_rank_graph.py) gives 65 outputs F. Each label occurs 35 times. The projection on mask 120 is the entire four-cube, yet no projection on five or more labels admits the graph at rank five.

Here is the coverage argument for the check. On five labels independence zero requires every loop, hence all 32 traces. On six and seven labels put d′=|U|−5≥1. We may replace a loop at v by all arcs from other vertices to v. Every set of size d′+1 containing v still contains an arc, and no new survival demand is introduced on test inputs. Thus loopless graphs suffice. At a partial graph test every X ⊆ U of size greater than d′. If no projected row within X contains the current L(X), adding arcs cannot help. Otherwise choose any independent (d′+1)-set. Every successful extension adds at least one arc within it. Branch over every ordered pair of distinct elements there. Each step adds an arc and there are finitely many. If there is no such set the graph meets all requirements. [Counts](../results/omission_rank_graph.txt) cover all projections with no node or time limit.

## Products and exceptional rows

Partition the labels into blocks of size at most h. Let each block have an allowed family F_i containing ∅. Besides rows whose block projections all belong to these families, allow E exceptional rows, where E denotes their number. Suppose the total family contains ∅ and has a graph certificate of rank R on a projection U. Then

    R > ∑_i γ(F_i)    implies    E ≥ 1 and E+1 ≥ 2^(R−2h).

In particular γ is subadditive on products. The exception estimate matters for assignments with prescribed boundary layers.

**Proof.** Write U_i for the projection labels of block i. On U_i use the induced graph plus a loop on each vertex receiving an arc from U outside U_i. Let α_i be its independence number. A union of independent sets in these graphs is independent in G since a target chosen in one block has no incoming arc from any other. Thus

    ∑_i (|U_i|−α_i) ≥ R.

Under the displayed premise some block i has |U_i|−α_i ≥ γ(F_i)+1. Its graph meets the required independence bound at rank γ(F_i)+1. There must be a failing test there, since otherwise it certifies that rank for F_i. That is, some N_i ⊆ U_i of size at most γ(F_i) leaves no row of F_i projected to U_i between the demanded set and U_i ∖ N_i.

For each loop added in this block keep one witnessing external predecessor present. Set aside these labels and the whole of U_i, say c≤2h labels altogether. Take N_i as the only negatives there. Whatever happens on the remaining set W of |U|−c labels, the demands in U_i include the failed local demands. Taking no other negatives already forces an exceptional row since |N_i|<R. This proves E≥1.

If R>c, allow any further set of fewer than R−c negatives in W. The total number of negatives is still below R. Only exceptional rows can answer. The graph induced on W has independence number at most |U|−R=|W|−(R−c). Thus the E exceptional rows projected to W, with ∅ added, pass the row theorem at rank R−c. This gives E+1≥2^(R−c), which is automatic if R≤c. The claimed estimate follows.

## A linear deficit under all three conditions of C030

Fix d=d(k) tending to infinity with d=o(k), and take large k. Put b=⌊d/130560⌋, r=512b, g=⌊√d⌋, n=⌊r/5⌋. In the 2r labels K of [C030, Lemma 2.1](../research/claims/C030.tex) use n disjoint copies of the seven-label example, r−5n identity labels and r−2n unused labels. On the contraction side start with the product returning nothing on unused labels. Its maximum loss is r. Complement on the short inputs to get the rank-r assignment, then add the top on the other inputs. Its complementary row family is exactly the product. The reset may remove some witnesses. For a nonempty local row take an input of size at least three giving it, and for an empty local row take two labels. Include all unused labels. Each nonempty product output then has a witness of size greater than r. The empty value is present as well.

A free set for the extensive assignment is shattered by its values. Indeed a missing member stays absent on each subset not containing it, by monotonicity, and present members stay by extensivity. Complementation preserves shattering. A shattered set projects to shattered sets in all blocks. Thus its size is at most 4n+r−5n=r−n, which is less than r−g eventually.

Use C030, Lemma 2.1 with ℓ=1, b in place of its t, and r+d old labels. This meets its size requirements as 255r ≤ d < 255r+130560. Free-set transfer applies at r−g>34b+2. Add k−r new identity labels and make the final reset, just as in the [stationary construction](2026-12-14-omission-interior.md#building-the-assignment). The small inputs are fixed. Use the old witness for a nonempty old part of a prescribed omission and any r old labels for an empty old part, then add all new labels outside the omission. Deleting two present new labels separately forces the desired union. A free (k−g)-set would contain r−g old labels. This verifies all three restrictions.

For the ordinary complementary rows the extra old labels, like the unused ones, have the one-bit family {∅} of γ=0. Each identity has γ=1. Lemma 2.1 allows at most 2^(480b) extra old values. The full old value restored for products contributes empty old bits, already allowed. Thus

    ∑ γ(F_i) ≤ k−n,      E ≤ 2^(k−32b),      h=7.

If the graph rank R exceeds k−n, the exception estimate yields 2^(R−14) ≤ 2^(k−32b)+1, whence R≤k−32b+14 for large k. The same bound follows directly when R≤k−n. Thus even optimizing the graph and projection can lose Ω(d) in the exponent on the restricted assignments.

This is a limitation of the certificate. The ordinary rows survive the change by Lemma 2.1. Their products with the new labels already give 35·65^(n−1)·2^(k−5n) outputs containing a chosen bit of the first block. Removing the two C030 boundary tails costs only 2^o(k), leaving more than 2^(k−1) interior omissions for the corresponding label. The spectrum and the unrestricted omission bound are open.
