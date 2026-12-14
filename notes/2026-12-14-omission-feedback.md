# How many positions must be fixed before the other choices are determined?

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs with an exact finite step

Let h be antitone with ∅≠h(S)⊆V−S for |S|<k, k≥1. The increasing assignment C has C(S)=V−h(S) on those sets and C(S)=V thereafter. A label in h(S) is omitted by that proper value. We count distinct C-values including V. Thus the target is 2^k. A [sufficient test](../research/approaches/A040.md#target-and-route) at the least failing rank is one label omitted by 2^(k−1) different proper values.

**Result.** Give each of k positions a nonempty set of labels. On choosing one label per position, each position must be able to supply a label of its own that the other k−1 choices together still omit. The label supplied depends only on those other choices. We prove the full count at arbitrary k if the positions can be evaluated in order after fixing

* one position with any number of choices,
* two positions with one having at most two choices, or
* three positions with two choices each.

The first two cases also give the one-label bound. The third does as well except for one type of reduced function up to relabeling, where we prove the count by using monotonicity. The tests combine in successive blocks as detailed below. None requires that C itself be given by local rules.

There are two distinct obstructions to extending the proof. Even two positions with three choices each can defeat a count using only the reduced function. On **three binary positions**, ignoring monotonicity can lower the answer to seven. We give actual assignments producing both obstructions. In both the original count holds. The [spectrum question](../research/approaches/A040.md#model-scope) remains open.

## Setting up the choices

Take nonempty X_i⊆V for i=1,…,k. They may overlap. On full tuples x choose functions f_i with

    f_i(x) ∈ X_i ∩ h({x_j : j≠i}),     f_i independent of x_i.             (1)

Without restrictions this is always possible by using V in every position. Draw an arrow j→i when changing x_j alone can change f_i. Fixing the coordinates of a set P allows evaluation of all other positions R in order if the graph on R has no directed cycle. For each tuple u on P set x_P=u, then set x_i=f_i(x) on R in that order. Write x=x(u), and let g(u)=(f_i(x(u))) on P. The evaluation is unambiguous. The new g_i may depend on u_i.

For every subset S of the positions define the answer

    A_x(S)=C({x_i : i∈S}).

These answers increase with S. In position i they contain x_i if i∈S, and omit f_i(x) otherwise by (1). In particular A_x(S) identifies S∩R for fixed u, since for i∈R these two tested labels agree. On P it has to pass the following requirements at J=S∩P.

    i∈J     ⇒     u_i is present,
    i∉J     ⇒     g_i(u) is absent.                                      (2)

One can view a value A as a tuple of subsets of the X_i by taking intersections. In this description the positions are kept distinct even if the physical labels overlap. Repeated coordinates might constrain the tuple further. The proof only uses the displayed requirements and, in the exceptional case, monotonicity.

## A binary question at each position

Use a binary tree asking in any order about the positions in P, each exactly once per path. At i ask about one fixed label a∈X_i at that node. For the present branch restrict the available inputs u to those with u_i=a. For the absent branch use those with g_i(u)=a. Require a nonempty pool at each leaf. Take any remaining u, mark the positions of the present answers as J and vary S∩R arbitrarily. By (2) a first difference in the tree separates the answers. Within a leaf, all the R bits are visible. This proves the count and the omission assertion at the first label. If P is empty the fixed x already realizes every pattern on the R positions.

For one position choose any u and ask about g(u). For two, write coordinates as a,b. Suppose some (a,b) in the image has g₁(t,b)=a for some t. Ask about a first. With presence fixed, pick the second question by the one-position argument on u₁=a. In the absence branch ask about b. For presence there use (t,b), and for absence use any preimage of (a,b). The same works on interchanging positions.

This condition or its interchange is also necessary for such a tree, by reading its two absent-branch leaves. It always holds if |X₁|≤2. Indeed if both tests fail, choose an image (a,b). Then g₁(t,b) must differ from a for all t. Thus there is a second letter c, and g₁(c,b)=c. For (c,e)=g(c,b) the interchanged test succeeds since g₂(c,b)=e, a contradiction.

For any p=|P| we have the following weaker bound without a tree.

    number of answers ≥ (p+1) 2^|R|.

Start from any u and empty J. In a fixed order of P, add i to J and change u_i to the preceding g_i(u), leaving the other coordinates alone. Each step distinguishes its preceding test from all later tests by the changed coordinate. Each of the p+1 tests gives all the R patterns. The first change also distinguishes at least 2^|R| answers omitting one label.

## Three binary positions

Identify the choices in each with 0 and 1. For an arbitrary g on the eight strings the tree always works except for four functions, all obtained by complementing chosen coordinates simultaneously in the input and output of

    g(u)=111 if u has at most one 1, and 000 otherwise.                      (3)

Here are the two reductions for the [exact check](../results/omission_rank_feedback.py).

* If g(u) differs from u in at most one coordinate i, ask about g_i(u) first, using any i at equality. In the absent branch the other two questions use this same u throughout. The present branch uses the two-position result, fixing the input at i.
* If there is an i and bit b such that for every setting of the other two bits one can set u_i to make g_i(u)=b, ask about b. In the absent branch choose this extension for each setting, leaving an arbitrary function on two bits. In the present branch fix u_i=b. Both work. Failure of this test means both constant lines occur in each direction for its own output bit.

The first test leaves 4^8 tables and the second leaves 1,044. Direct recursion on the available input pool succeeds for all but the four tables above. The control checks its positive leaves again for pairwise separation without using the tree recursion. Nonexistence in the four exceptions follows also from the seven rows below. Preliminary sampling had missed these functions. A five-bit exploration stopped before completion and supplies no conclusion.

### What the relaxation loses

In (3) take seven rows on the six named labels. Use ∅, and for each position i and bit b use the row of all three b labels together with both labels at i. These meet every demand (2). For J empty use ∅. Otherwise use the majority bit for b, making i the minority position if that position is in J and choosing any i∈J otherwise. The direct check includes seven pairwise incompatible demands, so the relaxed optimum is exactly seven. This also excludes a binary tree for (3). The seven rows need not increase with J.

### Charging actual answers

Use the six inputs u with one minority bit. At each such u and each fixed choice of S∩R, the traces on the six labels are increasing with J and satisfy (2). Write each trace in the orientation in which the minority is a 1 at position zero, so u has integer mask 1 and g(u) mask 7. Number the other two positions 1,2. Encode a trace by its six-bit mask, using bits 0,1,2 for labels of value one and 3,4,5 for labels of value zero. Replace the mask by the smaller of it and the mask interchanging positions 1 and 2. Use the following payments in tenths, with unlisted entries zero.

    mask      0  1  9 16 17 18 19 24 25 26 27 48 49 51 56 57 59 63
    payment  10 20 12 20 30  9 16 20 30 14 15 20 60 30 20 60 30 10

Two small finite inequalities finish the proof.

1. Summed over the six orientations the payment on any given trace is 60. The check takes all twelve permutations and global bit choices, counting each orientation twice.
2. At fixed orientation the payments on the **distinct traces** of any increasing choice satisfying (2) sum to at least 80. The check builds the eight rows in increasing J-mask order. At each step try all 64 masks allowed by (2) that contain the already chosen immediate predecessors. This enumerates all 25,920 choices. Exactly 34 attain 80.

The numbers were found by optimizing over a list obtained from monotone bit functions. The check above uses only integers and generates the admissible tables row by row, with no optimization or claim about its precision.

Pay once per distinct trace in each such table, using any actual answer of that trace. At a fixed u the same actual answer cannot be charged by two different choices on R, by visibility there. Across u it can receive at most 60 by the first inequality. The count is therefore at least

    6 · 80 · 2^|R| / 60 = 2^k.

We have no general one-label conclusion from these payments alone.

## Combining blocks

Take an ordered partition of the positions. Require that the functions in each block depend only on inputs in that and earlier blocks. One can for instance order the strongly connected components this way. After specifying the earlier inputs, choose a set P in the block and use the preceding tests there. The set P and the tree may depend on those earlier inputs.

When every block admits the tree, compose them by fixing the full tuple of that block at each leaf, including the positions R. All of its tested bits stay visible independently of future choices. This gives the full count and one high label, even with many cyclic blocks. It includes the case where each individual function depends on at most one other input, since each cyclic component is a directed cycle. The result allows arbitrarily many dependencies that stay acyclic after the indicated positions are fixed.

One block may instead require the payment proof. For each fixed earlier path and each of the six u, all labels of that block are set before its active subset is chosen. The later blocks thus supply a fixed collection of tests, independent of J and the active subset of R. Different later paths with this u force disjoint answers. Apply the payment proof with the later path also held fixed. Its multiplicity bound is unchanged for this u. Different earlier paths are already disjoint. This proves the full count. It also gives the one-label bound when there is an earlier nonempty block using a tree. This argument allows **one** exceptional block on a path. It does not multiply arbitrary payments across several such blocks, where the answers charged in one block can depend on the choice of active positions in another.

## Why arbitrary reduced functions do not suffice

Let p≥2, and give each of p positions the same p+1 symbols with separate labels at different positions. Let z(u) be the least symbol missing from u. Set g_i(u)=z(u) for all i. For all J simultaneously use the one row omitting just the labels of z(u) in each position. This is increasing in J and satisfies (2). Only p+1 rows suffice. The earlier sequence of p+1 tests proves sharpness. Even the largest omission count for a physical label in this reduced list is just one. Products of this relaxed system have exponentially less than the target. This example has self-dependence in g. It gives no such rule for the entire original assignment.

Both this example and (3) do arise **after** the elimination of other positions in genuine assignments. Use disjoint copies of the symbol set at each position. Add one last position with the same symbols, whose response is z(u), using the opposite of the majority for (3). The first p responses each copy the symbol at this last position. For h on an input of p labels in different positions, return the singleton specified by the response of the unhit position. Elsewhere below rank p+1 return all unhit labels V−S. The answers are antitone, nonempty and avoid S. This gives (1), and taking the first p positions as P gives the stated g. Taking **only the last position** as P proves the full count and the omission bound by the one-position test. Thus the loss of information at the specified cut is real even though the rank conjecture holds in these examples.

## Evidence and question

[Program](../results/omission_rank_feedback.py) · [Transcript](../results/omission_rank_feedback.txt). Run `python3 -B results/omission_rank_feedback.py` with Python 3.11 or later and assertions enabled. The program checks the finite binary classification, seven-row witnesses, payments and actual assignments, including every inclusion step for the two small realizations. They have 69 and 28 proper values at ranks four and three respectively. The general implications above are ordinary arguments.

**Open.** Can one count jointly over different settings of the eliminated positions, so that the missing-symbol collapse cannot be used at every setting? The relaxation above keeps monotonicity within each fixed u but discards agreement at inputs shared between different u.
