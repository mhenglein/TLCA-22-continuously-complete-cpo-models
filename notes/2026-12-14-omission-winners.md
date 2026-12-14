# One winner per set suffices for the all-rank question

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof

## Result

Let P be the [uniform image conjecture](../research/claims/C030.md). An increasing map H on all subsets of m labels satisfying H(X) ⊆ X and |X ∖ H(X)| ≤ d must take at least 2^k values, where k=m−d≥1. The extensive assignment on inputs |S|<k is C(S)=V ∖ H(V ∖ S). Resetting H to empty through size d does not increase its image. Conversely, after extending C by V, its complementary contraction has the required loss bound since the discarded part of an input has empty image. The two counts differ by one after the reset.

Choose exactly one member w(E) of each (d+1)-set E. Define

    H(X) = {w(E) | E ⊆ X, |E|=d+1}.

This is an increasing contraction of loss d. Any d+1 lost labels would include a winner. For each i let ν_i be the maximum number of **pairwise disjoint** d-sets R avoiding i with w(R+i)=i. Disjointness is required within the witnesses of one label. For d≥1 the maximum possible number is ⌊(m−1)/d⌋.

**Theorem.** Prescribe any positive integer sequence d=d(k) tending to infinity with d=o(k). Put m=k+d, t=⌊d/130560⌋, g=⌊√d⌋. Prescribe any integers

    1 ≤ q=q(k) ≤ ⌊(m−1)/d⌋,      q=o(2^d).

Then P is equivalent to the following statement for arbitrarily large k.

> For **every** choice of winners with ν_i ≥ q for every i, satisfying the three conditions below, some i occurs in at least 2^(k−√d) distinct outputs of sizes strictly between t+1 and m−34t.

The conditions are precisely [C030, Definition 1.1](../research/claims/C030.pdf#page=2) in complementary notation.

1. H(X)=X if |X| ≥ m−34t.
2. For 1 ≤ |T| ≤ t there exists X of size d+|T| with H(X)=T and the intersection of all H(X+j), j outside X, equal to T.
3. No set G of size d+g is good. Here good means i ∈ H(G+i) for every outside i.

The counted occurrences are interior omissions of i in C. If P holds then nearly k labels reach (1/2−o(1))2^k by the forward proof of C030, Theorem 1.2. If P fails we will construct qualifying choices at **all sufficiently large k** with fewer than 2^(k−cd) total outputs for some constant c>0. These alternatives also prove equivalence after dropping any of the three conditions, the restriction to interior values or the requirement on ν_i. In particular P is equivalent to the total count |im H| ≥ 2^k at all ranks for unions of single winners, with no other constraints. A pointwise reduction on the original ground set would not follow. Shrinking the outputs of a single map can increase the count, as in [A032](../research/approaches/A032.md#valid-reductions-and-failed-shortcuts).

Two choices of parameters give different tests. With d=⌈log₂ k⌉ one may require the **maximum possible** ν_i for every i. With d=⌈log₂ log₂ k⌉ one may require ⌊2^d / f(d)⌋ for any f(d) tending to infinity sufficiently slowly. Only sufficiently large k matter. Below we also give a direct sufficient estimate at a constant times 2^d.

## Outline of the construction

Start with an old map on very few labels, adding labels which it never returns. The remaining labels will usually be returned whenever selected. Use three disjoint groups of these new labels.

- In B, many completions of an old input let us express *all* its survivors by individual winners. On inputs containing enough of B we can read the entire new input off the output.
- In A, separated d-sets force the two boundary conditions. Their effects on the old outputs have exponentially small total cost.
- Most labels belong to F. Random disjoint d-sets for each i force the required wins. Each of these sets lies mostly in F. On average they multiply the number of possible old outputs at a given new input by at most 2^o(d). We allow the sets to use some labels outside F. This is needed to reach the maximum possible matching size.

All logarithms for counts have base two. Write X+i for X ∪ {i}. Each application of a probability argument below is on a finite set.

## Old labels

Put r=512t, so r/d → 1/255 and r≤d/255. Take K of size 2r and a disjoint set D of size d−r. Write O=K ∪ D. Assume an increasing contraction H₀ on K with loss at most r, with N₀ outputs, and no good set of size r+g. Goodness passes to supersets, so no smaller set is good either.

If P is false, take a fixed failure of rank a and loss at most b on a+b labels with N<2^a outputs. Here a,b≥1. For h=⌊r/max(a,b)⌋ use h disjoint copies, r−ha identity bits and r−hb unused bits. This gives

    N₀ = 2^r (N/2^a)^h ≤ 2^(r−c₀d)

for some constant c₀>0 and large d. A good set of size r+g would force at least 2^(r−g) outputs by varying its complement, impossible. Thus H₀ meets the premises. We use no first-failure hypothesis in this step.

Let J be the k−r new labels. Partition J into B of size 32d, A of size 256d and the rest F. This is possible since d=o(k). In particular |F|/m → 1.

## Encoding in B

For each nonempty U ⊆ K with H₀(U) nonempty colour the (d+1−|U|)-subsets of B by members of H₀(U) so that every 4d-subset of B contains a set of every colour. To see existence choose colours independently and uniformly. The subset size s lies between d/2 and d. There are at least 2^s choices inside any 4d-set, by taking a member from each of s disjoint pairs. The probability of missing a specified colour is at most exp(−2^(d/2)/(2r)). This tends to zero even multiplied by 2^(2r+32d)·2r, which bounds the number of tests.

Also choose a winner on each (d+1)-subset of B so that on every 4d-subset each member wins somewhere. For a specified member of a specified 4d-set there are at least 2^d choices for the d other labels. Independent uniform winners fail the requirement with probability at most exp(−2^d/(d+1)) for that test. There are at most 2^(32d)·4d tests. These rules use only B and K.

## Boundary witnesses in A

For every T₀ ⊆ O of size at most t, including ∅, and each R ⊆ A of size at most 34t choose a d-set U in A avoiding R. Assign T₀ to this U. Require any two different choices to intersect in fewer than d/8 elements. There are at most

    M = 2^(20t+22·34t) ≤ 2^(d/128)

choices to make for large d. Indeed ∑_{j≤s} binom(n,j) ≤ (3n/s)^s by expanding (1+s/n)^n. Use |O|≤2d and d/t → 130560. To choose the next U uniformly among the d-sets of A ∖ R, let l=⌈d/8⌉. The chance of meeting one earlier choice in l or more elements is at most

    binom(d,l) (d/(256d−34t))^l ≤ (24/255)^l.

Even multiplying by M gives less than one. This proves existence by successive choices.

## Disjoint wins for every label

Independently for each i in V take a uniform random ordering of V−i. Use its first q disjoint blocks of size d as sets P_{i,1},…,P_{i,q}. For a subset Z of F let I(Z) be the old labels i with some P_{i,j} ∩ F contained in Z. We can choose blocks satisfying all of

1. Each block has at least 3d/4 labels in F.
2. Two different blocks, including ones for different labels, intersect in fewer than d/8 elements.
3. For uniform Z ⊆ F, the average of 2^|I(Z)| is at most 2^o(d).

For the first property note that |V ∖ F|≤290d. For the second, blocks from different orderings are independent. With l=⌈d/8⌉, failure of either property is bounded above in probability by

    (mq+(mq)^2) binom(d,l) (290d/(m−1))^l = o(1).

Indeed q≤m, m/d → ∞ and d log(m/d) dominates log m. In the first test use any l specified *positions* of a block, and in the second condition on one block and count positions in the other. No independence between blocks for the same i is needed.

For the third property let f=|F| and δ=(d/m)^(1/4). The fraction of Z with |Z|>f(1/2+δ) is at most exp(−2δ²f)=2^(−ω(d)). For completeness, for each fair bit centered at its mean the exponential moment at λ≥0 is cosh(λ/2)≤exp(λ²/8) by the series. Multiply f such estimates and apply Markov's inequality at λ=4δ.

For every other fixed Z the probability of i ∈ I(Z), over the random ordering for old i, is at most

    ρ = q ((f(1/2+δ)+290d)/(m−1))^d = o(1).

This uses sampling without replacement on one block and the union bound. To check the limit, if m<d^6 then q≤d^6 and the base tends to 1/2. If m≥d^6 the base is 1/2+o(1/d), and q=o(2^d). The events for distinct old labels are independent at fixed Z. Thus the expectation over the orders of the third average is at most

    (1+ρ)^(d+r) + 2^(d+r) exp(−2δ²f) ≤ 2^o(d).

By Markov we can keep within twice this bound while satisfying the first two properties. This proves simultaneous existence. In this argument ω(d) in an exponent denotes a quantity whose ratio to d tends to infinity. All estimates are uniform in the chosen old map.

## One winner on every (d+1)-set

Use the following rules on E, in order. Unspecified choices inside nonempty sets can use any fixed ordering.

1. For E=P_{i,j}+i choose i.
2. If E contains at least d−t members of a boundary witness U in A, and its old part is contained in the T₀ assigned to U, choose any element of E ∖ U.
3. If E lies in B use its chosen winner. If E has d elements in B and its other label is in J ∖ B choose that label.
4. If E=U′ ∪ S for a nonempty U′ ⊆ K with H₀(U′) nonempty and S ⊆ B, use the colour of S for U′.
5. If E contains a new label choose a new label. Otherwise choose a member of H₀(E ∩ K).

No two prescriptions in rule 1 apply, by the intersection bound. Rule 2 involves at most one witness since 2(d−t)−d/8>d+1. It has a label available outside U since |U|=d. Neither of the first two rules interferes with the other or with encoding in B. Rule 1 requires at least 3d/4 members of F. Rule 2 requires at least d−t members of A. Rule 3 uses at most one element outside B, and rule 4 uses only K and B. In the last case of rule 5 the input contains at least r+1 members of K since |D|=d−r. This makes the choice possible.

## Checking the three conditions

Rule 1 gives ν_i ≥ q. Whenever |X ∩ B| ≥ 4d the output on J is exactly X ∩ J by rule 3. The old output then includes H₀(X ∩ K), by rule 4 applied to U′=X ∩ K if that value is nonempty.

If X misses at most 34t labels, this accounts for all of its new labels. For any old i ∈ X use the witness U for T₀={i}, R=A ∖ X. Then U+i is present and chooses i by rule 2. This proves the first condition.

Given T with 1≤|T|≤t use T₀=T ∩ O and R=T ∩ A. Take X=U ∪ T, a disjoint union. Every (d+1)-set inside X uses rule 2, hence chooses in T. Every member i of T wins on U+i. For either of two distinct new labels y outside X, every (d+1)-set inside X+y still uses rule 2 since at most t+1 positions lie outside U. Thus H(X+y) ⊆ T+y. Monotonicity gives the opposite inclusion of T in every extension's output. Intersecting proves the second condition.

Suppose G were good of size d+g. Consider any old i outside G. For it to win by rule 1 requires some P_{i,j} ⊆ G. For it to win by rule 2 requires at least d−t members of a boundary witness U in G. These possibilities, across **all** such i, involve at most one block or witness since pairwise intersections are at most d/4, and 2(d−t)−d/4>d+g. If either possibility occurs, G contains at most d/4+g+t old labels. At most t old labels outside G can be supplied by the one exceptional rule, since it serves just one i or only members of T₀. As |D|=d−r, this leaves some outside dummy label unable to win. The other rules return no label of D.

If neither occurs then all of D must already be in G. Every i ∈ K ∖ G must win via rule 4 or the last case of rule 5. Both require i ∈ H₀((G ∩ K)+i) by monotonicity. Thus G ∩ K is good for H₀ and has size at most r+g. This contradicts the premise on H₀. The third condition follows.

## Counting, including the exceptional inputs

For a new input Y ⊆ J with |Y ∩ B|≥4d the new output is Y itself. The old output is H₀(X ∩ K) enlarged by labels from I(Y ∩ F) and from

    L(Y ∩ A) = ⋃ { T₀ assigned to U | |Y ∩ U| ≥ d−t }.

Indeed apart from rules 1 and 2 all old winners belong to H₀(X ∩ K). Thus at this Y there are at most N₀·2^|I(Y ∩ F)|·2^|L(Y ∩ A)| old outputs.

For uniform Y say a witness contributes if |Y ∩ U| ≥ d−t. The probability for one witness is at most 2^(−d+20t), using the earlier binomial sum. For two fixed different witnesses it is at most 2^(−2d+d/8+40t), by counting missing subsets in each and using the lower bound on the union size. Hence

    E 2^|L(Y ∩ A)| ≤ 1 + M·2^t·2^(−d+20t)
                       + M²·2^(d+r)·2^(−2d+d/8+40t)
                     ≤ 1 + 2^(−d/2).

The three terms cover zero, one and at least two contributing witnesses, allowing all old labels in the last case. Independence of the A and F parts of Y and the third block property now bound the total from these new inputs by N₀·2^(k−r+o(d)).

For the remaining inputs the new output contains fewer than 4d members of B. The fraction of all subsets of B this permits is at most 2^(−32d)·24^(4d) ≤ 2^(−12d). Even counting all old subsets, this costs at most 2^(k−11d) outputs. Thus

    |im H| ≤ N₀·2^(k−r+o(d)) + 2^(k−11d).

Starting with a failure gives the asserted bound below 2^(k−cd) for any sufficiently small fixed c>0. Since cd>√d eventually this contradicts the proposed test. This proves the theorem.

## A sufficient number of disjoint wins

Here is a partial result in the other direction. If

    q ≥ (ln 2 + ε) 2^d

for any fixed ε>0 and d sufficiently large, then the sharp total count holds and **each** label occurs at least 2^(k−1) times. At q ≥ (ln 2) 2^d the lower bounds are 2^(k−o(1)) and 2^(k−1−o(1)). In particular the interior estimate of the theorem holds there for d=o(k). These bounds need only the disjoint survival witnesses and the increasing contraction with loss at most d. The outputs need not be minimal unions. Here ln is the natural logarithm.

Let u_i be the probability of discarding i in an otherwise fair input with i forced present. For p=1−2^(−1/3), the union of three independent inputs at density p is fair. Losing the forced i on the union requires losing it in all three. Hence

    ∑ u_i^(1/3) ≤ d/p,

by independence and the expected loss at density p. This is the coupling used in [C031](../research/claims/C031.md) with three copies. Let S contain the s=⌈2^(3d/4)⌉ largest u_i (or all labels if fewer). The chance that a fair input loses any label outside S is at most

    (1/2) ∑_{i outside S} u_i ≤ (d/p)^3 / (2s²) = o(2^(−d)),

since each outside u_i has cube root at most d/(ps).

For an arbitrary selected X ⊆ S draw Z outside S with independent fair bits. For each i ∈ X ∖ H(X), at least q−s of its disjoint witnesses lie entirely outside S. The chance that Z contains one of these is at least

    α = 1 − (1−2^(−d))^(q−s) ≥ 1 − exp(−(q−s)2^(−d))

for q>s. The success events for the at most d lost labels are increasing in Z. Their simultaneous probability is at least α^d by positive correlation. Indeed for two increasing functions condition on one bit and apply induction. The two conditional means increase with the bit, so their covariance is nonnegative. Iterate for a product of indicator functions. All members of X then survive on X ∪ Z.

Averaging also over a fair X and subtracting the probability of any loss outside S proves

    |{Y | H(Y)=Y}| ≥ 2^m (α^d − (d/p)^3 / (2s²)).

The fraction of all inputs that are fixed and contain a designated label is at least α^d/2 − (d/p)^3/(2s²). Inside S restrict X to contain it. Outside S use positive correlation with the extra requirement on Z. These are counts of distinct outputs. For q ≥ (ln 2)2^d one has α≥1/2−O(2^(−d/4)), giving the estimates at equality. For q ≥ (ln 2+ε)2^d the lower bound on α exceeds 1/2 by a fixed margin eventually. The two boundary tails in C030 have only 2^o(k) values when d=o(k). This proves all the assertions.

[A stronger count](2026-12-14-omission-matching.md) reaches 0.62·2^d by recovering inputs even if they lose selected labels. It also gives a separate conditional result with 256d² witnesses, using a smaller-size premise.

## Prescribing a label can fail even with maximum matchings

Take q ≤ 2^(d−2√d), still subject to the theorem's bound on the number of labels. The block construction can ensure

    E(2^|I(Z)| − 1) ≤ O(d 2^(−2√d)).

In fact the same two cases for m show ρ ≤ O(2^(−2√d)). Apply Markov to the excess above one in the third block estimate, using (1+ρ)^(d+r)−1=O(dρ) and the exponentially smaller exceptional tail.

For H₀ take g+1 disjoint triples. In each orient a three-cycle and retain the winners of pairs inside the input. This gives five outputs including the empty set at loss one, and every good set contains at least two of the three vertices. Use r−2(g+1) further identity labels and r−(g+1) unused ones. Each good set contains all unused labels, so has size at least r+g+1. Here

    N₀ = 2^r(5/4)^(g+1).

On new inputs Y with enough B, an output containing **any** label of D requires |I|+|L|>0. In that case 2^(|I|+|L|) ≤ 2(2^(|I|+|L|)−1). By the previous counts the number of outputs meeting D is at most

    2^(k−11d) + 2^k (5/4)^(g+1) O(d 2^(−2√d)) < 2^(k−√d)

eventually. Thus all d−r labels in D miss the desired interior count, even counting their occurrences at the boundary. For d=⌈2 log₂ k⌉ the maximum q=⌊(m−1)/d⌋ already meets this premise. For d=⌈log₂ log₂ k⌉ the construction instead permits q=⌊2^(d−2√d)⌋. In both cases the three conditions hold.

In contrast, a fraction 1−o(1) of new inputs have enough B and neither I nor L nonempty, by their mean excess estimates. For every such input the old outputs are exactly those of H₀. Thus the new image exceeds 2^k and an identity label in K occurs at least (1−o(1))2^(k−1)(5/4)^(g+1) times. Discarding the two tails still leaves more than 2^(k−1) occurrences. These examples prove the class is inhabited even at maximal matchings in the first regime, and disprove replacing the existential label by a prescribed one. They are not model counterexamples.

For the general q=o(2^d) of the theorem the same H₀ gives qualifying winner tables without any assumption on P. It meets the no-good-set premise, which suffices for the construction. The small estimate on occurrences of D just proved is only asserted in the smaller range of q.

## A shorter reduction without the extra restrictions

There is a deterministic proof of the unrestricted equivalence that avoids the estimates above. Let an arbitrary old map on m labels have rank k, loss at most m−k and N outputs. Add k dummy labels and p packets of m² fresh labels each. Each packet has m labels tagged by each old label. Use loss allowance m, so the new rank is k+pm². Choose winners of sets of size m+1 as follows.

- With no fresh label, choose a survivor in the old part. At least m+1−k old labels are present.
- With at least one fresh label, if all fresh labels there have the same tag i and i survives on the old part, choose i. Otherwise choose any fresh label.

Every old winner belongs to the old output on the old part of the whole input, and no dummy wins. When a full packet is selected, every old survivor i wins somewhere. Indeed take all selected old labels, say s in number, and add m+1−s fresh labels tagged i from this packet. Here 1≤s≤m.

Write z=2^(m²)−1. There are at most

    N (z+1)^p + 2^m z^p

outputs. The second term covers the case where no full packet was present. Then the fresh output also has no full packet, and we allow every old trace. Choose p=2^m(z+1), for instance. The inequality z(z+1)^p ≥ (z+p)z^p follows by induction, so 2^m z^p < (z+1)^p for m≥1. Thus N<2^k implies fewer than 2^(k+pm²) outputs. This is a new counterexample **conditional** on an old one. The converse is immediate from the loss of a union of winners. This proof has no matching or boundary conclusions.

## Formal scope and audit

[OmissionWinners.lean](../standalone/OmissionWinners.lean) checks the shorter reduction. `Single` uses a ground type with a duplicate-free exhaustive list, a choice on predicates of size d+1, and any list covering the outputs including ∅. Ranks start at two, as in `AllRanks`. Rank one follows immediately since the whole ground set has a winner and the empty input does not. The proof of `of_all` removes one empty row. In the reverse direction `old_cover` adds one. The predicate `Correct` also permits an old survivor in the last case of the second rule above. The existence proof supplies a fresh winner there, and the decoding argument only uses the weaker specification. `decode`, `encode_cover` and `negligible` check the packet argument, and `iff_all` gives both implications. The matching and boundary results in this note are ordinary proofs.

The theorem `iff_algebras` composes with [OmissionRank](../standalone/OmissionRank.lean). It gives equivalence with the spectrum statement on small carriers under the Scott, application, combinator, order-reflection and two-output assumptions in [A040](../research/approaches/A040.md#model-scope). It does not turn an individual count into the first missing size. That step still uses the least failing rank and minimizes on the corresponding family.

The first local audit of this module compiled the code but left its name out of the separate export module list. The pinned exporter reported 54 missing constants and returned zero. The old hash and 6,812 replayed declarations were unchanged. That run failed to verify the new code. The [corrected audit](../standalone/check.py) derives the export environment from the actual imports of [Audit.lean](../standalone/Audit.lean) and rejects the observed diagnostics even at status zero. The [negative control](../results/omission_rank_export.py) supplies just Init and requests a missing theorem. [Result](../results/omission_rank_export.txt). The correction leaves the prior axiom policies intact. The new export has SHA256 `d89c4c85787a35146feac0cdb368074b79b2305dd61aea085aed7d013a7b164a`. Both kernels accepted it with 6,971 declarations checked by Nanoda and 1,148 exact axiom checks in the Lean audit.

## Controls and open question

Run `python3 results/omission_rank_winners.py` with Python 3.11 or later and assertions enabled. The [direct checks](../results/omission_rank_winners.py) verify both a small maximum matching example and the one-packet rule for every normalized old map at loss one on three labels. On the resulting 14 labels all 2^14 inputs are checked for each of 36 old maps. In each table a partial packet can fail to decode. Integer and rational arithmetic tests the exceptional ratio, boundary exponents and the sufficient estimate at four values of d. [Output](../results/omission_rank_winners.txt). There is no random seed, solver or timeout. These finite checks do not simulate the asymptotic construction.

The sufficient estimate at a positive constant times 2^d leaves a gap. Can one reach 2^(k−o(d)) total outputs for all tables in the theorem at even one choice of q=o(2^d) and d=d(k)? By the linear deficit in the converse this would suffice. The one-label estimate and the conjecture about actual models remain open.
