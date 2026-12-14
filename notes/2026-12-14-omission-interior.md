# Stationary input after the boundary change

14 December 2026 · Working proof for [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174)

## The claim

Fix any positive integer d=d(k) tending to infinity with d=o(k). At every sufficiently large k there is an assignment on m=k+d labels meeting all three restrictions of [C030, Theorem 1.2](../research/claims/C030.md). For **every** choice of winners of its complementary contraction, the [exchange chain](2026-12-14-omission-flow.md) has a unique stationary law. Use that law to force a d-set in the contraction input X and take all other bits independently and fairly. Let Y be the assignment value at the complementary input, so Y=V ∖ H(X). Call Y interior when

    34b < |Y| < m−b−1,      b=⌊d/130560⌋.

For any label v, even conditioning on Y being interior and omitting v, each fixed order α>1 gives

    Rényi entropy of order α ≤ k−Ω(d).

This holds uniformly in v as k grows, with the starting rank allowed to depend on α. The unconditioned version and the version conditioning only on being interior also hold. Thus even testing all labels and ignoring the boundary cannot supply C030's bound by this particular collision or Rényi estimate. The actual count of interior values omitting a label exceeds the target on these examples.

## Building the assignment

Use the notation of the [five-label construction](2026-12-14-omission-flow.md#local-data) for G, the local input law, the count class D and the chosen words Y(x). Here write Z(x) for a chosen word to distinguish it from an assignment value. We use the list covering all of D. Put

    r = 512b,     g = ⌊√d⌋,     t = largest common multiple of 96 and 250 at most r/4,
    e = r−3t,     l = r−2t.

Here “common multiple” allows any multiple of the least common multiple. Eventually t is positive, t∼r/4, g=o(t) and k−r>2b+2. On 5t labels in t blocks let F be the product of the local maps G with the following changes.

* At every tuple x in D use Z(x).
* On strict supersets of any member of D use the whole input.

The resulting map preserves inclusion. Tuples in D have equal size 7t/2, and the selected word lies between the product output and the input. All newly enlarged values on strict supersets contain every smaller value. The loss is at most 2t.

Use 2r labels K, comprising the 5t labels, e identity labels and l unused labels. Apply F on the blocks, preserve the selected identity labels and discard all unused ones. This loses at most 2t+l=r labels. Complement on short inputs to obtain a rank-r assignment on K. Beyond its short inputs it is extended by the full set.

There is no free set of size r−g in this assignment. Its complement X would have size r+g and every outside label would survive when added to X. All unused labels must already be in X. Thus the block part of X has at most 2t+g labels, and even after one addition F acts as G in each block since 2t+g+1<7t/2. A block containing fewer than two labels cannot retain the next one. A block containing exactly two would have to retain each of the other three upon adjunction. That pair would be absorbing, contrary to the unique closed class with six states. So the blocks need at least 3t labels, a contradiction.

Take V₀ of size r+d, with B=V₀ ∖ K. Apply [C030, Lemma 2.1](../research/claims/C030.tex) with its parameters ℓ=1 and b in place of its t. The size requirement follows from 255r ≤ d < 255r+130560. The old assignment on K is changed near sets W in B, each of size between r−b and r−1 and with pairwise intersections smaller than 32b. This restores the small fixed inputs and the forced complements. The free-set transfer applies at size r−g>34b+2. Finally add a set J of k−r new identity labels in the product, restricting inputs to size below k. As in C030, use the old witness for a nonempty old part of the desired omission, and any r old labels otherwise. Include every new label outside the omission. Two distinct new labels can be deleted separately to force the union. Freeness passes to subsets, and a free (k−g)-set would have at least r−g old labels. This proves all three conditions.

## Why the stationary law is forced

A state A has d labels. Its complement S has k labels. At each step remove a uniform y from S, forming T=S ∖ {y}, then return to S's side a chosen winner outside C(T). We prove reachability of one closed class using only the choice of y, regardless of the fixed winner rule.

1. If any label of J is missing from S, choose y in the old part of S. Then T has at least r old labels, so the winner has to lie in J. Repeat until S contains J. Subsequently keep J there by choosing old labels. On such steps write S₀ for the old part of S, of size r. The old assignment on S₀ ∖ {y} determines the possible winners.
2. Remove labels of B from S₀. Its size stays r. At any ordinary step the winner is in K since the old value contains B. By the C030 rule a step can be exceptional only if S₀ has intersection at least r−1−b with some W. There can be at most one such W since intersections of different W's have size less than 32b. Without such a W take any y in B ∩ S₀. With such a W choose y in S₀ ∩ W belonging to both immediate subsets of W used for the insertions. This is possible since at most two letters are excluded. If the step is exceptional then it must use that W and neither insertion can apply after deleting y. Its assignment value contains W, so the winner lies outside W. Hence the number of B labels decreases, or stays fixed with the intersection with W smaller by one. In this latter case no other W′ can immediately meet the threshold. Indeed S₀ after the step has at least r−2−b letters of W, and r−2−b + r−1−b − r > 32b. Repetition must therefore remove a B label after finitely many steps, unless none remains.
3. Now S₀ lies in K, where every such step is ordinary. If S₀ contains any unused label, choose it for y. Winners are never unused since the complementary map defining the old assignment on K discards all l of them. Repeat. At this point A contains B and all unused labels. Its 2t remaining positions are in the blocks or the e identity labels.
4. Whenever a block contains fewer than two members of A, choose y from that block. The block part of A+y has size at most 2t+1 < 7t/2. Thus the winner comes from an overfull block or from an identity label. The sum of shortfalls from two per block decreases by one. This reaches balanced states with two per block and no identity labels in A.

The balanced states are closed. Adding an identity label in either group makes precisely that label win. For J this follows because T has r old labels. For the e old identity labels, no block is overfull. Adding to a block makes its unique local triple winner win. Thus the product of the local six-state classes, with B and all unused labels fixed in A, is a closed communicating class reachable from every state. As in the [single-winner proof](2026-12-14-omission-flow.md#implementing-the-choices-with-single-winners) the only stationary law is the product of the local laws on those states. This conclusion also accounts for states far from the special input layer.

## Interior probabilities and counts

Under the stationary input law all of B and all unused labels are forced present in X. The block inputs follow the t independent local laws and the k−3t identity labels are fair and independent. On the event that the blocks form a tuple in D the old assignment input lies wholly in K. It has at least 3t/2 labels and at most 3t/2+e<r labels. It is ordinary since 3t/2>34b and the W's lie in B. Hence the contraction output is exactly the word Z(x) together with the selected identity labels. The word has size at least 7t/2−2t=3t/2. Both the assignment value and its complement therefore have size at least 3t/2. Every such value is interior.

The mass of this event is at least (t+1)^(−32). For v in a block require also that this block is full, which forces v in the word. Within D this has probability 12/96 by permutation symmetry and the local table. For v an identity label require its presence, of probability 1/2. Thus either way at least 1/(8(t+1)^32) of the **unconditional** probability goes to at most

    2^(k−3t) (5t+1) 2^(3t−t/250) = (5t+1) 2^(k−t/250)

interior values omitting v. Conditioning can only increase the total mass on those values. The same proof covers conditioning on interior alone or no conditioning. Convexity of the α-th power as in the flow proof gives an upper bound k−t/250+O_α(log t) on the entropy in each case. Here t grows linearly in d.

For v in B or among the unused labels the stationary old assignment input always lies in K and omits v. An interior value omitting v can occur only when the old input has at most 34b labels. A larger input either returns the full old value or uses the ordinary rule, which includes v. There are at most 2^(476b) possibilities in the small case by the ball estimate of C030, and 2^(k−r) new parts. The conditional entropy is at most the logarithm of this support, at most k−36b. Conditioning is defined since taking X full on old labels and omitting about half of J gives an interior assignment value omitting v with positive probability.

Finally the nine disjoint local intervals from the flow proof all use at least three input bits. Their products force distinct outputs even after the changes to F. With unused labels present the K-input to the contraction has size at least 3t+l>r. Every choice of the e identity bits gives a separate output. All these old values are retained by C030, Lemma 2.1, and each gives all choices of the J bits. In particular at least 5·9^(t−1)·2^(k−3t) values omit the label of bit 16 in the first block. Removing the two boundary tails costs only 2^o(k) values by C030. Thus the actual number of counted omissions for this label exceeds 2^(k−1) eventually. The small Rényi entropy for **every** label is an obstruction to that estimate of the support size. It leaves the absolute count, the analogous Shannon entropy question and the full spectrum open.

[Follow-up](2026-12-14-omission-shannon.md). These very examples have Shannon entropy above k by a linear term in d, including upon conditioning on an interior omission of a block or identity label. The conditional statement still fails on unused and B labels. The general question remains open.
