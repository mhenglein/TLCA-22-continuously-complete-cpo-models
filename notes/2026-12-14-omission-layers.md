# Count the outputs at one input size

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

Let H be an increasing contraction on subsets of m labels V, losing at most d labels on each input, with k=m−d≥1. For 0≤r≤k ask whether

    |{H(X) : |X|=d+r}| ≥ binom(k,r).                                    (1)

Deleting the d smallest labels on every input, or the whole input if smaller, gives equality for every r. The surviving r labels range over all r-subsets of the top k.

The following stronger test allows a fractional cover. Each input X gives an interval I(X)=[H(X),X]. Assign nonnegative masses to the subsets of V so that every interval on this layer has mass at least one. Is the total at least binom(k,r)? Unit masses on the actual outputs suffice as a cover. A packing by disjoint intervals implies this stronger bound, as does a fractional packing assigning weights to inputs such that each point belongs to intervals of combined weight at most one.

**Results.** Disjoint packings exist at r=0,1,k−1,k for every d, and at all r for d≤2. The stationary proof below for r=1,k−1 fails in general for interior layers, even allowing a choice of the seed distribution. Conditioning the stationary Shannon question on the middle layer also fails. **The middle-layer count in (1) remains open.**

## Why the middle layer matters

Even just (1) for r=⌊k/2⌋ would settle the [model question](../research/approaches/A040.md#model-scope). Apply it to n independent blocks using H on each. If N is the full image size, then

    N^n ≥ binom(nk,⌊nk/2⌋) ≥ 2^(nk)/(nk+1).

Taking nth roots gives N≥2^k. A subexponential loss in the layer bound suffices. With all layers, for z≥1 we would get

    (∑_{Y in im H} z^|Y|)^n ≥ (∑_{r=0}^{nk} binom(nk,r) z^r)/(nk+1),

since each output in layer nd+r has size at least r and appears on at most nk+1 layers. This would also give the [weighted bound](../research/approaches/A019.md#a-weighted-question-at-all-ranks) by complementing. For fractional covers the same two arguments use product masses, counting only points lying in intervals of the layer in question.

For the unweighted conclusion one can restrict the middle-layer test to [single winners with all three conditions of C030](2026-12-14-omission-winners.md#result), d=⌈√k⌉ and maximum disjoint witness counts for every label. Even binom(k,⌊k/2⌋)·2^(−o(d)) for all such maps at arbitrarily large ranks suffices. Indeed a counterexample to the full count would give maps with fewer than 2^(k−cd) total outputs at every large rank for some c>0, and log₂(k+1)=o(d).

## A packing from questions

If there is a [forced tree](2026-12-14-omission-tree.md) of depth k, take the leaves with r yes answers. At each such leaf use as input **all** labels except the k−r no answers. By monotonicity its output still contains the yes labels. The intervals are disjoint by the first differing answer. This proves the packing statement at all layers for d≤2 and for the [order criterion](2026-12-14-omission-order.md). At any viable first label, the yes subtree gives binom(k−1,r−1) intervals forcing that label when r≥1.

There is no such packing argument for the general middle layer. [C025](../research/claims/C025.md) bounds **every** disjoint packing of one example at k=256 by less than 2^137, while binom(256,128)≥2^256/257. The fractional question escapes this obstruction.

## Two layers at arbitrary loss

The cases r=0,k require just one interval. For the others choose a winner w(W)∈H(W) on each (d+1)-set W. Use any stationary law π on d-sets A for the chain that adds a uniformly chosen outsider h then removes w(A+h). Such laws exist on this nonempty finite space. Write

    p(X)=Pr(A⊆X),      q_r(Y)=∑_{|X|=d+r, Y∈I(X)} p(X).

The sum of p(X) over a layer is binom(k,r), by counting extensions of A. We claim q_r(Y)≤1 at r=1 and k−1, giving the fractional packing. Equivalently a random input obtained by adding r uniformly chosen outsiders to A places any given point in its interval with probability at most 1/binom(k,r).

For r=1, after adding h the probability of containing Y has increased by Pr(|Y∖A|=1)/k. Removing the winner restores the old probability. Each extension X counted by q₁(Y) has probability p(X)/k and loses a member of Y. Therefore

    q₁(Y) ≤ Pr(|Y∖A|=1).

Equality holds for the union of the chosen winners, since on size d+1 the output then consists of just the winner.

For r=k−1 we use a property that holds across **all** proper layers. Fix Y. For S=V∖A consider the family

    B(S)={B : ∅≠B⊆S, H(V∖B)⊆Y⊆V∖B}.

**For every A of positive stationary probability, B(S) is empty or its members have a common label.** To see this, update S to S′=(S−h)+w with w=w(A+h). If even one member B survives in S−h, then A+h⊆V∖B forces w∈Y. Every member avoids Y, so no new members appear. If none survives, every new member contains w. Thus the asserted property is preserved once reached. From any state lacking the property, choose h in a current member. Some member survives since no label is common to all members. The union of the members shrinks strictly. Within k such choices the property must hold. This has probability at least k^(−k), so stationarity gives the claim.

For r=k−1 the relevant B are singletons. There is at most one for each A in the support. Thus the k inputs V∖{h} with h∈S already have disjoint intervals. Averaging the number over A gives q_{k−1}(Y)≤1.

A direct packing also works for r=1. Start with any d+1 labels, eject the winner permanently and replace it by a fresh label until no fresh label remains. The k successive inputs have disjoint intervals since each winner is excluded from all later inputs.

### A deterministic form of the common-label argument

Call A generating if its outside labels admit an order i₁,…,i_k with iⱼ∈H(A+i₁+⋯+iⱼ) for every j. Such an A exists even without stationarity. Starting from V remove any survivor until d labels remain. Reverse the removals.

All stationary states of positive probability are generating. Starting with any A, take its closure by repeatedly adjoining any label that survives when added, until no more can be added. By monotonicity all obtainable labels belong to this closure, regardless of the choices. On a chain update from A to A′ the removed winner can be added back to A′. The closure of A′ therefore includes the closure of A and the proposed new label. If the closure was proper, the probability of increasing it is positive. Under stationarity the expected size cannot increase, proving the assertion.

For each generating A and each point Y, if a nonempty mask B⊆S gives Y∈I(V∖B), then the first iⱼ outside Y exists and belongs to B. Otherwise V∖B contains A+i₁+⋯+iⱼ and its output contains iⱼ. Thus in a given generating order, **the first absent label of Y must be the first label of B**. If Y∈I(V) no such nonempty B exists. This also explains the star property on all proper layers.

## A peak bound fails for every choice of seed

At d=1 even the peak bound for **actual equal outputs** at a single intermediate layer can fail by an unbounded factor, whatever distribution is used on singletons. Take an odd number n≥3 of groups of r≥2 labels each. Use a regular tournament on the groups, for instance each beats the next (n−1)/2 cyclically. Orient all matches between groups accordingly and use any tournament within each. Take H to return the union of the pair winners in its input. This loses at most one label.

For each group C and each label j in a group it beats, X=C+j has H(X)=C. Every singleton seed appears in r(n−1)/2 such inputs from its own group and in (n−1)/2 as the outside label. Thus the sum of the unnormalized weights of actual outputs at the n group points is at least (r+1)(n−1)/2. Some point has weight at least (r+1)(n−1)/(2n). For n=5,r=2 this gives 6/5. The actual layer has 75 distinct outputs against a target of 36. The forced-tree result applies throughout this construction.

## Conditional Shannon entropy fails on the middle layer

Use the five-label data and exchange law from the [flow note](2026-12-14-omission-flow.md). At t=384000 take L=3t/2+1 dummy labels, m=5t+L, d=2t+L, k=3t, r=3t/2. One can choose a single winner on every (d+1)-set and use exactly the union of those winners, with unique stationary law, so that

    Entropy(H(X) | |X|=d+r) < log₂ binom(k,r) − 280.

Here the conditioning fixes the indicated layer, with the stationary d-set extended by r uniformly chosen outsiders. This is a counterexample only to conditional entropy. The same maps have binom(k,j) disjoint intervals on every input layer d+j, and the [unconditioned stationary Shannon question](2026-12-14-omission-shannon.md) is untouched.

### Proof

The local winner list in increasing triple-mask order is 4,1,8,4,16,16,4,16,2,16. Use the stationary law on pairs with masks 3,5,9,10,12,24 and masses 2,2,1,4,1,2 divided by 12. In the local experiment extend the chosen pair by fair independent choices on the other three labels. Write G for the local union of winners. Use the point law Q of the flow note, in order of masks 1,2,4,9,13,16,19,22,24,31 and weights 63,118,118,45,135,53,108,115,120,125 divided by 1000. Set b(x)=1000 Q([G(x),x]). The exact moment estimate is

    E (125/b(x))^(1/16) ≤ 100652172 / 100663296 < 2^(−1/6400).

For the first inequality the checker gives an upper bound u_b/2^20 for each root and checks b u_b^16 ≥ 125·2^320. The second is by powering.

Take t independent copies of x. Call a tuple good when ∏ b(x_i) ≥ 125^t · 2^(t/1000). The probability of failure in the product experiment is at most

    2^(t/16000) · (E (125/b(x))^(1/16))^t < 2^(−36)

by Markov's inequality. Condition now on the total size 7t/2. This event has probability binom(3t,3t/2)/2^(3t) ≥ 1/(3t+1). Thus in that layer less than 2^(−15) of the probability is bad.

A word sampled from Q^t meets the product of the local intervals of any given good tuple with probability at least 2^(−3t+t/1000). Consequently there is a list of M=(5t+1)·2^(3t−t/1000) words hitting every good tuple of total size 7t/2. Indeed with M independent samples the chance some such tuple is missed is at most 32^t exp(−5t−1)<1. Choose one hit Y(x) for each such tuple.

Implement these choices as in the flow note, now on **all** these good tuples in the target layer instead of one type. Each (d+1)-set has at least 2t+1 old labels. Ordinarily use the winner of the first triple in the first block with at least three labels. If the old part x is a good tuple of size 7t/2, the set has exactly two dummies. As the two dummies vary, assign winners surjectively to Y(x). This is possible since binom(L,2)≥7t/2 and some block is overfull so Y(x) is nonempty. On x plus all dummies the union of winners is exactly Y(x) since any exceptional old tuple contained in x is itself x, and local intervals include all ordinary winners.

The exchange chain still has the product stationary law with all dummies present. Missing dummies can be inserted one at a time and are never removed. With all present each overfull trade uses only 2t+1 old labels, so is ordinary. A short block can be filled at the expense of an overfull block until every block holds two labels. Thereafter updates choose a uniform block and follow its local chain. The unique local class is certified in the flow note. This proves accessibility and uniqueness exactly as there. The conditional distribution of X with all dummies present and |X|=d+r is therefore the product experiment conditioned above.

The resulting output is supported on the M words except with probability less than 2^(−15), and always is a subset of the old 5t labels. By first recording the good/bad bit its entropy is at most

    1 + log₂ M + 5t·2^(−15)
    < 3t − 301
    < log₂ binom(3t,3t/2) − 280,

using log₂(5t+1),log₂(3t+1)<21.

Finally the local inputs 31,15,23,27,7,11,25,10 have pairwise disjoint intervals, with size generating polynomial z²(1+z)³. Use them independently in every block with all dummies. Every local triple winner is forced in the global output by taking that triple, two selected labels in every other block, and all dummies, an ordinary (d+1)-set. The resulting product packing has size polynomial z^d(1+z)^k. Thus the requested layer lower bound itself holds on these examples.

## Evidence and next question

Run `python3 -B results/omission_rank_layers.py` with assertions enabled. [Output](../results/omission_rank_layers.txt). The checks enumerate all choices of winners and all closed classes for 2≤m≤4 and 0≤d<m, checking both boundary weights, the common-label property and first missing labels in all generating orders from every supported state. They count the actual size-three outputs of the ten-label example. The last section uses the previously checked five-label chain and verifies the moment, entropy constants and local disjoint packing by integer arithmetic. The large list is proved to exist.

Can one obtain the middle-layer count without prescribing which inputs must supply its mass?
