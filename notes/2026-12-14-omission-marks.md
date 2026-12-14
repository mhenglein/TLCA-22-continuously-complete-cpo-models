# A tournament on the projection can force a common row

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof

Let H be an increasing contraction on m=k+d labels V with loss at most d, k≥1. The distinct outputs at sizes above d are called large rows. Call a large row successful if at least 2^(k−1) different large rows contain it.

**Theorem.** Suppose some d-set C passes this test for every two distinct outsiders x,y.

    H(C+x+y) meets {x,y}.

Then there is a successful row H(C+x) for some outsider x. If even one outsider z fails to survive in H(C+z), one can choose the successful row inside C.

There is no lower size assumption on H(C+x) beyond nonemptiness. In particular this can find a successful singleton. The test says precisely that the projection on the k outsiders with C fixed loses at most one label. Indeed two simultaneously lost labels would fail the test by monotonicity.

By [the rank reduction](../research/approaches/A040.md#model-scope), **at a first failing rank every d-set C must have a pair of outsiders that both disappear**. When the test passes, any label of the successful row has at least 2^(k−1) omissions in the extensive formulation. At a first failure deleting that label would supply as many further outputs after including the empty row. No smaller-rank hypothesis is used to get the omissions.

One local consequence complements the [three-swap theorem](2026-12-14-omission-local.md) and the [random-order bound](2026-12-14-omission-prefix.md). Fix a (d+1)-set U, take i∈H(U), put B=V−U and C=U−i. It is enough to check pairs in B alone, since i survives on adjoining it to C. In the notation of the random-order proof this is ℓ({i})≤1. If it holds then U contains a successful minimal large row. Indeed we get a successful row inside C unless all outsiders survive at C. In that last case H(U) itself succeeds, by reading all selections of B with U present. Take a minimal large row inside the successful row. Thus it suffices here to have **one** such first deletion, even if other orders have very large stopping losses.

## The two maps on a tournament

Let W be a nonempty set of n vertices with one winner on each pair, written x→y if x beats y. Let O_x be those x beats, L_x those beating x and r_x=|O_x|. Use probability weights p_x satisfying

    r_x p_x = p(L_x),          p(S) = Σ_{x∈S} p_x.                    (1)

They exist by [stationarity](2026-12-14-omission-flow.md#one-deletion). Equivalently move from a vertex to each vertex it beats with probability 1/n each and otherwise stay. The Cesàro averages of the iterates have a stationary limit point. Zero weights cause no problem.

Consider any two increasing maps K,F on subsets of W with

    K(S) ⊆ S ⊆ F(S),

where K(S) contains every winner of a pair in S. Only K is required to record the tournament. Let D range over the **distinct pairs** (K(S),F(S)), writing F_D for their second coordinate. Then

    Σ_D p(F_D) ≥ 2^(n−1).                                            (2)

The same weights work for every pair of maps on this tournament. This uniformity allows unrelated changes on other coordinates.

### Application

Take W to be the outsiders x failing to survive in H(C+x). The others, called strong, always survive when selected with C. If W is empty, varying the outsider selection containing any fixed x proves the theorem. Otherwise choose tournament winners from H(C+x+y) on W. For each subset J of the strong labels, let S vary in W and put

    R = H(C∪J∪S),       K(S) = R∩W,       F(S) = {x∈W : H(C+x)⊆R}.

These maps satisfy the hypotheses. The pair is a function of R. Different J give disjoint rows since the strong trace is exactly J. One may reset H through size d before this argument. Then the empty output has F empty and makes no contribution. Summing (2) over J shows the p-weighted average over x of the number of different large rows containing H(C+x) is at least 2^(k−1). This gives the assertion inside C.

## Proof of the weighted inequality

We use the following elementary tournament fact several times. On nonempty selections from any b≥1 vertices with any fixed other vertices present, the trace of K on the b vertices has at least 2^(b−1) values. Indeed call a set good when each outsider beats a member. At least one of two complementary sets is good, since two witnesses of failure on opposite sides cannot play their match. The empty set is never good. Two good sets giving the same trace cannot be nested strictly, since an added member beats a member of the smaller set. For incomparable sets any two members of one difference would supply a visible winner. So both differences are singletons, each of which has to beat the other by goodness and equality of traces. This proves the fact, also used in [C016](../research/claims/C016.md).

### What must be paid

Write the output pair at input S as D(S). For a row D=(Y,F_D), every input in its fibre is Y itself or Y+x for a single x outside Y. Indeed two lost labels would play a match. Use b=1 if Y itself is in the fibre and b=0 otherwise. Put

    A = {x : D(Y+x)=D, x outside Y}.

Every member of Y beats every member of A. Since Y∪A⊆F_D, at least p(Y)+p(A) is available in this row. Its inputs require in total (b+|A|)p(Y)+p(A). Summing the requirements over all rows gives Σ_S p(S)=2^(n−1). It remains to pay

    (b+|A|−1) p(Y)                                                   (3)

per row from the remaining weights. A remaining weight is a pair (x,D') such that x belongs to F_{D'} but to **no** input giving D'. Its value is p_x. We will never use one such pair twice. Several different vertices may use the same row.

### Weights available at one row

For a vertex x∈A let its position be (Y,x). This identifies D uniquely, by the input Y+x. Any remaining weights assigned below to that position have first coordinate x and come from rows whose K-trace on L_x is exactly Y.

* If x beats t in A, at least max(0,r_x−1) weights are available, and at least r_x when r_x≥4. For r_x≥2 take Y+t together with any nonempty subset of O_x−t. Each answer marks x in F by the input Y+t. It retains Y and contains a member of O_x by the match within O_x. Hence no input giving it contains x, since then x would survive. The tournament fact gives at least 2^(r_x−2) different rows. This suffices. At r_x=1 use zero.
* If b=1 and x beats nobody in A, at least r_x are available. For r_x>0 extend Y by nonempty subsets of O_x. The answers mark x and retain Y by monotonicity. Any answer with a survivor in O_x works as before. Otherwise the added set was a singleton t and the answer differs from D since t∉A. No input giving it can contain x, since it would have to be Y+x. The tournament fact gives at least 2^(r_x−1)≥r_x different rows.

Use these weights only for the positions specified below. As usual a sink of a subtournament is a vertex beating no other member. There is at most one sink.

If b=1, use all positions of A. Each x gives at least (r_x−|O_x∩A|)p_x by these rules. Their sum is at least |A|p(Y) by (1), since summing p(L_x) over A counts each member of Y once per x and each member z of A once per vertex it beats in A. This pays (3). No transfer below ever arrives at a row with b=1.

### Transfers when the base input is missing

For b=0 allow an incoming amount e≤p(Y) still to be paid, initially zero. If a transfer arrives it names a vertex s∈A, except for a terminal case described below.

First suppose there is no arrival and A has no sink. Every x in A beats another member, so the same sum as for b=1 suffices.

Otherwise choose t to be the sink of A if it exists. If A has no sink choose any t different from the incoming s. Put B=A−t. Use the ordinary weights above for x∈B only. Each beats someone in A. Write N for the number |B| and, if B has a sink, denote it by v. The sum available is at least

    Σ_{x∈B} (r_x−1)p_x ≥ N p(Y) + Σ_{x∈B} (|O_x∩B|−1)p_x.

This is (1) with the internal matches of B counted. Only v could give a negative term, and if r_v≥4 the stronger ordinary bound cancels that term. Thus the unpaid part of (3) plus e is at most e+p_v if v exists and at most e otherwise.

If an arrival has s=t, this is the terminal case below, since t was chosen different from s whenever there was no sink. If B is empty without an arrival nothing is required. In all other cases with a positive unpaid amount choose v to be the sink of B when there is one, otherwise take any v∈B beating t. Such a choice exists, and a sink of B necessarily beats t since every member of B beats someone in A.

Transfer the unpaid amount to

    Z=Y+v,          named vertex t.

The amount is at most p(Z), and t is marked at Z because D(Z)=D. If K(Z+t)=Z, the receiving row is D(Z+t) with first coordinate Z and t in its A. It has b=0, since K(Z)=Y. Otherwise finish by the terminal rule. Each base strictly increases in size. There is at most one arrival at a given Z, since the sending row must be D(Z) and sends only once. Process rows in increasing order of base size. In fact the first transfer requires r_v≤3, and all later lost candidates in a receiving group have to lose to this v since it remains in every later base.

### Terminal rule

Write P for the previous base, so K(Z)=P and Z=P+v₀ with v₀ beating t. The previous position (P,t) was left unused. We finish here in either of two cases.

1. K(Z+t)≠Z. There is no position at (Z,t). The amount owed is at most p(Z).
2. K(Z+t)=Z and t is the sink of the receiving group A. Its position (Z,t) was left unused as well. The total owed, including the local shortfall, is at most p(Z)+p_v if B=A−t has a sink v, and at most p(Z) otherwise.

In both cases the amount is at most r_t p_t by (1). Indeed every member of P beats t by the **sending** group, v₀ beats t by choice, and in the second case so does any indicated v.

For r_t>0 use Z with any nonempty selection from O_t. The answers mark t because Z does. They retain P and omit t. As before, any survivor in O_t rules out t in every input giving the answer. With no such survivor we must have added a singleton u and retained all of Z, by loss at most one. The only possible input with t giving this answer would then be Z+t. In case 1 its K-coordinate is different. In case 2 the same answer would put u in A, impossible since t beats u and is a sink there. Thus the tournament fact supplies at least 2^(r_t−1)≥r_t remaining weights for t.

These weights have K-trace on L_t either P or Z. Neither position was used for ordinary weights at t. Also two terminal steps for the same t cannot share a position. A starting position (P,t) specifies the sending row by P+t, and an ending position (Z,t) has at most one arrival. An ending position cannot start a further transfer naming t. It is either absent or belongs to the receiving row where the procedure just ended. Thus no weight is reused. Summing proves (2).

## Why a transfer is needed in this proof

Use vertex bits 1,2,4,8. Their beaten sets, as bit masks, are 6,12,8,1 respectively. In this order unnormalized weights satisfying (1) are 2,1,3,4. Take K to give exactly the pair winners. Put F(S)=S∪{1,2,4} when S contains mask 3 or 5 and otherwise F(S)=S. The inputs 3,5 give the row (1,7) with cost 2 in (3). Of **all** remaining weights for vertices 2,4 with the specified trace 1, the only one is at vertex 2 in row (13,15), worth 1. The missing amount can be paid at vertex 4 using trace 3, by extending input 3. Thus requiring every repetition to pay for itself at its own trace fails. This concerns a proof restriction only.

## Checks and remaining question

[Code](../results/omission_rank_marks.py) · [Transcript](../results/omission_rank_marks.txt). Run `python3 -B results/omission_rank_marks.py` with assertions enabled and Python 3.11 or later. The direct inequality check uses neither transfers nor the estimates per group.

Through n=4 the check covers all K,F and all compatible tournaments. It takes each increasing contraction losing at most one up to relabeling and every choice of compatible pair winners. The stationary probability is unique since distinct closed classes would have a match between them. For each K, partition every fibre into blocks and start F at the identity. Propagate unions within blocks and upwards until stable. This terminates by inclusion and gives the least possible F making each block constant. Every admissible F supplies such a partition by equality within K-fibres. The least version can only merge rows and decrease each weight, so the direct test there suffices. At four vertices this gives 143,090 tests from 356 representatives of 7,062 maps K. The tiny checks include n=1.

The separate expense check replays the individual assignments of weights, including disjointness, on the four-vertex example, a five-vertex example requiring two successive transfers under the displayed estimates, and 480 further maps on four through nine vertices with seed 1742201. It checks 25,437 individual expenditures. The samples stress mergers by generating equality groups and taking the least marks. They do not exhaust larger sizes.

**Open.** Does some successful minimal row still exist when every d-set has two outsiders disappearing together? In particular, for a projection losing two, how can one count the rows simultaneously above the different answers forced by empty pairs? Inequality (2) is proved here only for a tournament.
