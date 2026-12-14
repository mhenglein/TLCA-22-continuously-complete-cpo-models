# A small set obstructing every triple at loss two

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof with integer checks

## Statement

Let H be an increasing map on subsets of V with H(X) ⊆ X and |X ∖ H(X)| ≤ 2. Suppose it is a counterexample on the fewest possible labels m to

    |im H| ≥ 2^(m−2).

Minimality here ranges over **all** such maps at loss at most two. In particular projections with arbitrary behavior on pairs and singletons are covered. No minimality at other losses is needed. Write X+i for X ∪ {i}. Let u_i(P) be the probability that i is lost when P+i is present and all other bits are independent fair coins, for i outside P. Write u_i=u_i(∅) and order the labels by decreasing u_i. Write S_s for the first min(s,m) labels in this order. Then

* For **every** triple T in V there exists i ∈ S_26 ∖ T with i ∉ H(T+i).
* More generally, for each r≥1, every (3+r)-set meeting S_(28+6r) in at most three labels fails to retain some label of S_(28+6r) on addition.
* Every good quadruple is contained in S_34. A set P is good if i ∈ H(P+i) for all i outside P.
* For any two distinct labels x,a, some triple avoiding a has **only x** as its winner.

Thus every restriction containing S_26 already has no good triple. The proof allows arbitrary enlargement of the union of winners on larger inputs subject to monotonicity and contraction. It gives a necessary condition on a first failure. It does not produce a failure on 26 labels from a larger one.

## Why a winner cannot require a co-winner

Write that a label wins on a set when it belongs to its image. Every triple has a winner. We can take m≥4, since the bound is immediate for m≤3. Any label v occurs in fewer than 2^(m−3) outputs. Indeed restricting to inputs avoiding v supplies at least 2^(m−3) outputs avoiding v by minimality. In particular no triple T is good, since for v ∈ H(T) the cube of inputs T ∪ Z, Z ⊆ V ∖ T, would give 2^(m−3) outputs containing v, with trace Z outside T.

Suppose x is never the sole winner of a triple avoiding a, yet a ∈ H({x,a,v}). Put W=V ∖ {x,a}. On W choose a tournament by taking a winner other than x in H({x,i,j}) for each pair i,j in W. Use arcs from the winner to the loser. Let B be the vertices v beats. If B is empty, {x,a,v} is good, which was excluded. Thus B is nonempty.

Take any Z ⊆ W ∖ (B+v). For every nonempty R ⊆ B consider the two inputs

    {x,v} ∪ Z ∪ R,          {x,a,v} ∪ Z ∪ R.

All members of Z survive because they beat v, and v survives because it beats each member of R. The presence of a on the output distinguishes the two cases. For each case and Z the trace on B contains all the tournament winners from pairs within R and is a subset of R. By C016 there are at least 2^(|B|−1) distinct such traces even with R required nonempty. Indeed every tournament-good subset is nonempty on a nonempty ground set, at least half the subsets are tournament-good and the traces there are distinct. This includes |B|=1. Thus v occurs at least

    2 · 2^(|W|−1−|B|) · 2^(|B|−1) = 2^(m−3)

times, impossible. Thus under the supposition, a cannot win on any triple containing x.

Now let B be all v ∈ W with x ∈ H({x,a,v}). Each member of W ∖ B survives when added to {x,a}. If B were empty any triple containing x,a would be good. For Z ⊆ W ∖ B and nonempty R ⊆ B take the input {x,a} ∪ Z ∪ R. The output contains x and has trace Z on W ∖ B. The same tournament on W gives at least 2^(|B|−1) traces on B, so x occurs in at least 2^(m−3) outputs, a contradiction. This proves the last bullet.

## Extra outputs at every triple

Fix any triple T, a winner v ∈ H(T) and e outside T with e ∉ H(T+e). Take any winner q on (T−v)+e. Necessarily q ∈ T−v and q ∈ H(T+e). Thus every output above T containing e also contains q. We will count **extra outputs**, containing v,e and missing q.

This works even with an arbitrary R disjoint from T forced present and then projected away. Put n=m−|R|. For

    K(X)=H(X ∪ R) ∖ R,         X ⊆ V ∖ R,

there are at least 2^(n−6) extra outputs, counting e as present automatically when e ∈ R. If e ∈ R then every output of K above T contains q, so the extras are again disjoint from these.

Set W=V ∖ (R ∪ {v,e,q}). On W consider L(X)=H(X ∪ R ∪ {v,e}) ∩ W. If L has an empty pair, every input containing it forces both v and e, because both losses were used on that pair. By [the restricted count (1)](2026-12-14-omission-closure.md#counting-just-the-inputs-containing-an-empty-d-set) we get at least 2^(|W|−3) ≥ 2^(n−6) such outputs. Otherwise L loses at most one. If two or fewer further labels suffice to force v,e in the absence of q, fix them as well. Projecting away those fixed in W leaves loss at most one and gives the same bound by [C016](../research/claims/C016.md), using one output at dimension zero.

For the remaining case let A consist of the z outside {v,e,q} that do not survive on {v,e,z}, and C be the other labels outside {v,e,q}. Then A is nonempty because {v,e,q} is not good. Every such triple for z ∈ A forces one of v,e, always the same one, or two additional labels would suffice. Interchange v and e within this subargument so that the forced one is v. There is a winning triple of e avoiding q by the preceding section. It avoids v and all of A, since otherwise combining it with a suitable {v,e,z} for z ∈ A would again use at most two additional labels. Thus it is {e,a,b} with a,b ∈ C.

Force a,b present, as well as v,e, and omit q. Any other free choices in C are visible on the output. If A has any free labels, take a nonempty subset of them. On any pair x,y of these, e cannot win on {e,x,y}, so we have a tournament and retain at least half as many traces as all subsets by C016. If A has no free labels it is already present. We therefore retain v and e with at most two bits fixed and one bit of loss on W. This also gives 2^(n−6) extras.

## The loss on a forced triple

With T present, every input losing no selected outsider is recovered by the outside trace. Let p_T be the probability of losing some selected outsider in this experiment. Counting also the extra outputs just proved and those avoiding v gives

    |im H| ≥ 2^(m−3) + (1−p_T)2^(m−3) + 2^(m−6).

Consequently p_T>1/8. The union bound yields

    1/4 < ∑_{i outside T} u_i(T).                                  (1)

Monotonicity gives u_i(T) ≤ u_i, and u_i(T)=0 when i survives on T+i.

## Bounding the tail of the loss probabilities

The j-th largest u_i is bounded for j≥3 by

    b(j)=(2^a+2^h+j−2−a)2^(1−j),
    E=⌊(2/3)binom(j−1,2)⌋=binom(a,2)+h,    0≤h<a.

Indeed restrict to the first j labels, which can only increase their forced loss probabilities. One of them wins at least a third of its triples by averaging. For this label to be lost, the other selected labels must form a clique in the graph of pairs on which it fails to win. This graph has at most E edges.

For completeness, the number of cliques of size at least two in a graph with E edges is at most F(E)=2^a+2^h−a−2. This is increasing in E and zero at zero. Delete any isolated vertices and take a minimum-degree vertex of degree t, with 1≤t≤a−1 since E<binom(a+1,2). Deleting it removes at most 2^t−1 cliques of size at least two. For t≤h the difference F(E)−F(E−t) equals 2^(h−t)(2^t−1). For t>h the difference minus 2^t−1 equals (2^(a−1−t)−1)(2^t−2^h)≥0. This proves the bound by induction. Adding the empty clique and the j−1 singletons gives b(j).

We use also the [density estimate](2026-12-14-omission-density.md) with ρ=4403/5000. The j-th largest probability is at most

    g(j)=ρ^(j−2)+j·2^(1−j),

since 1−√(2/3)>367/2000 and 2^367·4403^2000>5000^2000. Thus ∑_{i outside S_s} u_i is bounded above by either

    G(s)=ρ^(s−1)/(1−ρ)+(s+2)2^(1−s),
    B(s)=∑_{j=s+1}^{200} b(j)+G(200)        (s≤200).

By integer arithmetic B(26)<0.24915<1/4. Thus (1) gives the first bullet.

## Sets larger than triples

Let R be disjoint from T with |R|=r. Put

    K(X) = H(X ∪ R) ∖ R,          X ⊆ V ∖ R.

Write A(G) for the number of outputs of a map G on n labels divided by 2^(n−2). The preceding triple count still gives

    A(K) ≥ 1 + 2^(−4) − (1/4) ∑_{i outside T∪R} u_i(T∪R).          (2)

The extra outputs just proved have normalized count at least 1/16. The negative projection at v is covered by minimality. On the first cube the union bound for selected outsider losses gives the final term in (2).

Order R as x₁,…,xᵣ so that every x_j with j≥3 wins on the prefix through j. To do so repeatedly remove any winner from the remaining set while at least three remain, and place the removals in reverse order after the first two. For j≤r, set P_j={x₁,…,x_(j−1)}. When projecting successively along this order with the previous labels present, both branches at x_j have smaller dimension than H. The negative branch supplies at least its normalized target 1. The positive projection can lose at most 2^(n−1)u_(x_j)(P_j) of its projected outputs when lifting back with x_j present on the output, where n is the current number of remaining labels. Indeed each lost trace needs a distinct input discarding x_j. Thus each step bounds the normalized count below by half of 1 plus half the next normalized count, less 2u_(x_j)(P_j). Iterate to obtain

    A(H) ≥ 1 + 2^(−r)(A(K)−1) − 2 ∑_{j=1}^r 2^(1−j)u_(x_j)(P_j).

All terms from j=3 onwards vanish by the choice of order. Combining with (2), using A(H)<1 and u_i(P)≤u_i, gives

    1/4 < ∑_{i outside T∪R} u_i(T∪R) + 2^(r+3)(u_(x₁)+u_(x₂)/2),  (3)

omitting the second seed term for r=1 and both for r=0.

Suppose T∪R meets S_s in at most three labels, where s=28+6r. Choose T to contain all those labels. If all labels of S_s outside T∪R survive on addition, the first sum on the right of (3) is at most B(s). The last term is at most c_r b(s+1), where c₁=16, c_r=12·2^r for r≥2. For 1≤r≤6 the exact checks give

    B(s)+c_r b(s+1) < 0.23 < 1/4.

For r≥7 use G and g instead. At r=7 we get G(70)+1536g(71)<0.24<1/4. For larger r the terms decrease, since 2ρ^6<1 and 2(j+6)2^(−6)<j for j≥1. This proves the second bullet.

For a good quadruple take any one of its labels as R. The first sum in (3) is zero and hence u_(x₁)>1/64. Since b(35)<1/64, every such label belongs to S_34.

## A conditional projection estimate

For an arbitrary proper A ⊊ V containing T and a fair Z ⊆ V ∖ A define

    K_Z(X)=H(X ∪ Z) ∩ A        (X ⊆ A).

Then

    Pr[T good in K_Z] < 128 ∑_{i outside A} u_i.                     (4)

Indeed every A(K_Z) is at least 1 by minimality, where here the normalization is 2^(|A|−2). Use one z failing to survive on addition to {v,e,q}, possible because that triple is not good. On {v,e,z} one of v,e wins. For the other take any winning triple avoiding q. Their union U has |U|≤5. If T is good and U ∖ A ⊆ Z, the extra-cube argument with v,q,e gives at least 1+2^(−|U∩A|−1). Goodness of T and inclusion of U ∖ A in Z are increasing events. Positive correlation makes their joint probability at least Pr[T good] · 2^(−|U∖A|). Thus the mean normalized count is at least 1+2^(−6)Pr[T good]. To add counts over Z it is enough to discard inputs losing a selected outside label, after which Z itself is visible. The normalized cost is at most 4 times the fair probability of any such loss, at most 2∑_{i outside A}u_i. This proves (4) since A(H)<1.

The next question is whether an obstruction carried by a bounded set of labels can persist under all enlargements without a uniform surplus. A map on those labels may already have many outputs. None of the arguments above assumes the restriction has fewer than its target.

## A smaller obstruction after allowing outside witnesses

Here is a further consequence using [A033, the six-label proof](../research/approaches/A033.md#why-two-directed-triangles-occur). Fix an integer l≥2 and put

    S=S_34,       n=186(l+1)+43,       O=V ∖ S_n.

For l=2 the cutoff defining O is 601. There exists a set R ⊆ S with 7 ≤ |R| ≤ 34 such that, writing D=S ∖ R, both of the following hold.

1. For every i ∈ R and Y ⊆ O with |Y|≤l, i ∉ H(D ∪ Y + i).
2. For every triple T ⊆ R and Y ⊆ O with |Y|≤l(|R|−3), some i ∈ R ∖ T satisfies i ∉ H(D ∪ Y ∪ T + i).

In particular no vertex of R can win on a triple whose other two labels are in D ∪ O. Even giving each of the |R|−3 tested labels its own l outside witnesses cannot make a triple good among R. The intermediate labels S_n ∖ S are left absent throughout.

Start D empty and repeatedly add a label i ∈ S ∖ D when i ∈ H(D ∪ Y + i) for some Y ⊆ O of size at most l. Keep such a witness Y on each step. First stop if just three labels remain or if no further addition is possible.

Here and below the following bound applies for 0≤r≤31(l+1).

    B(34) + 12·2^r g(n+1) ≤ B(34) + 12g(44) < 0.143 < 1/4.         (5)

Indeed g(j+6) ≤ g(j)/2 and n=6·31(l+1)+43. We will also use B(34)<11/128 and 3g(44)<1/64.

Suppose the second assertion fails for the resulting R, with witnesses T,Y. This includes the case |R|=3. Force the set F formed by D, all the outside witnesses recorded during its construction, and Y. Then

    r=|F| ≤ |D| + l|D| + l(|R|−3) ≤ 31(l+1).

Order the outside members of F first by peeling winners backwards as in (3), then the members of D in their original order. Every member of D is guaranteed to survive when added after the earlier ones. Thus only the first two outside labels can incur a cost in the proof of (3). Keep the conditional u_i(P_j)=0 for any member of D among the first two positions. If D is nonempty then its first step requires an outside set, since winning on a singleton would give the full bound by splitting at that label. If there are fewer than two outside labels only the actual outside positions incur cost. Every tested member of S outside F ∪ T survives by the supposed failure of assertion 2. The right side of (3), with F in place of its removed set, is therefore at most the left side of (5). This contradiction proves assertion 2. Hence the procedure terminated by exhaustion, proving assertion 1.

In particular R has no good triple for the restriction X ↦ H(X) on inputs inside R. The argument of A033 shows that |R|≥6. If |R|=6 choose one winner from each triple there. Their union map is dominated by the restriction, so it too has no good triple. A033 gives nineteen disjoint intervals on this restriction. Force the set F consisting of D with its recorded outside witnesses as before. For K(X)=H(X ∪ F) ∖ F, every projection onto R obtained by fixing the other bits arbitrarily still has these nineteen disjoint intervals. Indeed its outputs on those inputs contain the original lower endpoints and are contained in the same upper endpoints. To add these counts across the assignments of the other bits discard inputs losing any selected bit outside R ∪ F. Since R ∪ F contains S, the normalized error is at most 2B(34), by monotonicity under forcing F. Thus

    A(K) ≥ 19/16 − 2B(34) > 1+1/64.

With r=|F| the same ordering and split estimate as before gives

    A(H) ≥ 1 + 2^(−r)/64 − 3g(n+1) > 1

by the dyadic estimate at (5) and 3g(44)<1/64. This excludes |R|=6 and proves the assertion.

This does not imply that R is closed under all projections. In particular the labels of S_n ∖ S may be needed to activate some members of R. At l=2 the residual labels force a tournament on O whenever any one of them is present, since a triple with that label and two members of O must retain at least one of the latter. The tournament can depend on which member of R was selected.

## Checks

Run `python3 -B results/omission_rank_core.py` and `python3 -B results/palettes_six.py` with assertions enabled and Python 3.11 or later. [Code](../results/omission_rank_core.py) · [Output](../results/omission_rank_core.txt) · [Six-label check](../results/palettes_six.py). The former checks the cutoffs using rational arithmetic and the clique bound on all simple graphs through six vertices. The latter checks the classification and the interval separation used to exclude six. Neither uses a solver, seed or timeout.

An initial decimal estimate of 0.239 at r=7 was too small. The exact test caught the error and verifies 0.24, still below the required 1/4. A proposed shorter proof for the extras found four distinguishable patterns on five labels, or eight on six. It omitted the two losses still possible in the remaining projection, so would be too small by a factor of four. The restricted count in the proof above avoids that step.
