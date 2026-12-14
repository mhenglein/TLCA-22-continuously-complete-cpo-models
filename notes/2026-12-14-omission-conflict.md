# The cost of preserving two conflicting witnesses

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary arguments

## Why use two witnesses?

Let H be an increasing contraction of subsets of a set V of m labels, with |X ∖ H(X)| ≤ d. Write k=m−d. We want at least 2^k distinct outputs. For the projection argument allow arbitrary behavior on small inputs subject to these assumptions. In particular we do not reset after projecting.

Write X+i for adjoining i, X−i for removing it. Call P good if i ∈ H(P+i) for every i outside P. Then H(P ∪ Z) for Z ⊆ V ∖ P has trace exactly Z off P. A good d-set thus suffices. At a first failure even a good (d+1)-set T suffices by [C020](../research/claims/C020.md). Take v ∈ H(T). The cube above T gives 2^(k−1) outputs containing v. A further 2^(k−1) avoid v by the preceding rank applied after deleting v.

Here is a way to get **extra** outputs even when a larger map develops a good d-set. For a d-set P write

    B(P) = {j outside P | H(P+j) meets P}.

Say P has a conflict at j if j ∈ B(P) and j ∈ H(T) for a set T disjoint from P with |T| ≤ d+1. If every d-set has a conflict write H ∈ D. This condition is preserved by enlarging the outputs. It only looks at inputs of size at most d+1.

If P has no conflict then |B(P)| ≤ d. Otherwise any d+1 members of B(P) supply a winner disjoint from P. Every i outside P ∪ B(P) wins on P+i. Thus P ∪ B(P) is good. If |B(P)|=d, every i outside this union must also win on B(P)+i, since a winner in B(P) gives a conflict. Choose z ∈ H(P ∪ B(P)) for d≥1. Then (P ∪ B(P))−z is good, since it contains one whole side, and z wins on adjoining it. Hence for d≥1 failure of D gives a good set of size at most 2d−1. In particular a first failure at d=2 must be in D.

If H ∈ D and P is good of size d, choose conflict witnesses j,T and p ∈ H(P+j) ∩ P. All outputs on the cube above P that contain j contain p. On the cube above T avoiding all of P, every output contains j and misses p. Project away P ∪ T on the latter cube. This is again an increasing contraction losing at most d, so [C031](../research/claims/C031.md) gives at least 2^(m−2d−1−2.499d) extra outputs. Thus

    |im H| / 2^k ≥ 1 + 2^(−3.5d−1).

This applies to every larger map with a good d-set, using the same conflict. With the full lower bound at smaller dimensions the extra fraction is at least 2^(−2d−1), using the trivial one output if necessary.

## Projections

Write H⁰_x(S)=H(S) and H¹_x(S)=H(S+x)−x on the ground set V−x. Both still have loss at most d. For m≥2d+2, H ∈ D implies H¹_x ∈ D for **every** x. For each remaining d-set P reuse any conflict at j≠x with T−x. If the conflict is at x, a member of P survives on P+x, hence in H¹_x(P). Choose d+1 labels outside P+x. Any surviving member of these in the new map gives a conflict.

The negative projection can lose conflicts. We next bound the number of destructive deletions at d=2 and give estimates for the exceptional configurations. We give constants for clarity, with no attempt at optimization.

## A label never winning on triples

Suppose d=2, m≥6 and H ∈ D. If some t belongs to H(T) for no triple T, then

    |im H| / 2^(m−2) ≥ 1 + 2^(−34).                                  (1)

Indeed K=H¹_t on n=m−1 vertices is nonempty on every pair, so loses at most one. Choose one winner of each pair, drawing an arc from the winner to the loser. For each vertex v in K, the conflict for {t,v} gives a pair {v,j} with v ∈ K({v,j}) and a set of size at most three avoiding v on which j wins. Here we have used that t cannot win on {t,v,j}. The latter witness may have size three even though K has loss one.

If the tournament has a sink v then {v} is good for K. Use the preceding two-cube count directly. The cubes above {v} and the witness for j avoiding v yield 2^(n−1) and at least 2^(n−4−2.499) disjoint values respectively. This proves (1) in this case, since every output of K is a projection of an output of H.

A finite tournament has a last strongly connected component, which every vertex outside beats in all its matches with that component. Indeed arcs between distinct components all run the same way and the resulting tournament has no cycle. If the last component is a triangle, fix any set Z outside it. On adding a nonempty part of the triangle, all of Z survives. If each of the three singleton additions survives, all seven nonempty traces occur. Otherwise the empty trace occurs, the three pairs give distinct nonempty traces since their winners are cyclic, and the whole triangle survives. This gives at least five traces for each Z, proving (1).

It remains to consider a last component of size at least four. Say a two-colouring is successful when every vertex beats one of the other colour. Each colour class is then good for the chosen tournament. In a complementary pair of subsets at least one side is tournament-good, and K is injective on the tournament-good sets by [C016](../research/claims/C016.pdf#page=1). If a proportion p of the fair two-colourings succeeds, at least (1+p)2^(n−1) outputs result. We show p ≥ 2^(−34).

Call vertices beating at most eight others low. If at most three are low, choose one outgoing neighbour for each of them so that these arcs have no cycle. The only possible cycle would be a triangle, and an arc could then be redirected outside, since the tournament has no last triangle. These at most three edges form a forest, so the probability that each is bichromatic is at least 1/8. The number of vertices beating r others is at most 2r+1, by counting internal pairs. The probability that any other vertex fails is at most

    ∑_{r≥9} (2r+1)2^(−r) = 21/256 < 1/8 − 2^(−34).

Suppose instead there are at least four low vertices. Some low v is beaten by two low vertices by averaging. There is a successful colouring separating v from one of these, as follows.

Every vertex v of the last component belongs to a directed four-cycle. Within that component put O for those v beats and I for those beating v. Both are nonempty and some o ∈ O beats some i ∈ I by strong connectivity. Without a directed four-cycle through v, each such o must beat the rest of O, and each such i must lose to the rest of I. Thus there is a unique such edge. No arc leaves O−o or enters I−i inside the component. This forces O and I to be singletons, a contradiction.

Take a directed four-cycle there, through v if v belongs to the component, and colour it alternately. If v is outside, give v either colour since it beats the whole cycle. Of the two low vertices beating v, at least one can have the other colour. When v is on the cycle only one other cycle vertex has its colour. When v is outside, both its beaters are also outside. Choose such a low w, colouring it opposite v if necessary. Extend by repeatedly colouring an uncoloured vertex opposite a coloured vertex it beats. Every vertex can reach the cycle, so the procedure terminates with a successful colouring.

Freeze the colours of v,w and everyone beaten by at least one of them. Also freeze one witness of success for each of the latter. This fixes at most 2+16+16 vertices. All other vertices beat both v and w. Every extension succeeds, giving the claimed probability and completing (1).

## Deleting a label at loss two

Assume d=2, m≥6 and H ∈ D. Suppose every label wins on some triple. For each j let L_j be its link, the pairs A avoiding j with j ∈ H(A+j). Write D_r for the labels whose link can be hit by at most r vertices and call vertices outside D₂ strong. If s=|D_r| and s>r+1 then

    binom(s,3) ≤ s [binom(s−1,2) − binom(s−1−r,2)].

Every triple in D_r needs a winner. For each possible winner only the pairs meeting its hitting set can contribute. This gives |D₂| ≤ 12 and |D₃| ≤ 17.

**Dichotomy.** Either H has a good triple with a strong winner, or at most 778 labels x have H⁰_x outside D.

Take any destructive x, with P a pair lacking conflict after deleting x. If a conflict at some j≠x existed before, L_j has an edge avoiding P. Every such edge must contain x, so P+x is a hitting set. Here a witness on fewer than three labels can always be enlarged to a triple outside P. Some inclusion-minimal hitting set of size at most three contains x. In particular j ∈ D₃. For a fixed j at most 14 vertices occur in these minimal sets. Branch on an unhit edge, adding one endpoint, for at most three steps. Every such minimal hitting set is reached and at most 2+4+8 labels occur on the tree. This accounts for at most 17·14=238 destructive labels.

Otherwise x is the unique label giving a conflict at P. If w ∈ B(P)−x then P hits L_w and w ∈ D₂. Choose in advance one edge in L_w for each w ∈ D₂. The pair P contains one of these at most 24 endpoints. In the remaining case B(P)={x}, so P+x is good and a member of P wins there. In the absence of a good triple with a strong winner, P contains a member of D₂.

For a fixed label a consider the pairs {a,b} with a unique conflicting label. At most 12 choices of b are in D₂. Among the strong choices there are at most three. Indeed for two such choices b,c a winner on {a,b,c} belongs to {a,b} or {a,c}. In the former case c has a link edge disjoint from {a,b}, so c must be its unique conflicting label. In the latter case b must be the unique one at {a,c}. With h strong choices this requires binom(h,2) ≤ h. This proves the bound of 15 choices per a.

Each such pair accounts for only one x. Thus the bound is 238+(24+12)·15=778. When there is **no good triple** the case B(P)={x} cannot occur, giving the smaller bound 238+24·15=598.

## A surplus or a two-sided recursion

For m≥6 write a₂(m) for the unrestricted minimum of the normalized count |im H|/2^(m−2) and c(m) for the minimum subject to H ∈ D at d=2. These minima exist, since the identity belongs to D in these dimensions.

Suppose there is a good triple T with strong winner v. Put P=T−v, take a conflict at j for P and let p ∈ P survive on P+j. The cube above T gives 2^(m−3) outputs containing v, all of which, if they contain j, also contain p. There is a set U of size at most six avoiding p with both v and j surviving, by taking the union of the conflict witness and a winning triple for v avoiding p. This works also for j=v. Varying all inputs above U avoiding p gives at least 2^(m−7−4.998) extra outputs by C031, projecting away U+p. The negative projection at v supplies at least a₂(m−1)2^(m−3) more. Hence

    |im H| / 2^(m−2) ≥ (1+a₂(m−1))/2 + 2^(−10).

For m>780 the [density estimates](2026-12-14-omission-density.md) now give

    c(m) ≥ min { 1 + 2^(−34),
                  (1+a₂(m−1))/2 + 2^(−10),
                  c(m−1) − 2 b₂(m−778) }.

Indeed if neither of the surplus cases applies, at least m−778 labels preserve D on both projections. Among them there is one with u_i ≤ b₂(m−778). Apply the one-coordinate count to these projections. If no good triple exists and each label wins on some triple, the error term can use m−598 instead (for m>600).

This is a conditional route to a finite test. For instance if n≥781, all unrestricted bounds through n held and

    min {c(n)−1, 2^(−34)} > 2 ∑_{m>n} b₂(m−778),

then the unrestricted bound at d=2 would hold at every size. At a first failure the map belongs to D. Up to and including that size the displayed recurrence keeps c strictly above one. The tail on the right is effectively bounded by the estimate at n−778 in the density note. The premises have not been established. In particular mere strict inequality c(n)>1 would only guarantee a gap of 2^(2−n) by integrality, too small for this argument. There is no unconditional finite cutoff here.

**Open step.** Can one show that a map at loss two with all these conflicts has a uniform surplus, or at least enough surplus at one size to use the tail? The full omission and model questions remain open.

## Direct checks and a separate obstruction

[The controls](../results/omission_rank_conflict.py) test every tournament on six labels. They find the smallest nonempty part with no outgoing edge and check all colourings when this part has size at least four. The minimum is eight successful colourings out of 64. When it is a triangle the test counts the outputs of the pair-winner map on inputs meeting the triangle. Run `python3 results/omission_rank_conflict.py` with Python 3.11 or later and assertions enabled. [Exact output](../results/omission_rank_conflict.txt). No solver, seed or cutoff is used.

One can ask for a fixed label to have sufficiently many occurrences on the strength of **two disjoint winning pairs**. Even when these are exactly the largest empty inputs of the positive projection, this is false. On six labels with bits 1,2,4,8,16,32 define K to be empty through size one and at the two pairs with masks 12 and 18. Elsewhere delete bit 1, keeping everything else. On adjoining a seventh label v, apply K to the old part and retain v if selected with at least one of these pairs. Reset to empty on inputs of size at most two. The map increases and loses at most two labels. When v is selected but lost the old part either has size at most one or loses at most one. On the v-containing inputs its projection after deleting v is exactly K.

Of the 32 old outputs, 14 contain one of the pairs. All of these occur together with v by adding bit 1 to the old input if necessary. The two pairs alone give the one additional trace ∅ with v. Thus v occurs in 15 outputs against a target of 16. The total including ∅ is 47 and other labels occur up to 26 times. Requiring one prescribed pair alone was already insufficient in the [graph example](2026-12-14-omission-activation.md#verification-and-a-limitation-of-the-induction). These failures concern stronger tests. They give no counterexample to the existential omission estimate.
