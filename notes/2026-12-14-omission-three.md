# Three losses with disjoint empty triples or at most two empty triples

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

Let H be increasing on subsets of m≥3 labels with H(X)⊆X and |X∖H(X)|≤3. An input is **empty** if its output is empty. A label survives if it belongs to the output. Let E be the family of empty triples, and Uⱼ the inputs containing an empty j-set. A packing consists of pairwise disjoint intervals [H(X),X] at the specified inputs. Throughout, maps are increasing contractions on all subsets, and loss is the number of input labels missing from the output.

**Theorem.** Suppose E is nonempty and either its triples are pairwise disjoint or |E|≤2. We have the following alternatives.

* U₃ packs at least 2^(m−3) intervals, or
* U₂ packs at least 2^(m−2) intervals.

If E is empty the unrestricted second count follows from loss two, since any set of lost labels is empty. No reset of the small inputs is assumed. The first alternative is sharp for deletion of a fixed triple. In a matching of witnessed triples, defined below, the second alternative always holds. The [application to actual omissions](#consequences-for-the-actual-omissions) gives a test on large inputs alone, so it also works when all smaller outputs have been reset to empty.

In particular at a first failure by dimension of the unrestricted 2^(m−3) bound for loss three each x must be the sole survivor on at least three four-sets. The triples left after removing x from these four-sets cannot be pairwise disjoint. Indeed they are precisely the empty triples of the positive projection at x. Its first alternative forces x on lifting and combines with the negative branch by minimality. Its second alternative or its loss-two bound suffices alone. This applies to interval packing, to point covers including fractional ones, or to the size of the image. On the negative branch use only the corresponding bound in smaller dimensions. A point covering a positive interval with x forced must contain x. Dimension three itself is immediate.

### Road map

An empty triple P gives the first alternative if every outsider survives on addition to P. Otherwise this gives three internal matches played with a common extra label, provided no second triple shares a pair with P. We use those matches to prove the larger alternative. First remove irrelevant exterior labels. Then split on two private labels of a triple. Three elementary-looking requirements on pairs in the projected maps are needed for these steps. The last part proves those requirements, including the exceptional configurations where one pair cannot be used. The cases of two overlapping triples also need short lists of inputs. The argument makes no assumption on how many labels there are outside the triples.

## Conventions and prior results

Write x+y for a pair, S+x for adjoining a label, and Fₓ(S)=F(S+x)−x for positive projection. This and the negative restriction omitting x preserve the loss bound. Projected intervals lift to disjoint intervals whenever they were disjoint before lifting. The two branches separate if x survives on every positive input. More generally we may add packings for different fixed traces if every selected label of each trace survives. A projected empty set is empty before projection, by monotonicity. In a loss-d map, a projected empty d-set forces all the adjoined labels.

A quarter or half means the indicated fraction of the cube currently under discussion. A graph D on the labels imposes the requirement of containing an edge, called its guard. An edge or input qualifies if it meets the current requirement. A vertex is covered if incident to an edge. To extend a singleton to a qualifying pair, if a proposed second label coincides with the first and the singleton already qualifies, use any other label.

On each nonempty pair choose one survivor, saying it beats the other. A bad empty pair is one whose endpoints beat nobody in common. We use the [loss-two selector](2026-12-14-omission-upward.md#an-upward-selector-in-the-second-case) in its [interval form](2026-12-14-omission-tree.md#an-arbitrary-upward-family), on at least two labels.

* A bad pair gives a quarter packing at inputs containing an empty pair.
* Otherwise there is an upward selector packing a half. Each selector input contains an empty pair or is good, meaning every outsider beats one of its members. Thus if winners prefer singleton survivors and there is an empty singleton, each selector input meets the empty singletons.
* Every upward family packs at least a quarter of its size, using inputs of size at least two. Two upward families have intersection density at least the product of their densities by positive correlation.

We also use the [tournament half packing](2026-12-14-omission-tree.md#a-tournament-decides-the-two-requirements) with nonempty inputs, needing only survival of pair winners. In a tournament a selection has at most one member beating nobody in that selection, called its sink if present. With a fixed exterior trace forming a tournament and all pairs from its sink to a core nonempty, let M be the sink's core victims, or the full core if there is no sink. Meeting M forces the entire trace. All core labels outside M survive on their projected singletons. We call M the mask.

## The loss-two guard rules used below

Their proofs are given after the loss-three argument. All maps in these rules lose at most two. The first two rules assume a nonempty graph D containing all empty pairs.

**A.** If D covers every empty singleton, the guard packs a quarter.

**B.** The same holds if every uncovered empty singleton beats a fixed covered label.

**C.** Suppose D contains all empty pairs except one omitted empty pair R={u,v}. In any of the following cases the guard packs a quarter or the inputs meeting the empty singletons pack a half. The quarter always holds if D covers all empty singletons.

1. u and v both beat y.
2. v+y belongs to D, v survives on R+y, and either u beats y or u+y belongs to D.
3. There are at most five labels, v+y belongs to D, and u beats y.

In rule C the graph may be empty in case 1. These conditions require only the indicated surviving labels and edges. Unspecified orientations may be chosen afresh.

## Restricting to a core

We first record a trace argument. Let K on W have an empty triple. Suppose F≥K pointwise on W and F loses at most three. Choose a nonempty M⊆W. All labels outside M survive on their F-singletons except possibly u, which in that event survives with a fixed y∈M. If F has an empty triple, assume the U₂ quarter already holds for F. Then F packs a quarter at inputs meeting M and containing a K-empty pair.

Indeed every F-empty pair meets M and is K-empty. Thus assume F loses at most two, prefer singleton survivors and choose u→y if there is an exception and y is an empty singleton. A bad pair suffices. Otherwise let S be the selector. If S always meets M, intersect it by positive correlation with the family U requiring two members of any fixed K-empty triple. This family has density one half. With no exception outside M, the selector must meet M unless all singletons survive. In that case all inputs reveal themselves, so intersect U directly with the requirement of meeting M.

Suppose now an exceptional u exists and a selector input misses M. It must be good. Every empty singleton in M therefore beats u since it cannot beat a singleton survivor. In particular y survives alone. With u fixed present all other labels are visible. For |M|=1 instead fix y and vary the rest, restricting to U.

For |M|≥2 take every input with u present meeting M and U. Write N=2^|W|. By positive correlation conditional on u, these number at least N(1−2^(−|M|))/4. If some K-empty triple contains u, using it gives at least (N/2)(3/4)²>N/4. Otherwise supplement with inputs in U having u absent and y present. These separate from the first group by y when it was absent and otherwise by u. For |M|=2 fix both members of M present. All remaining labels are visible and at least half the choices qualify, giving N/16. For |M|≥3 the shortfall is at most N/32. The supplement has at least N/8 inputs since the triple avoids u. The loss-two upward bound on the remaining |W|−2≥2 coordinates gives N/32.

**Core reduction.** For E nonempty, choose C containing all empty triples. To prove the U₂ quarter for H, it suffices to prove it for every map on C of loss at most three dominating H there with at least one empty triple. The new empty triples necessarily form a nonempty subfamily of E. In particular specified wins persist, but failures to survive need not persist.

Induct on the number of exterior labels for every such dominating map K on an intermediate universe. Suppose an exterior x forms an empty pair with p. Omitting x retains all empty triples, so induction applies. On L=Kₓ require that S+x contain an empty pair and retain x. Every L-empty pair qualifies, since x belongs to no empty triple. If L retains an empty triple use induction, so assume it loses at most two. If x survives on x+z, then p+z qualifies and each L-empty singleton i extends via p when x survives on x+i, or via z otherwise. Use A on the graph of qualifying pairs. If x survives on no pair, a bad L-pair suffices, and otherwise use the selector preferring singleton survivors. Since p is an empty singleton, every selector input contains an empty singleton i. Then x+i is K-empty. The selector alone gives the entire target without needing x forced.

Hence all pairs touching the exterior are nonempty. Let L be the exterior labels beating nobody in C and fix any trace on the other exterior labels. If L is nonempty and either there is no sink or the sink beats some member of L, use the nonempty tournament half on L, meeting the sink's victims if needed. To do this vary all beaters of the sink freely and take the tournament half on its victims. This forces the trace and reveals all selected core labels via L. Take every core choice meeting two members of a fixed K-empty triple, giving a quarter together.

Otherwise vary any labels of L freely, as they beat the sink if L is nonempty. The resulting exterior trace has the original sink or none, with a nonempty core mask M. Apply the trace argument on C, with no exceptional singleton, to K restricted to C and the projection with this trace. The core hypothesis applies when an empty triple persists. This proves the reduction.

## One triple and the first split

An empty triple P is witnessed at y outside it if every pair of P has a member surviving on adjoining y. Orient those three pairs by the surviving members. If P is the only empty triple, a witness gives the U₂ quarter. Even two distinct such winners on two distinct pairs at y suffice.

Use the core P+y. In the cyclic case take the three pairs extended by y and the full core. They separate by the chosen winners. For two arrows to a sink p write P={p,i,j}. Take p+i+y, p+j+y and the full core, distinguished by i,j. As fourth input take p+y if empty, i+j+y if p survives there, or P if y survives there. This uses only the two sink arrows. Finally if the two arrows form a path i→j→k and the third pair allows no internal winner, y survives on i+k+y. Take i+k with y optional, j+k+y and the full core. These four separate by y,j,i. If the third pair allows an internal winner, use its tournament instead.

Consider a witnessed triple P={p,u,v} at y with p in no other empty triple. Suppose the negative branch omitting p already has the U₂ quarter. Write K=Hₚ and R={u,v}. Let D consist of the pairs S such that S+p contains an H-empty pair and p survives there. Every K-empty pair except R qualifies. Thus a D quarter in K suffices. If K loses at most two, rule C applies as follows.

* For a sink p, both u and v beat y in K.
* For u→p→v→u, or p beating both with v beating u, the pair v+y belongs to D and v survives in K on R+y. Moreover u beats y or u+y belongs to D respectively.
* For u→p→v with u beating v, again u beats y in K and v+y belongs to D. This case is available when K has at most five labels.

If p survives on any pair p+z, each K-empty singleton i is D-covered, by adding a member of R if p survives on p+i, or adding z otherwise. If p survives on no pair, every K-empty singleton i gives an H-empty pair p+i. Thus the half alternative alone suffices.

## Ordered removal

Suppose E is nonempty, all its triples have designated witnesses, and the triples can be ordered so that each but the last has two private members, meaning they occur neither in later triples nor as witnesses for later triples. Then U₂ packs a quarter. This condition passes to subfamilies with the designated witnesses.

Induct on the number of triples, using the preceding single-triple result. Name the first P={p,u,v} with p,v private. In a transitive tournament choose the sink as p if private, and otherwise name the top p and the middle v. On a cycle name the two private members so that u→p→v→u. Thus the last, dimension-restricted case of the first split is unnecessary. Deletion of p leaves the other triples with their witnesses, so gives the negative quarter. If K=Hₚ retains no empty triple the first split finishes the proof.

Otherwise split K at v. Without v the quarter follows by induction since R disappears and all remaining empty pairs belong to D. For L=Kᵥ let G be the graph of pairs S such that S+v contains a D edge and retains v. Every L-empty pair qualifies, since v belongs to no K-empty triple. If L retains any empty triple, induction applies, so suppose L loses at most two.

When p was a sink, both v,u beat y in K. If v has a D neighbor z, then z+y qualifies for G. An L-empty singleton i extends via z if v survives on v+i, via y if v+i is empty and different from R. The only possible exception u beats y. Use A or B. If v is D-isolated set M equal to its victims on the other labels, including y. Every crossing pair other than R is nonempty since every other K-empty pair belongs to D. Thus outside M all labels except u survive alone in L, and u survives with y. Apply the trace argument on the labels other than v to the restriction of K and the projection L. Meeting M forces v and the required K-empty pair lies in D.

In the other two orientations v+y belongs to D and v survives on R+y. Thus G contains u+y. If v survives on a pair v+z, each L-empty singleton extends via y if v survives on v+i, via z if v+i is empty and different from R, and via y if i=u. Use A.

If v never survives on a pair, use B when every G-isolated empty singleton beats u. Otherwise choose such an isolated i not beating u. Prefer singleton survivors and preserve i's loss against u. A bad pair gives the positive quarter on empty pairs. Otherwise every selector input contains an L-empty singleton j other than u. Indeed an input consisting of singleton survivors and possibly u cannot contain an empty pair and i beats none of its labels. Then v+j is K-empty and in D. This selector alone gives the quarter on K without requiring v to survive. This finishes the ordered proof.

For a matching of h remaining triples, the h witnesses use at most h labels in their union. Some triple has at most one of those labels, hence two private members. Iterating supplies the order for arbitrary h.

## Applying the theorem to the patterns of empty triples

If every outsider t survives on P+t for some empty triple P, fix P and vary the outsiders for the U₃ bound. Otherwise choose a failing outsider for each triple. When no other empty triple shares two members with P, its chosen outsider is a witness. Indeed every pair of P extended by this outsider is nonempty in output but cannot retain the outsider. This finishes the matching case.

For two triples with one common label, if one witness is exterior to both, remove the other triple first using its two exclusive members. Otherwise write P={a,x,p}, Q={a,y,q} with witnesses y,x respectively. The label a survives on a+x+y since the triple is nonempty and both x,y fail there. Use this win for both tournaments. Reduce to the five-label core. Either single surviving triple is witnessed.

When both remain empty apply the first split at p. If K retains Q then it lives on Q+x and Q is still witnessed at x, with a beating y. Use the four-label single-triple construction there. Its inputs all contain a pair of Q except possibly the extra empty pair x+s for a tournament sink s. But s≠a since a beats y. Thus even this extra pair belongs to D, whose only missed empty pair is a+x. This finishes the case.

### Two triples sharing a pair

Write P={a,b,p}, Q={a,b,q}. If both are witnessed at exterior labels, possibly the same one, use the core consisting of their union and the witnesses. Either surviving single triple is witnessed. If both remain, at least one of the projections at p,q loses at most two. Otherwise H(P∪Q) would have to equal both {p} and {q}. Apply the first split at such a label, since the projected size is at most five and deletion leaves one witnessed triple.

If a,b survive respectively on a+p+q and b+p+q, use the four-label core of the two triples. Both singleton subfamilies have two arrows to a sink. When both triples remain, fix p,q and vary a,b. If p+q is nonempty replace that one input by P or Q omitting a survivor of p+q, forced in the other three. This applies in particular when both failures are internal.

In the remaining case interchange P,Q if needed so that q fails on P+q and y is an exterior witness for Q. On a+p+q and b+p+q choose respectively a member of a,p and a member of b,p. Name a,b so that a survives on a+b+y. Reduce to this five-label core. The following short lists use bit values

    a=1, b=2, p=4, q=8, y=16.

In all lists here and below an input is the sum of its label bits. To check a list, verify the guard and compare any two inputs. One contains a specified winning subset whose winner is absent in the other, or conversely. Extra survivors only shrink the intervals.

If Q alone remains, use its witness. Suppose P alone remains. Unless the two-distinct-wins result applies at q, the chosen winner on 13 and 14 is p and 11 retains only q. Similarly unless it applies at y, the only winner on 22 is y. Thus 10 and 18 can retain only q and y respectively.

If both 10,18 are nonempty use 7,11,15,22,23,27,30,31. Otherwise 26 contains an empty pair. If 26 retains q or y use 7,15,23,26,27,30,31 and add 22 for q or 11 for y. If neither survives, 26 retains b alone, so 24 is empty. Choose a winner on 25 and use the corresponding eight inputs.

    a    14 24 25 26 27 29 30 31
    q     5 23 25 26 27 29 30 31
    y     5 15 25 26 27 29 30 31

Finally let both P,Q remain empty. If 22 retains b or p, omitting q leaves a witnessed or two-distinct-wins triple P, using y and the win on 19. The projection at q loses at most two since 15 retains some member other than q by the choices on 13,14. Use the first split at q with Q and y. Hence assume y survives on 22.

The choices on 13,14, apart from the already treated a,b, have types A=(a,p), B=(p,b), C=(p,p). On 25 choose a or q and on 26 choose b or q, preferring q whenever possible. The guard includes 3,5,6,9,10. The following lists use these choices, a on 19 and y on 22. A star allows either choice.

    case   25 26    masks
      A     * q     14 15 22 23 26 27 30 31
      A     q b     14 15 23 25 26 27 30 31
      B     a q     10 13 15 22 23 27 30 31
      B     q b      5 15 23 25 26 27 29 31
      B     q q     10 15 22 23 27 29 30 31
      C     * q      3 15 22 23 26 27 30 31
      C     q b      5 23 25 26 27 29 30 31

It remains that 25 retains a and 26 retains b. Assume q survives on neither input as otherwise the preceding table applies. Hence 24 is empty or retains y. In the former case add 24 to the pair guard. When needed choose a winner on 28, which has nonempty output.

    case   24 28    masks
      A     0 *     14 15 24 25 26 27 30 31
      A     y *     11 14 15 26 27 29 30 31
      B     0 p     24 25 26 27 28 29 30 31
      B     0 q     15 22 25 27 28 29 30 31
      B     0 y     13 15 25 27 28 29 30 31
      B     y *     11 13 15 25 27 29 30 31
      C     0 *     14 24 25 26 27 29 30 31
      C     y *     11 15 25 26 27 29 30 31

This completes all cases of the theorem subject to the guard rules.

## Proof of the loss-two guard rules

Write F for the loss-two map on n≥2 labels. Write Dₓ for the graph of pairs S such that S+x contains a D edge and retains x.

### A and B

When no empty pair is bad and D has no isolated labels or just one isolated singleton survivor, intersect the selector S with the guard G. This suffices if G has density at least half. Otherwise D is a star or two disjoint edges. Indeed three edges with no common endpoint cover at least half the cube. For two intersecting edges condition on their shared endpoint, getting at least 3/4 with it and at least 1/4 without by the third edge. Three disjoint edges also suffice.

In either exceptional shape |G|=2^(n−1)−2^t with t the number of isolates. Positive correlation gives |S∩G|≥2^(n−2)−2^(t−1), enough by rounding for t=0. For t=1 the only possible shortfall requires independence and selector density exactly half. Upward families depending on a common coordinate have strictly positive covariance by conditioning on it, since the two slice means strictly increase for both families and within-slice covariances are nonnegative. Thus S depends only on the isolate, requiring its presence. As it survives alone, any guard edge omitting it supplies an extra disjoint interval.

For A split off isolates, which survive alone and preserve the hypotheses on both branches. A bad pair gives the quarter on empty pairs, and otherwise the rounding argument applies.

For B fix any trace on the isolated vertices. Project to the covered ones and keep D edges forcing the trace. An edge through the common victim qualifies. All projected empty pairs qualify by the loss bound. Any projected empty singleton is beaten by every selected isolate because the crossing pairs are nonempty. Hence every incident D edge qualifies. Apply A and sum.

### Rule C, case 1 with coverage

Suppose u,v beat y and D covers the empty singletons. Split off all isolates except possibly y. They survive alone and preserve the hypotheses, using A if R ceases to be empty. If no empty pair is bad use rounding.

Otherwise choose a bad P. Take j∈R−P with partner i∈R. Omitting j leaves P bad with all empty pairs in D. On Fⱼ the graph Dⱼ includes y with a D neighbor of j. All projected empty pairs qualify. Each projected empty singleton t extends via that neighbor if j survives on j+t, or via y if j+t is empty except possibly when t=i. This possible exception beats y. Use A or B and combine the two quarters.

### Rule C, cases 2 and 3 with coverage

We have v+y in D and either v surviving on R+y or u beating y. Delete any D-leaf z outside R+y adjacent to v. If z beats nobody, fix z,v and vary all other labels, which beat z since no other pair at z is empty. Otherwise let z beat t. The negative branch preserves the hypotheses, including coverage since v still has y, so use induction. On the positive branch the graph at z contains v+t and every projected empty pair, including R if still empty since v,z is a guard edge. Every projected empty singleton i extends via v if z survives on z+i and via t otherwise. Use A.

Now split at v. Without v all empty pairs are in D, and u remains covered since R was omitted. The only possible uncovered empty singleton is y. Use A or B if possible. In the remaining case y is such a singleton beating no covered label. Fix v,y and vary the others, since the covered labels beat y while the remaining isolates survive alone.

On L=Fᵥ, all empty pairs are in G=Dᵥ. When v survives on R+y the entire positive argument of ordered removal applies, starting with the edge u+y in G. That argument uses only this survival, v+y in D, the empty-pair hypotheses and A, B.

Otherwise u beats y. If v survives on some v+z then G contains y+z. Every L-empty singleton i extends via y when v survives on v+i, via z if v+i is empty and different from R, and the only possible exception u beats y. Use A or B.

Suppose v never survives on a pair. Prefer singleton survivors in L. A bad L-pair suffices. If every selector input contains an L-empty singleton other than u, then v with that label forms a D edge, giving the whole quarter without forcing v. If a selector input omits all such singletons, it must be good, so every L-empty singleton i other than u beats u. Fix u,v and vary every other label. Each free label is visible, either on its L-singleton or through u. For each subset Z of the free labels that survive on their L-singletons, with y excluded, replace u+v+Z by v+y+Z. Indeed all other ordinary rows qualify, either through y or through some selected L-empty singleton other than u. The replacements separate by their singleton survivors, from ordinary rows containing y by u, and from ordinary rows omitting y by a forced empty-singleton label other than u. This proves coverage in both cases.

### Rule C, cases 2 and 3 without coverage

The proof of case 1 without coverage is independent and given last. We may therefore assume R is bad, preferring singleton survivors except on u→y if prescribed. Write B for the D-covered labels, including v,y. If every exterior label has a victim in B, project to B for any exterior trace, keeping D edges forcing the trace. The exterior is a tournament. An edge through a victim of its trace sink suffices, or any edge if no sink. Every projected empty pair except R qualifies. Every projected empty singleton is beaten by all selected exterior labels except possibly v when u is exterior. Thus its D edges qualify, using v+y for that exception since u beats y. If R remains empty both endpoints are beaten by every selected exterior label, so all prescribed edges at R qualify. Apply the covered result or A.

Otherwise let L be the nonempty set of exterior labels beating nobody in B. Since R is bad, u is exterior and every member of L beats u. Thus u+y cannot be in D and u beats y. Members of L have empty singletons by preference against v. Let W⊆B be u's victims including y. Every member of B outside W+v beats u. Keep B,L,u as core. For each remaining exterior trace use the mask M, taking the whole core instead if its sink survives alone. The mask meets B, and if proper the trace already contains an empty singleton.

**Case 2.** Here v survives on R+y. Write b=2^|B|, ℓ=2^|L|. Obtain bℓ/2 with u absent and as many with u present.

With u absent, if M meets L take the nonempty tournament half on L∩M and vary L−M, which survive alone. Take all B choices, visible through L. If M misses L, vary L freely and require B to meet A=M∩B. At |A|=1 simply fix its member. Otherwise every nonempty L trace allows at least 3b/4 choices. The empty L trace allows b/4 by the nonempty loss-two quarter on A and free singleton survivors in B−A.

If u lies outside M repeat this construction with u present. Otherwise select u, any nonempty part of L and any B choice meeting W. In addition take L empty and fix all of W, varying B−W. All selected labels survive in the first group. In the second, u and the selected members of B−W survive, using R+y for v. That suffices since W is fixed, and the two groups separate by L. With w=|W|≥1 the number is

    (ℓ−1)b(1−2^(−w)) + b·2^(−w) ≥ bℓ/2,

since (ℓ−2)(1/2−2^(−w))≥0. Whenever M is full we have selected u or a member of L, proving the half with the singleton requirement.

**Case 3.** Use bit values u=1,v=2,y=4,z=8 for z∈L. On 5,9,10,12 the winners are 1,8,2,4 respectively.

If L has a second member 16, choose names with 8 beating 16. The following half meets the empty singletons.

    9 11 13 15 17 19 20 21 22 23 25 27 28 29 30 31

If B has a third member r=16 it beats z. When u beats r use the half

    2 9 11 12 13 14 15 23 24 25 26 27 28 29 30 31.

When r beats u it has a guard edge to v or y. Use the corresponding quarter.

    v    7 14 15 18 23 27 30 31
    y    7 14 15 23 28 29 30 31

Finally if B={v,y} and L={z}, the mask meets both u+v and v+y. Each list below meets the mask and the empty singletons. Use also the singleton survivors outside M.

     M
     2       2 3 6 7 10 11 14 15
     3       3 6 7 9 11 13 14 15
     5,7     6 7 9 11 12 13 14 15
     6       6 7 10 11 12 13 14 15
    10,14    8 9 10 11 12 13 14 15
    11       3 7 9 11 12 13 14 15
    13       5 7 9 11 12 13 14 15
    15       2 7 9 11 12 13 14 15

This proves the remaining cases subject to case 1.

### Rule C, case 1 without coverage

Take D exactly the empty pairs other than R. Prefer singleton survivors except for the prescribed wins by R over y. If every empty pair has a common victim and some empty singleton lies outside R, the selector meets an empty singleton throughout. Indeed that outsider cannot beat a singleton survivor. If only the two members of R are empty singletons, then for each choice of the other labels, select R in full when y is absent and allow all three nonempty selections from R when y is present. All other labels survive alone and the chosen members of R are visible when y is present, giving the required half.

So fix a bad P in D and suppose the D quarter fails. We prove the half.

**Deletion and isolation.** Any x outside P+y incident to D and beating some z may be deleted while preserving failure of the quarter. Indeed with p a D neighbor, Dₓ contains p+z. All projected empty pairs qualify except possibly R. For a projected empty singleton i add p if x survives on x+i, or z if x+i belongs to D. The only possible uncovered singleton is the partner of x when x lies in R. Then it beats y, covered by p+y, and R has disappeared. In all cases A, B or covered case 1 gives the positive quarter. Hence failure persists on deletion. In particular each endpoint of R outside P is D-isolated. Otherwise delete it since it beats y, and P would still be bad with all remaining empty pairs eligible.

Write B for the D-covered labels. For each trace Z outside B project onto B, keeping D edges forcing Z. Every projected empty pair qualifies because it forces Z and R is outside B in at least one label. Every projected empty singleton i is beaten by all selected exterior labels whenever its crossing pairs are nonempty. Thus any edge through i qualifies in this situation.

If R is disjoint from P, both endpoints of R lie outside B. Every exterior label beats a member of P since P is bad and the crossing pairs are nonempty. Thus P qualifies on each trace, and A contradicts failure. Hence write P={a,c}, R={a,j}. If j beats c, the same argument works, since P also covers the only possible exceptional singleton a. Thus c beats j. We have four distinct labels a,j,c,y with a→y, j→y, c→j.

Every r in B outside these four beats some label. Otherwise all exterior labels beat r. For traces Z omitting j use the preceding argument with P. When j is selected, an edge at r qualifies. If j beats any D neighbor b of a, the edge a+b covers a if needed, so A applies. If there is no such neighbor, all D neighbors of a beat j. Move a out of B and fix both traces Z and Z+a. The pair a+r is nonempty since j beats r and no D neighbor of a loses to j. So a also beats r. An edge at r still qualifies. No D neighbor of a can now be a projected empty singleton, since j is selected. Every other projected empty singleton still has an edge and is beaten by all selected exterior labels. Again use A. This contradicts failure on summing over the traces.

**Local consequences.** Keep a,j,c,y and up to two more specified labels. Delete all D-covered labels outside this core one at a time while preserving failure. This works at each stage by the preceding paragraph. Every remaining outside label beats a member of P and all its pairs with the core are nonempty. For each exterior trace its mask M therefore meets P. A quarter of the core on D inputs meeting M for every such mask would contradict failure. Labels outside M in the core are visible as singletons.

Use bits a=1,j=2,c=4,y=8. If c+y belongs to D fix it and vary a,j, both visible through y. If this edge misses M then M={a} or M={a,j}. For M={a} fix P and vary j,y. For M={a,j} replace the problematic row c+y by P. The other three all force y since it lies outside M. Thus c+y is nonempty and y beats c since P is bad.

Keep also any r=16 with a D edge to the four. The pair r+j is nonempty. When r∈M all D inputs meet M since they contain P or r. In the following table read the first four entries as winners against r in order a,c,j,y. A dash means empty and a star permits any status with r+j nonempty. Use the first applicable list. Only pair winners are needed to separate the rows.

    * * * -     5 13 15 23 26 27 28 30
    * - * r     5 13 15 22 28 29 30 31
    r - * y     5 13 15 22 28 29 30 31
    - r * *     7 13 15 17 23 27 29 31
    - - * y     5 13 15 19 22 27 28 30
    - c j y    15 17 19 21 23 25 27 29
    - c j r     5 13 15 19 23 25 29 31
    - c r y     5 15 19 23 25 27 29 31
    - c r r     7 13 15 17 23 27 29 31
    a - j y    13 15 20 21 22 23 28 30
    a - r y     5 13 15 22 23 28 30 31

Suppose r∉M, so r is visible. If j∉M fix P and vary y,j,r. Otherwise j∈M. For each choice of r take 7,13,15 extended by that choice. These three separate since y is revealed via c and j via y. We need two more rows with r present. Throughout, an extra input with y forced and a omitted or j forced and c omitted separates from all P rows.

* If r,y is empty take r,j,y with a optional. Otherwise if j beats r, the r-present P rows can take all four choices of j,y. For the last row use r,j,y with an endpoint of P forming a D edge with r.
* Hence take r→j. If both r,a and r,c are empty use r,j,y with exactly one of a,c. When only r,c is empty, take r,c,y with j optional. This works unless M={a,j}. If a beats r, instead take r,c,j with y optional, since all P rows with r force a. Thus a failure here requires r→a and M={a,j}.
* Suppose only r,a is empty. If a∈M add 17 and 27, using the fact that 7 forces c and both 13 and 15 force y. Otherwise c∈M. If y survives on y+r or y∉M add 19 and 27, separated by y. If c beats r, use 25 and 27 when y∈M since all P rows in this trace force c. Thus a failure here requires r→c,y and M={c,j,y}.

In particular each such r beats a member of P. Every other exterior label also beats a member of P by badness, since its two pairs with P are nonempty.

No two exterior labels r,s form a D edge. Otherwise keep them with the four-label core. Use 7,13,15 with arbitrary r,s, giving twelve rows since both beat a member of P. If j∉M take all choices of j,y with P and arbitrary r,s instead. Otherwise j∈M. With r,s both present adjoin the four core patterns

    12, 14, 10, 11.

These separate from the twelve because 12 and 14 force y while omitting a, and 10 and 11 force j while omitting c. If 12+r+s misses M, then M={a,j}. Replace 12 by 9, separated from the twelve because c is a singleton survivor and from the other three extras by their forced j. These sixteen give the contradiction.

**Pairing exterior traces.** Return to the original universe. The exterior of the four-label core is a tournament. Let J be its labels incident to D. Each r∈J has one of the possible failures found above. Moreover it beats an exterior t(r) outside J whose victims in the core are exactly the four-label part of the failed mask. Indeed when retaining r, failure in the reduced problem implies the specified proper mask occurs for a trace. Its sink loses to r because r is not in the mask. This sink cannot lie in J, as all other members of J were incident to retained core vertices and had to be deleted.

Pair every exterior trace Z with sink r∈J with the enlarged trace Z+t(r). The added label was absent since r beats it. Only the added label can be the new sink, and it is outside J. The original r is recovered as the unique sink inside the J part of the enlarged trace, where t(r) is absent. Thus the pairs are disjoint.

For an unpaired trace the sink if present is outside J. Its mask meets P. Take eight inputs by the following rules, dropping the D condition. Masks such as 10 and 12 here denote subsets of the core.

* When M meets both 10 and 12 take 7 and 10 through 15. If a∈M add 1. Otherwise c∈M, add 6 and use the singleton survival of a to separate 6 and 7.
* If M is a singleton fix its label and vary the rest.
* For M={a,j} take 3,7,9,10,11,13,14,15. For M={a,c} take 3,5,7,11,12,13,14,15.

For a paired group keep Z fixed and use bit 16 for t=t(r). Every member of Z other than r beats r. Now let M be r's victims on the five labels, including t. All labels outside M survive on projected singletons except possibly the missing label in the table, which forms an empty pair with r. In type r,a the added t beats j,c,y and loses to a. In type r,c it beats a,j and loses to c,y. These matches, the four core arrows and the specified singleton survivors suffice to check the lists.

    type   M   missing       inputs
    r,a   30      a          7 10 11 12 13 14 15 17 22 23 26 27 28 29 30 31
    r,c   19      c          3  7 10 11 13 14 15 19 23 25 26 27 28 29 30 31
    r,c   27      c          1  7 10 11 13 14 15 19 23 25 26 27 28 29 30 31

Each input meets M, forcing Z. Its interval therefore projects on the original exterior entirely inside the two assigned traces. All the unpaired and paired lists meet a,j or c, each an empty singleton. This gives eight intervals per trace on average, the required half. This finishes all guard rules.

The lists are finite direct certificates. No exhaustive search or unproved larger-rank induction is used. The argument does not settle arbitrary families of empty triples or the all-ranks omission bound.

## An upward restriction at density seven eighths

For the [local question](2026-12-14-omission-small.md#reduction) at d=3, let an upward family contain every empty triple and have density at least 7/8. In both cases of the theorem we can pack an eighth within this family. Indeed all of U₃ qualifies. In the second alternative at most an eighth of the cube is discarded from the quarter packing. With no empty triple use loss two on the whole cube and discard the same amount.

There is a further case, with no restriction on the number of empty triples. Let K on s labels lose at most three. In this section E denotes the input family. Let E be upward with density at least 7/8 and contain every K-empty triple. Assume there is a label x in every K-empty triple. Then E packs at least 2^(s−3) disjoint intervals. When s≤3 one interval suffices.

Both K without x and L(Y)=K(Y+x)−x lose at most two, since each lost triple would be K-empty and omit x. Write N=2^(s−1) and E₀,E₁ for the slices without and with x. Write δ₀,δ₁ for their missing fractions, so δ₀+δ₁≤1/4.

If x survives on x+P for any pair P, the loss-two [arbitrary upward packing](2026-12-14-omission-tree.md#an-arbitrary-upward-family) on E₀ and on E₁∩↑P in L gives at least

    N(1−δ₀)/4 + N(1−δ₁)/16 ≥ N/4,

using positive correlation with ↑P of density 1/4, and 4δ₀+δ₁≤1. The positive intervals force x, separating the two groups.

Otherwise every L-empty pair P makes x+P a K-empty triple. If any such pair lacks a common victim the loss-two quarter packing above empty pairs lifts inside E. In the other case intersect the loss-two half selector with E₁. This gives at least N(1−δ₁)/2≥N/4 by positive correlation. This proves the assertion. In particular E need not obey additional conditional bounds on its singleton and pair slices.
## Consequences for the actual omissions

When the theorem uses U₃, it does so by fixing an empty triple P for which every outsider i survives on P+i. Otherwise it proves the U₂ quarter. This distinction gives an omission result even for a contraction presented **only on sets of size at least four**, as happens in the [complementary formulation of A038](../research/approaches/A040.md#target-and-route) at m=k+3.

Let m≥4. Suppose these large outputs are monotone, contained in their inputs and nonempty. Call a triple P exceptional when

    P ∩ ⋂_{i outside P} H(P+i) = ∅.

Suppose the exceptional triples are pairwise disjoint or number at most two, including none. Then there are at least 2^k−1 distinct large outputs. Moreover **at most three labels fail to occur in 2^(k−1) distinct large outputs**. Thus at least k labels meet the absolute omission target. Fixed deletion of a triple is sharp.

Extend the rule to triples by choosing one common member where possible, leaving the exceptional triples and the smaller sets empty. This gives an increasing contraction of loss at most three. Indeed four lost labels on any input contradict nonemptiness on those four labels. The empty triples are exactly the specified exceptions.

If an exceptional triple P has every outsider surviving on addition, then all nonempty outside selections are read in full on adjoining P. This gives the count and every outsider reaches the omission target. Otherwise, including when there are no exceptional triples, the extended image has at least 2^(m−2) values by the theorem or loss two. Erasing the small inputs removes at most m singleton values and the empty set. Thus for m≥6 there are at least 2^(m−2)−m−1≥2^k−1 distinct large outputs.

For m=4 the full input already suffices. For m=5 the five inputs missing one label have nonempty outputs with empty total intersection. There are at least three values counting the full input, since with at most two the smaller one would be common to all. The full output and any different one share a label.

### Counting occurrences by projection

Keep E for the family of exceptional triples and assume none is good, where good means every outsider survives on addition. Write M=2^(m−4). Call a label high if it occurs in at least M distinct large outputs. Fix one failing outsider for each exceptional triple.

**Claim.** Any label i belonging to at most one exceptional triple and winning at least one chosen triple is high.

Put n=m−1, K(X)=H(X+i)−i on the other labels, and F={X:i∈H(X+i)}. Every K-empty pair Q has either Q∈F (i wins) or i+Q exceptional. Thus there is at most one possible exception P. Every K-empty triple R is an original exceptional triple omitting i and forces i by the loss bound.

If K has a U₃ packing of size M, lift it. Otherwise K admits a U₂ packing of at least 2M if it has any empty triple, by the theorem on the inherited family. When it has none, K has loss at most two. Choose winners on its nonempty pairs. If every empty pair has a common victim, use the upward half selector, intersecting with the upward family of all strict supersets of a pair won by i. The latter has size 2M−1, so by positive correlation at least M packed inputs remain after rounding. Each lifts to a large input forcing i. If a bad pair exists, the loss-two guard tree gives a U₂ packing of size 2M.

Consider this U₂ packing. An input outside F must contain P, if P exists. Small eligible inputs, lifted to size three, can cost at most one further row since the interval at a K-empty pair contains ∅. In fact if such a small input was used, P itself cannot be in this packing, by the same interval test. Thus whenever the number of inputs above P but outside F is at most M, discarding all ineligible and small inputs costs at most M in total, proving the claim. Without P the single possible loss is affordable.

If i survives on i+P+h for any outsider h, only inputs above P missing h may fail, at most M. Otherwise, if K has an empty triple R it forces i already on i+R. Were P⊆R, this would be the preceding case. If not, every pair in R forces i on adding it, since none is P. At least half the inputs containing P include two members of R by positive correlation, so again at most M fail.

It remains that K has loss at most two, has a bad pair, and i fails on i+P+h for all outsiders h. Take the fixed failing outsider y for the exceptional triple i+P. For each j∈P, the triple i+j+y is not exceptional because i belongs only to i+P. Its winner is neither i nor y, hence j. Thus both members of P beat y in K. Also no other K-empty pair can meet P, as that would win for i and force i on i+P+h for some h. Therefore a bad pair Q of K is disjoint from P.

Omit one j∈P. The remaining map of loss at most two still has the bad pair Q. Its U₂ packing has size M, and every empty pair used forces i. At most one small row is lost. Add the full input, which forces i by Q and j by i+j+y. This separates it from all rows omitting j and is large. This proves the claim.

Whenever no exceptional triple is good, **at most two** labels can be below target. Suppose a,b,x are below target, where x is chosen to lie in at most one exceptional triple. Such a choice exists since at most two labels lie in two or more exceptional triples. Thus x wins no chosen triple by the claim.

On V−x put L(Y)=H(Y+x)−x. Then L has at most one empty pair, because a nonexceptional triple containing x retains its chosen winner other than x. Thus L loses at most two, as the lost part of any input is empty. Use the loss-two root theorem in the [forced tree note](2026-12-14-omission-tree.md#the-theorem). Any viable label is high by its positive branch, giving 2^((m−1)−3)=M distinct outputs on inputs of size at least three before adjoining x. Indeed a yes path in the depth (m−1)−2 tree omits at most (m−1)−3 labels by negative answers. Enlarge the input to omit just those labels. All lifted inputs have size at least four. Thus a,b are both nonviable in L.

The dead-pair conclusion says L(a+b+t)={t} for every outsider t. In particular L(a+b)=∅ by contraction and monotonicity, using any such t, which exists since m≥4. Therefore a+b+x is exceptional and every outsider survives on addition, contrary to the no-good assumption.

### A weaker count from volume

For comparison, a direct count gives at most five labels below target for m≥6. Take any six labels and let b=2^(m−6). At most b distinct outputs have any particular trace on the six. The minimum total number of occurrences of these labels in 16b distinct extended outputs is

    6b + 2·9b = 24b,

by using the empty trace, all six singleton traces and then pairs. In fact the total for the full extended image is **strictly greater**. Equality would require all six singleton traces to occur but no trace of size greater than two. The largest output contains all the others. Removing the small inputs loses at most six occurrences on these labels, one per singleton value. If all six were below target the total would be at most 6(4b−1), impossible.

### A necessary small projection at a failure

For general winner rules the exceptional triples can be numerous. A failure of the full count at d=3 on the fewest labels has an additional restriction from the core argument. For any core with (3) of the [small-core note](2026-12-14-omission-small.md#the-size-estimate) at ε=1/8, some projection K_Z must have at least three empty triples, including an intersecting pair, with **no label in all of them**. Indeed the local count on E_Z must fail and E_Z contains all the empty triples. This uses the density argument above. The core can be taken of size at most 24⌈log₂(16m)⌉. When that size is smaller than m the bad trace must be nonempty by minimality.

## Evidence and next question

Run `python3 -B results/omission_rank_three.py` with assertions enabled. [Code](../results/omission_rank_three.py) · [Output](../results/omission_rank_three.txt). These are four different checks.

1. On up to five labels with one or two empty triples, fix the intersection type up to naming. Retain one chosen winner per nonempty pair, and one per nonempty triple still needing a winner. Use just the union of those wins. Each four-set has some nonempty triple, so this lower map has the required loss. It preserves precisely the pair and triple guards. For each of 62,450 tables the script finds a packing by comparing inputs, then verifies it by enumerating every interval point. It uses the quarter alternative whenever no empty triple forces all outsiders.
2. The local lists in the proof are checked using just the prescribed surviving labels, the mask and the guard. There are 1,177 lists across the parameter choices, with 50,816 comparisons. The checks include reading rows from the tables in this note. The proof that these cases suffice is the ordinary argument above.
3. At six, seven and eight labels the script checks the six-coordinate minimum and recomputes the exceptional triples and omission counts from 450 large-input tables. These include fixed deletion and random triple winners with seed 141222, using five initial families per size and 29 random tables per family. Extra common members can reduce the exceptional family. This is a sample.
4. Another 408 tables on six through nine labels with seed 618403 test the sharp bound of three low labels, the stronger bound of two in the absence of good exceptional triples and 2,320 instances of the projection claim. The script tests every possible common winner in that claim using the intersection over four-sets.

**Open.** For the upward restriction at density 7/8, can one allow three empty triples with no common label and at least one intersection? The unrestricted loss-three and all-ranks counts remain open.
