# A sharp count for blocks with arbitrary activation thresholds

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof

## Result

Take a directed graph on disjoint blocks of labels, allowing loops. Block i has size w_i ≥ 1 and threshold 1 ≤ a_i ≤ w_i. For an input X let A(X) be the blocks with at least a_i labels selected. Let L(X) consist of the selected labels whose block has an incoming arc from A(X). Put m=Σ w_i and take any integers

    max_X |X ∖ L(X)| ≤ d ≤ m,     k = m−d.

Suppose a family of rows includes the empty row and meets [L(X), X] whenever |X|>d. It has at least 2^k distinct rows. If k>0, some label occurs in at least 2^(k−1) rows and **each** label is absent from at least 2^(k−1) rows. No consistency assumption on the rows is necessary.

The maximum loss equals the maximum size of an input with empty output. Indeed L(X ∖ L(X)) is empty by monotonicity and contractivity. Expand threshold-one blocks into singletons, replacing arcs by all corresponding arcs on the new blocks, including all arcs within a split block with a loop. This preserves L exactly.

In the original assignment, rows are complements of values. The empty row represents the added top, and a label occurring in a row is omitted by the corresponding proper value. Thus the theorem gives the absolute one-label estimate on this class. For example blocks of size three can each be activated by two of their members, with arbitrary arcs to and from singletons. The [graph theorem](2026-12-14-omission-activation.md) treats the case of threshold one. The Lean proof there does not cover the following extension.

The key is to remove blocks in order of decreasing cost of requiring activation. Requiring a predecessor to be active can be charged to the largest possible empty input. At equal costs, full thresholds can leave a directed cycle. A separate count on that cycle and the trees attached to it handles the last case.

## Guards and the induction

Marking a vertex makes all its selected labels survive unconditionally. Use L for the rule with any such marks. A guard (P,r) requires an active vertex in a nonempty set P and has a positive integer cost r. Repetitions are allowed. For each vertex put c_i=a_i−1, b_i=w_i−c_i and

    h_i = w_i   if b_i=1,
    h_i = c_i   otherwise.

Since threshold one was expanded, h_i≥1. The number U_i of active choices is at least 2^(w_i−h_i). For b_i=1 this is one. Otherwise w_i≥b_i+1 and the choices omitting at most b_i−1 labels number at least 2^(b_i+1)−b_i−2 ≥ 2^b_i.

Require each guard to have **at least one** vertex i in P with h_i≤r. Let Γ(X) be the sum of the costs of the guards missed by A(X). Set

    D = max { |X| + Γ(X) | L(X) is empty }.

**Claim.** For each 0≤j≤max(0,m−D) there is a packing of at least 2^j disjoint intervals [L(X),X] whose inputs meet all guards. Each input omits at most j labels, and at most one input omits exactly j.

For j=0 take the entire ground set, also covering the empty graph. Otherwise induct on the number of vertices. In a step deleting vertices of maximal h, shorten each guard by removing those vertices unless otherwise indicated. Each remaining nonempty guard still has a vertex with h_i≤r. Indeed if the last such vertex was deleted, every remaining vertex has h no larger. This is why the order of elimination matters.

Write D' for the residual maximum with its specified guards and marks. Separation on residual labels persists under lifting by monotonicity and because each new mark is enforced by a fixed active predecessor. We repeatedly use the following rule. If a removed part of size w supplies the claim's packings at each budget from zero to t, and

    j ≤ max(0,m−w−D') + t,

choose p=min(j,t), use budget p there and j−p in the residual graph. Multiply the packings. Separation within each residual witness is checked on the removed part. The numbers of omitted labels add, so at most one combined input attains j.

### A block that can be made freely variable

Among the nonsingleton vertices v of maximal h use any to which one of the next three deletions applies. Suppose v is marked or has a predecessor u different from v with h_u≤c_v. Delete v. Let s be the total cost of guards equal to {v}, and shorten the other guards. If v was unmarked, add the guard

    (all predecessors of v other than v, c_v).

It is admissible by the choice of u. We have D≥D'+s. Indeed any residual empty input extends by selecting nothing at v. If the new guard exists and is missed, select c_v labels there instead. This leaves v inactive and unforced, paying exactly the missed cost. Every removed singleton guard on v is missed in both extensions.

The selected labels at v now always survive by the mark or new guard. Take t=max(0,w_v−s), so the combination rule applies. If s=0, freely vary p labels and keep the rest present. If s>0 require v active. Here s≥h_v. For b_v=1 this gives p=0, so use the full block. Otherwise p≤b_v. If p<b_v the same free variation keeps the block active. If p=b_v take every active choice, giving at least 2^p separate options, each omitting at most p−1 labels.

### A source or a loop with no other predecessor

For an unmarked maximal vertex v with no predecessor, delete it, mark its successors and drop all guards containing v. An empty input in the residual graph has no labels on the marked successors. Adjoining the whole of v therefore leaves the output empty and gives D≥D'+w_v. Lift by fixing v full.

If its only predecessor is itself, delete v and shorten the guards as in the free step, without adding a new guard. Again let s be the total cost of guards equal to {v}. Adjoining c_v labels to a residual empty input gives D≥D'+c_v+s. Use t=max(0,b_v−s). For p<b_v vary p labels freely keeping all others present. These choices are active, so the loop separates them. For p=b_v≥2 take all active choices as above. For p=b_v=1, necessarily s=0. Take the full block and one choice missing exactly one label. The full block forces the differing label.

### The remaining maximal vertices

While there is a nonsingleton vertex, some such vertex is maximal since all singleton h equal one. If no preceding step applies, every maximal nonsingleton vertex has b_i=1. Indeed a vertex with b_i≥2 has h_i=c_i, so any other predecessor is affordable. The maximal h is now at least two. All vertices in this maximal set B have full thresholds, are unmarked and have a predecessor other than themselves. Every predecessor lies in B, since for i in B we have c_i=h_i−1 and a smaller predecessor would give the free step.

Delete B and shorten the guards. Write s for the total cost of guards wholly in B. Adjoining exactly c_i labels at every i in B to a residual empty input gives D≥D'+Σ_{i∈B} c_i+s, since all of B is inactive and receives no external arc. Use t=max(0,|B|−s).

Choose one representative for each guard wholly in B, obtaining a set T with |T|≤s. Fix these vertices full, along with enough further vertices to leave exactly p vertices unfixed. Each unfixed vertex has an internal predecessor among the p vertices or receives an arc from a fixed vertex. In the latter case give it a loop, a weakening of the guaranteed survival. Apply the full-threshold lemma below to these p vertices.

### Only singletons remain

Replace marks by loops. Pick x. For the yes branch delete x, mark its remaining successors and drop all guards containing x. If there was a guard {x}, a residual empty input without x pays at least one extra missed cost upstairs. If x has no predecessor, adjoining x instead leaves the output empty. In either situation D≥D'+1. Use this branch alone with budget j, lifting by adjoining x.

Otherwise take a no branch by simply deleting x and shortening every guard. Its maximum is at most D. On the yes branch add a guard of cost one on the predecessors of x unless x has a loop. This set is nonempty when used. Its maximum too is at most D. Indeed if the new guard is missed, adjoin x to a residual empty input. This keeps the output empty since the successors were marked and no predecessor is present. In the other case keep x absent when comparing maxima. Use budget j−1 in each branch. Lift the yes packing by adjoining x. It survives by the loop or guard, so the branches separate. Only the no branch can attain j omissions. This proves the claim.

## Reading the rows and finding a label

Start with no marks or guards, so D≤d. At j=k at most one packed input has size d and the rest have size greater than d. The latter all force nonempty rows. If needed replace the single exception by the empty row. Its interval need not contain that row. Distinctness holds because every other chosen row is nonempty. This proves the total count.

At the unguarded root and positive budget j≤m−D we can also get 2^(j−1) disjoint intervals with a common label in the lower endpoints and **strictly fewer** than j omissions in every input. In a free step p>0, so prescribe one of the freely varied labels present. At a split singleton take the yes branch. For a loop with p<b_v vary p labels and prescribe one present. For p=b_v=1 use the full block. For p=b_v≥2 at least 2^(p−1) active choices contain any prescribed label there, by allowing arbitrary omissions among b_v−1 other labels. In the maximal set B step p>0 and no representatives are needed. Apply the one-label part of the full-threshold lemma.

For a source v at the root, let A be the other blocks receiving an arc from v and R the remaining graph after removing v and A. A largest empty input in R extends by v full with A empty, so D≥w_v+D_R and j≤w(A)+m_R−D_R. Fix v full. If A is nonempty vary p=min(j,w(A)) labels there, keep the others present, prescribe one varied label present and use the claim in R at budget j−p. Otherwise inherit the conclusion by induction on the smaller graph. Taking j=k proves the common-label assertion on the required rows.

To count rows missing any particular label, restrict L to inputs avoiding it. Delete that label from its block. If the threshold is now unreachable, erase the block's outgoing arcs, including its loop, and give the block any valid threshold. Discard an empty block altogether. This realizes exactly the restricted rule with maximum loss still at most d. Apply the total count on m−1 labels to the rows avoiding the label.

## Full-threshold lemma

Suppose all n blocks have full threshold, at least two labels and a predecessor. There is a packing of 2^n intervals with at most n omissions per input and at most one input attaining n. For n>0 there is also a packing of 2^(n−1) intervals with a common surviving label and strictly fewer than n omissions per input.

Keep one incoming arc per vertex, weakening the forcing. Components are cycles with outward trees. Distinguish two labels in each block. Omit labels only from this pair. A block is active exactly when both are present.

Divide each count for l vertices by 2^l. For a rooted tree let Q,R be the normalized counts when no active parent is promised or one is guaranteed, respectively. Write q,p for the corresponding products over its child trees. Use

    Q = p/2,     R = (2q+p)/2.

For Q fix the root full. For R use the full block or omit just one of the two distinguished labels. These choices separate by survival. The region C given by p≥1, p≥q≥0, p+q≥2 is closed under this transfer since Q+R=p+q and R≥Q. It is also closed under coordinatewise products. If ∏p_i<2 write p_i=1+s_i with 0≤s_i<1. Then q_i≥1−s_i and expanding ∏(1+s_i)+∏(1−s_i) gives at least two.

At each cycle vertex i use q_i,p_i from its off-cycle children. When its predecessor is inactive, fix i full. Otherwise allow all four choices on the pair. With states inactive then active, the normalized transfer is

    M_i = [[0, p_i/2], [3q_i/2, p_i/2]].

It preserves C by the product and transfer rules, with one extra nonnegative term in the second coordinate. The trace of the product in forward order counts normalized cyclic choices. A common inactive vertex forces its successor full. After a common active vertex any different selections separate. Therefore two compatible different state words would have to disagree everywhere and alternate, since neither admits adjacent zeros. Identical words separate on any differing block choice or attached subtree. Thus the trace is a packing on odd cycles or when a chosen predecessor is required active.

On a cycle of length l≥2 there are at most ⌊l/2⌋ inactive vertices. Each omits at most two labels, while each tree vertex omits at most one. Thus there are at most as many omissions as vertices, with strict inequality on odd cycles.

For the one-label estimate choose a cycle vertex i, require its predecessor active and retain choices containing one specified distinguished label at i. In the matrix for i the only row left is the bottom one, now (q_i/2,p_i/2). Its contribution is this row applied to the remaining forward product on (0,1). Doubling the starting vector puts it in C. Incorporating (q_i,p_i) by a coordinatewise product leaves it in C, so the normalized count is at least 1/2. Explicitly, if N is the remaining matrix product, it is (q_i,p_i) N (0,2)ᵀ / 4, and the numerator is at least two. This also covers a loop, where i must be full. On even cycles equality in the omission bound would require alternation with every inactive vertex omitting both distinguished labels. This is impossible since the predecessor of i is active and i retains the specified label.

For the total on an even cycle force alternate vertices full and let the others vary. The two choices of parity have normalized counts whose product is at least one because p_i(p_i+3q_i)≥4. For 1≤p_i≤2 use q_i≥2−p_i, and for p_i≥2 use p_i²≥4. Take the larger packing. Equality in the omission bound requires every free cycle vertex to omit both labels and every tree vertex to omit one. Hence every tree vertex must be a leaf attached directly to a forced cycle vertex. Otherwise an inactive parent forces a full child. With no leaves there is at most one equality input. If there are t≥1 such leaves and no other tree vertices, there are 4^(l/2)3^t choices and 2^t equality inputs. Delete all equality inputs. At least 2^(l+t) choices remain since 4^(l/2)((3/2)^t−1)≥1.

On a loop use full and one choice missing a single label for normalized count (p_i+q_i)/2≥1. Equality in the omission bound is possible only on an isolated loop, and only once, since an inactive root forces each child full.

On an odd cycle of length at least three, minimize the trace separately in each pair on C. Each nonnegative linear expression takes its minimum at (1,1) or (0,2). A pair (0,2) gives matrix [[0,1],[0,1]], making the trace the second coordinate of the remaining product applied to (1,1), hence at least one. Otherwise all matrices equal [[0,1/2],[3/2,1/2]]. Traces at lengths two and three are 7/4 and 5/4, and the recurrence T_j=T_(j−1)/2+3T_(j−2)/4 gives the bound thereafter. Multiply across components, using one component for the one-label estimate. This proves the lemma.

## Scope and a small extension

The same result holds if each block has its own increasing activation predicate on its labels, false on the empty subset and true on the full block. Replace it by the threshold one above its maximum inactive size. This weakens forcing and preserves maximum empty size. Indeed in an empty input for the threshold rule, active blocks have no active predecessor. Keep their selections. In each inactive block without an active predecessor take a subset of an originally inactive maximum set with cardinality equal to that of the block's selection. Inactive blocks with an active predecessor are empty already. This gives an equally large empty input for the original rule.

A larger rule H with L(X)⊆H(X)⊆X on large inputs inherits the count with d bounding the loss of L. A smaller loss for H would need a further argument. The general one-label omission bound and the model spectrum remain open.

## Checks and open step

Run `python3 results/omission_rank_blocks.py` with Python 3.11 or later and assertions enabled. The [test](../results/omission_rank_blocks.py) covers all 18,528 ordered graphs on two or three vertices with types (w,a) among (1,1),(2,2),(3,2),(3,3), with at least one singleton and one nonsingleton. Loops are arbitrary. It directly enumerates empty inputs for D, checks the loss on every root input and checks separations by listing the points of each interval. This includes the omission budget, common-label claim and guard conditions for all root budgets and encountered recursive cases. Of 165,665 packing checks, 1,374 steps activated a vertex with a guard outstanding. In these mixed sizes the equal full-threshold case has at most two vertices, so the program uses a direct construction there.

A second test checks both packings on cycles of lengths one through seven, with two labels per block, either alone or with one leaf, two leaves at the same vertex or a two-edge path attached. It checks all 10,752 retained intervals directly. [Output](../results/omission_rank_blocks.txt). Both checks are deterministic and there is no solver or timeout.

The proof relies on disjoint blocks. Can triggers drawing labels from overlapping sets be treated without requiring disjoint intervals? [A032](../research/approaches/A032.md) rules out such an interval packing proof for all rules. The [winner formulation](2026-12-14-omission-winners.md) still allows arbitrary overlapping sets.
