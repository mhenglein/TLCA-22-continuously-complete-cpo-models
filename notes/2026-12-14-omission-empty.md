# Counting which triangle traces can be empty

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof with finite controls

## Result

Take the [directed triangle test](2026-12-14-omission-triangle.md#a-local-test-at-any-rank) at rank k≥1. More explicitly, H is an increasing contraction on k+d labels with loss at most d. Fix C of size d+1−t and t≥1 disjoint directed triangles outside C. The remaining labels form E. A word A selects one vertex from each triangle. At C+A+x require the new label x to survive if in E, or the winner of the selected pair to survive if x is in a triangle outside A. Only inputs of size d+2 need testing.

**For every t some label occurs in at least 2^(k−1) distinct large answers. No assumption on the marks is needed.** For t≥4 there are at least 2^k distinct large answers already. At t≤3 we use the preceding [marked word theorem](2026-12-14-omission-triangle.md), including its finite check for t=3. Large answers are those on inputs of size above d. Thus these occurrences count omissions in proper outputs of the extensive assignment. At a first failure of the [model bound](../research/approaches/A040.md#model-scope) this local configuration is impossible.

For t≥4 the main estimate counts triangle traces. At t=4 we either find a frequent label among the twelve vertices, or count marked words again. The estimate does not settle the general inequality for marked words.

## Counting without a mark

Fix C and any chosen part of E. Take a nonempty selection in each triangle. By monotonicity the chosen exterior labels and all winners of selected pairs survive. We count the distinct traces on the t triangles, even if extra information in the answer is discarded.

**Claim.** The number of such traces is at least

    B(t) = Σ_{r=0}^t binom(t,r) b(r),                              (1)
    b(r) = 4^r for r≤3,     b(r) = 7·3^(r−1) for r≥4.

Thus B(t)=5^t through t=3. The ratio B(t)/4^t is the expectation of b(r)/3^r with r binomial of parameters t,3/4. The function is increasing up to r=3, then drops from 64/27 to 7/3. To use a nondecreasing comparison replace 64/27 by 7/3. At t=4 even this gives 554/256>2, by the binomial sum. Couple subsequent values by adding one trial. This proves B(t)>2·4^t for t≥4 without needing monotonicity of B(t)/4^t itself.

### Sharing a trace among pair choices

The triangles selected in full are exactly those with full trace. Hold this choice fixed and call the other r triangles nonfull. The trace on a nonfull triangle is empty, a singleton, or a pair. Each nonempty trace specifies a unique pair, namely itself or the unique pair won by its singleton. This is its code, irrespective of which input gave the trace.

Fix a vector p of r specified pairs. A trace is compatible when all its nonempty positions have the designated codes. Give p a share 3^(−j) of each such trace with j empty positions. There are exactly 3^j compatible vectors for that trace, so its shares sum to one. We prove a share of at least b(r)/3^r at **every** p.

For J among the r positions call it possible if there is an input using singleton selections at J and the designated pair selections elsewhere, such that all J traces are empty. The other positions have their designated codes, by the required survivals. Such a witness gives a compatible trace with empty set exactly J, worth 3^(−|J|). The empty set of positions is always possible.

Suppose J is possible but J+i is impossible. In the chosen witness for J both members of pair i survive. Otherwise shrink that pair to just its loser. This gives another empty position by monotonicity, while earlier empty positions remain empty, a contradiction. Now shrink the pair instead to its winner. The winner must survive by the same impossibility. This gives a **second** trace with empty set J, since its i position changed. We use only one extra per J.

### Estimating the shares

For r=0 there is the single trace. At r=1 either the singleton index is possible or we get a second trace at ∅. In both cases the share is at least 4/3. Take r≥2.

1. Suppose every singleton index is possible. We have at least 1+r/3. For r≥4 this suffices. At r=2 either the double is possible or some singleton earns an extra third, giving at least 16/9. At r=3 if any double is impossible, both its singleton parents earn extra thirds, which suffice. If all doubles are possible they add 1/3. The triple is possible or one double earns an extra ninth. This gives at least 64/27.
2. Suppose some singleton index is possible and another is impossible. We have two traces at ∅ plus at least one third, enough except possibly at r=3. There the possible singleton either extends to a possible double or earns an extra third. This adds at least a ninth.
3. Suppose all singleton indices are impossible. The all-pair witness has both vertices surviving everywhere. Shrinking any one pair to its winner gives a new trace with no empty positions. If two of these new traces differ, the share is at least three. Otherwise their common trace has only the single winners everywhere.

In this last situation take any two different positions i,j. Shrink i to its winner. The loser of pair j now fails by the common trace. Shrink j to just that loser. Then j becomes empty, and i either stays the winner or becomes empty. The trace is compatible. For each j we have therefore obtained a trace with empty set {j} or {i,j}, for **every** i other than j.

If an empty set {j} occurs by this procedure we gain 1/3 and at r=3 at least a further ninth by choosing a different j. This suffices. Otherwise every double is possible, giving binom(r,2)/9 in addition to two. At r=2 and r≥4 this suffices. At r=3 the triple is possible or one double earns an extra ninth. This proves the share bound and hence (1).

### Why one must check collisions

It would be incorrect to count a new trace for **each** impossible extension. For nonempty selections in each triangle, always give all pair winners. If there are no singleton selections also give the whole input. If exactly one singleton is selected, retain that singleton as well. The rule increases since enlarging selections cannot increase the number of singleton selections. At the all-pair selection every singleton index is impossible, but all the separate changes to the winner give the same trace.

With r≥1 nonfull triangles this rule gives exactly

    3^r + 3^r + Σ_{j≥2} binom(r,j) 3^(r−j) = 4^r + 3^r − r·3^(r−1)

traces. The first two terms count all pairs and all single winners respectively. With two or more singleton selections exactly those positions are empty. At t=4 this gives 1+4·6+6·19+4·64+229=624 traces, disproving a preliminary 625 estimate. The corrected bound B(4) is 558. If desired the rule occurs in the actual assignment framework. Take the [word examples](2026-12-14-omission-triangle.md#actual-examples) and enlarge the triangle traces by this rule only when every triangle is met and all of C is present. This preserves monotonicity and the loss bound. The 624 concerns the projection on those inputs.

## A frequent label

Here k−1=2t+|E|. At t≥4 an exterior label, if available, works by taking the half of the exterior selections containing it and using B(t) on the triangles. At t≥5 every triangle vertex x works too. In its own triangle take the pair x wins, or the full triangle. These traces separate and force x. Each choice gives B(t−1) traces on the other triangles, so twice that number exceeds 4^t. These arguments permit arbitrary dependence on the other selections.

It remains to take t=4 with E empty. If some x survives as the sole selection in its triangle with pairs selected in every other triangle, then the same two choices forcing x already supply 2·125=250 traces. For a third choice take x with the vertex beating it, keeping those three other pairs or enlarging any of them to full. Both members of this third choice survive, by the match and monotonicity, and this gives eight further distinct traces by reading the full triangles. Thus x has at least 258 occurrences against the required 256.

Otherwise no singleton selection survives with only pairs or singletons elsewhere, since other singletons could be enlarged to pairs. Use the [marked counting argument](2026-12-14-omission-triangle.md#from-triangles-to-a-counting-problem). The only case of (2) there needing more than three coordinates has no full triangles and M empty. In that case use I empty alone. For the fixed reference word, selecting a or ab in each triangle gives 16 **different answers**, since a survives precisely on the pairs. The unchanged word is always marked. Thus we have the 16 required pairs of answer and word directly, even if their families of marks coincide. All other cases use the established three-coordinate bound, including its finite calculation. Decoding separates the terms as before. This proves the one-label assertion.

## More general tournament blocks

Replace each triangle in the test by any nonempty tournament and use words with one vertex in each block. Keep the same two tests with the appropriate tournament winner. Then

    k−1 = |E| + Σ (block size − 1).

**If at least six blocks have no sink, the projection already supplies at least 2^k large answers. With at least seven such blocks there is also a label occurring at least 2^(k−1) times.** This follows by a quantitative improvement to the [good-input estimate](2026-12-14-omission-conflict.md#a-label-never-winning-on-triples).

A set is good in a tournament when each outside vertex beats a member. At least half the subsets are good. If both complementary sides failed, the two failing witnesses could not play one another. Good inputs are nonempty, and their intervals between the forced pair winners and the input are disjoint. Indeed for two different good inputs with intersecting intervals any member of one difference must beat a member of the other difference and nobody in its own input. Each difference therefore has size at most one. Two singleton differences would give opposite wins.

**At least 9/16 of all subsets are good unless there is a sink or a terminal triangle**, meaning a directed triangle all of whose vertices lose to every outside vertex. This constant is attained on four vertices.

Take a vertex v of minimum outdegree r≥1. When r≥2, conditional on selecting v, only the r vertices it beats can fail, each with probability at most 2^(−r−1). Conditional on omitting v, it suffices that the selection be good on the remaining tournament and include a vertex v beats. Both events are increasing so the joint probability is at least (1−2^(−r))/2 by positive correlation on independent bits. The average of the two bounds is at least 9/16, with the weakest bound at r=2.

If r=1 let v beat just u, and let u beat s vertices. With v present success has probability 1−2^(−s−1), as only u can fail. With v absent require u present and goodness on the remaining tournament excluding v. This costs at most a factor four by the preceding correlation argument, enough for s≥2. When s=1 write w for the sole vertex u beats. Then w beats v, and also some other vertex in the absence of a terminal triangle. With v absent and u present only w can fail, with probability at most 1/4. This gives (3/4+3/8)/2=9/16.

For a sink fix it present. For a terminal triangle select a nonempty part of that triangle. In either case all remaining vertices of that block may be varied freely and are read in the trace. On every other block use the good inputs, gaining a factor at least 9/8 over 2^(block size−1). All these choices separate independently of the other blocks. On h terminal triangles count jointly by (1). For h≤3 we gain (5/4)^h. For h≥4 the gain already exceeds two. Hence any six nonsink blocks suffice, since (9/8)^6>2. For the one-label assertion with seven, fix a vertex winning any match of the seventh block. Use the [loss-one forced tree](2026-12-14-omission-tree.md) rooted at the vertex, whose positive half contains 2^(block size−2) separated inputs forcing it. Combine this half with the six-block gain as above.

## Checks and scope

Run `python3 -B results/omission_rank_empty.py` with assertions on and Python 3.11 or later. [Transcript](../results/omission_rank_empty.txt). It tests the shares at every vector in 233 samples of one to five nonfull triangles using seed 1742238. It checks the coincident-step example at two through five nonfull positions. The final part enumerates all tournaments through six vertices and counts good sets and terminal cases. An earlier classification mistakenly included exterior vertices when recognizing a terminal triangle, failing at four vertices. The corrected test checks only the three vertices for the absence of outgoing wins. The recorded results combine the corrected initial and final parts. These finite checks are separate from the ordinary proofs.

The assumptions on first-layer winners are sufficient conditions. We have no reduction of general winner tables to this structure. The general count and the full model spectrum remain open.
