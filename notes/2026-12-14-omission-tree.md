# Forced questions at two losses

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

## The theorem

Let H be increasing on subsets of m≥2 labels V, with H(X)⊆X and |X∖H(X)|≤2. Write I(X)=[H(X),X] for the interval of all subsets lying between H(X) and X. A forced tree of depth k is a full binary tree with k membership questions on every path. At each leaf some input X must contain none of the no labels and H(X) must contain all the yes labels. Thus **every** point of I(X) gives all the required answers. A label cannot be repeated on a path. Allowing different questions on different branches matters.

**Theorem.** There is a forced tree of depth m−2. For m≥3 at least m−2 different labels can serve as first question. If two distinct labels x,y both fail as first questions, then

    H({x,y,t})={t}   for every t outside {x,y}.                    (1)

Call such a pair dead. This condition makes every other label work as a first question, by always including x,y in the input and asking all remaining labels in any order. At most two labels can therefore fail. A map simply deleting a fixed pair attains both bounds.

Intervals at different leaves are disjoint by the first question answered differently. Thus every point cover, even fractional, has size at least 2^(m−2). For m≥3 a single set of at least m−2 labels works simultaneously for all point covers, with weight at least 2^(m−3) on points containing each such label and at least as much on points avoiding it. In particular the [absolute omissions in A038](../research/approaches/A038.md) at m=k+2 follow for the actual image. Two labels falling short force (1). In the original short-input assignment this means the values on the (k−1)-sets avoiding x,y miss exactly their unique remaining label other than x,y.

The proof is independent of counting the image. Its main step turns two failed roots into a tournament in which either of two requirements would suffice.

## Rules for combining trees

Write Kₓ(Y)=H(Y+x)∖{x}, where Y+x means Y∪{x}. This positive projection on V−x and the negative restriction to inputs omitting x both satisfy the original hypotheses. A tree on the negative restriction works with x absent. A tree on Kₓ lifts by adjoining x to each witness. It works with x forced yes provided each witness Y satisfies x∈H(Y+x). An empty pair of Kₓ guarantees this on its entire upper cone since both losses are used at that pair.

A leaf input can always be enlarged to the complement of all no labels on the path. This preserves all answers and every upward requirement on that input. In particular a tree of depth n−2 on n labels can require two or more labels present at each leaf.

For m≥3 it suffices to take **one winner on each triple** and return all the winners of triples inside the input. Choosing from H on each triple is possible by the loss bound. This map still loses at most two labels, since three lost labels would include the winner of their own triple. Its outputs lie inside H by monotonicity. All its trees work for H. To prove (1) for H, if x or y wins on any triple containing both, preserve such a choice on one such triple. Then (1) fails for the chosen map too.

We induct on m. At m=2 the empty tree suffices. At m=3 the winner is a possible first question and the other two form a dead pair for the chosen map. In the inductive step the unrestricted tree theorem is available for **all** smaller maps with at most two losses, whether or not they are unions of winners.

## Two smaller tree lemmas

On n labels with 2≤n<m, impose an upward requirement G on every witness. Assume there are a,b, possibly equal, such that {a,b}∈G, every empty singleton i extends to {a,i} or {b,i} in G, and every empty pair belongs to G. Then there is a forced tree of depth n−2 meeting G.

Use the [two protected labels argument](2026-12-14-omission-upward.md#two-protected-labels), replacing the count in each dimension by a tree. At n=2 take the full set. Each split at x asks x first. On the negative branch restrict G. On the positive branch require both Y+x∈G and x∈H(Y+x). The conditions on a,b are preserved or renewed exactly as there. In particular if x wins against y and {x,p}∈G then p,y work on the positive branch. Split at an unprotected winner if there is one. Otherwise a missing pair in G consists of a protected winner and an unprotected label, and we split at that winner as in the linked proof. If all pairs lie in G, take the unrestricted tree at n and enlarge every leaf to include at least two labels. This finishes the first lemma.

Choose winners on nonempty-output pairs. As before let U denote the inputs containing an empty pair. **If any empty pair lacks a common victim, there is a tree of depth n−2 meeting U.** Use [deletion](2026-12-14-omission-upward.md#deletion-in-the-first-case). Ask any active endpoint of an empty pair whose deletion preserves a pair with no common victim. Active means it wins a chosen match. For the positive branch, the first lemma applies with p a partner on an empty pair and y a label beaten by the endpoint. On the negative branch continue. With just one empty pair at termination, choose that pair and ask all outsiders since each beats one of its members. In the other terminal case the empty pairs are all pairs within a set B of at least two inactive labels. Ask all labels outside B first. For each outside selection Z project to B with Z present. Require at least two members of B, which any two distinct protected labels ensure by the first lemma. This meets U and forces Z, since each outside label beats every member of B. The depths add to n−2.

## Two failed roots

Now m≥4. Work with a single winner on every triple. Call x viable if inputs retaining x admit a forced tree of depth m−3. This suffices for x to be a first question by the smaller unrestricted tree on the negative branch. The converse follows by taking the positive subtree.

Suppose x,y are distinct nonviable labels. If there is any dead pair then all labels outside it are viable as already seen, so it equals {x,y}. Suppose for contradiction that there is none.

* **Every t≠x wins some triple containing x.** Otherwise t is inactive among pair winners of Kₓ. Since {x,t} is not dead, x wins a triple {x,t,p}. The pair {t,p} is empty for Kₓ and has no common victim. The second tree lemma on Kₓ forces x on lifting, contradicting nonviability. The same statement holds with y replacing x. In particular x and y each win a triple containing both, necessarily with different third labels.
* **No t outside {x,y} participates both in a win by x and in a win by y.** Suppose it does. Deleting t leaves x nonviable. Indeed on the positive branch at x we could ask t next. Its negative branch would follow from viability after deletion. For its positive branch, t is incident to an empty pair in Kₓ because x wins with t. It is also active since t wins with x. The positive step of the second lemma gives the required tree on m−2 labels of depth m−4. Only this positive step is needed, so no condition on the pairs surviving deletion is required. Thus x stays nonviable, and similarly y. By induction the pair {x,y} would be dead after deletion. Removing t can destroy only one of their two distinct winning triples together. This is impossible.

## A tournament decides the two requirements

Fix both x and y present and project the output to W=V∖{x,y}. Partition W into A,B,C according as the winner of {x,y,t} is x, y or t. Both A and B are nonempty. Each member of C survives whenever selected. On every pair i,j of W some member survives. Otherwise x would win on {x,i,j} and y on {y,i,j}, already excluded. Choose a tournament of surviving pair winners on A∪B, drawing arrows from winners to losers.

We need a tree of depth |W|−1 on W which always selects a member of A, or one which always selects a member of B. This forces x or y respectively, making that label viable after lifting with both x,y fixed.

First recall that any tournament on r≥1 labels has a depth r−1 forced tree with nonempty witnesses using only retention of winners. For r=1 take the whole set. Otherwise ask a label i that wins some match. The absent branch uses induction. On the present branch ask all labels beating i, then apply induction to those beaten by i, with a nonempty witness there. Thus i survives. Both branches have depth r−2.

If every b∈B beats some member of A, ask C and then all of B. Let P be the selected part of B. If every member of P beats another in P, use the nonempty tournament tree on A. This includes P=∅. Otherwise the unique sink p of P loses to every other member. Ask all members of A beating p, which therefore survive when selected. Use the nonempty tournament tree on the remaining members of A, those beaten by p. At least one is selected, so p survives as well. The depth is |C|+|B|+|A|−1. If the hypothesis fails then some b loses to all of A. Every member of A thus beats someone in B, and interchanging A and B works. This proves viability of at least one of x,y and completes the induction.

## An arbitrary upward family

For every upward F there are at least |F|/4 **pairwise disjoint intervals** with inputs in F of size at least two. The tree proof on the full cube alone does not give this statement, since the required F may miss many leaves. Instead strengthen [the upward proof](2026-12-14-omission-upward.md) as follows.

Two intervals meet exactly when H(X)⊆Y and H(Y)⊆X. For two distinct good inputs with meeting intervals, the same alternating-wins argument forces both differences to have size at least two. Hence both outputs equal X∩Y by the loss bound. For a replacement R containing Xᶜ in the repair proof, if I(W) meets I(R) then Q⊆H(R)⊆W and H(W)⊆R. As there, every member of W∩X survives on W, so W⊆R. This suffices for the entire repair argument. The upward selector S thus has pairwise disjoint intervals, all at nonempty inputs. In particular S∩F supplies at least |F|/2 such intervals in the common-victim case.

Use exactly the order of induction of the upward proof. All counts now refer to disjoint intervals. Projection preserves disjointness on lifting and opposite branches are separated at the tested label. Additionally require that when **every pair is empty**, unrestricted matching uses inputs of size at least two. At two labels take the full input. At larger sizes the negative branch inherits the extra hypothesis. On the positive branch in the smaller dimension take either the counted eligible inputs, or the selector intersected with the positive slice when every empty pair has a common victim. Both use nonempty inputs, hence at least two labels after lifting. In particular when the latter branch alone suffices we use this specific selector.

This extra assertion justifies the all-empty-pair terminal case of the protected-label proof. All other steps use splits, a full input or outside traces forced on the entire interval, so they give packings as well. Finally pass to one winner per triple. All pairs now have empty output and the resulting intervals contain the original intervals. This proves the assertion even when some original pairs have nonempty outputs. In particular the bound transfers to every choice of one point from each interval, without monotonicity of those choices.

## Why this proof stops at two losses

At every d≥3 there can be d failed roots without a dead d-set. Take d labels aᵢ in L and d labels bᵢ in R. On R choose a tournament with no sink, for example by including a directed cycle through all vertices. In a (d+1)-set with just bᵢ from R choose aᵢ, with two R labels choose their tournament winner, and with more choose any of the R labels. Take unions of these winners. Loss is exactly d since d-sets give ∅ and no input can lose a whole (d+1)-set.

A positive answer at aᵢ requires the whole of L+bᵢ. Thus a further d−1 forced questions must ask exactly the other R labels on every path. Answer yes just for a bⱼ beaten by bᵢ. The input then lies inside L∪{bᵢ,bⱼ} and cannot retain bⱼ. Thus all d labels in L fail as roots. No d-set P has H(P+t)={t} for every outside t. For L add any bᵢ. With two or more R labels add a missing L label. With just bᵢ add some bⱼ that it beats. Yet the output on L∪Z for Z⊆R records Z exactly via the aᵢ, meeting both the count and the absolute occurrence target on L.

The [general failure of the tree and packing bounds](../research/claims/C025.md) leaves the image question open. The smaller counterexample above only rules out the dead-set implication. Even for d=2 the larger count in the common-victim case need not give a tree of depth m−1, as checked below.

## Direct controls

Run `python3 -B results/omission_rank_tree.py` with Python 3.11 or later and assertions enabled. [Code](../results/omission_rank_tree.py) · [Output](../results/omission_rank_tree.txt). No random seed, solver or timeout. At any node let X be the complement of the no labels and P the yes labels. The node is feasible exactly if P⊆H(X), by monotonicity. Try every possible next label in H(X)∖P and take one plus the smaller of the two resulting depths. A branch can be skipped if its other half already bounds it by the best known depth. The test checks (1) and the root guarantee on all 59,133 triple choices on three through five labels. Through four labels it also constructs the actual sets of interval points and checks the upward packing bound by taking or skipping each available interval. For d=3 the example above with a cyclic tournament and the first R label as tie-breaker has twelve outputs and each label occurs four times.

On seven cyclically numbered labels let each beat the two labels at offsets +2,+3, returning all chosen pair winners. The seven empty pairs are consecutive labels and each has a common victim. There is no independent triple, so loss is two. The 72 distinct outputs exceed half the cube, yet the exact forced depth is five. Thus one cannot simply replace both counts in the [original dichotomy](2026-12-14-omission-two.md) by trees of corresponding depths.

## Formal scope

[Tree and interval counts](../standalone/OmissionTwoTree.lean) · [Protected labels and deletion](../standalone/OmissionTwoTreeGuard.lean) · [Two requirements at loss one](../standalone/OmissionTwoTreeOne.lean) · [Root induction](../standalone/OmissionTwoTreeRoots.lean) · [Arbitrary contractions](../standalone/OmissionTwoTreeAll.lean) · [Omissions](../standalone/OmissionTwoTreeAssignment.lean).

In `Independent.OmissionTwo` the inductive predicate `Tree v H G k` specifies existence of a forced tree with every witness satisfying G. Its constructors record the requirements down to individual leaves. The statement `Viable v H k x` gives the positive branch of depth k for a first question x. For m=k+3 the negative branch always exists by `negative`. The theorems `forced`, `dead_roots` and `third_root` respectively give depth m−2, the obstruction (1) and availability of at least one root in every triple. The latter two results concern arbitrary increasing contractions with at most two losses. `Dead` excludes either endpoint winning. The remaining label wins by `Dead.outside`.

The formal proof uses the same hypotheses as the [first loss-two proof](2026-12-14-omission-two.md#formal-proof-and-audit). In the two-color step `either_hit` needs only one surviving label per pair. It suffices to mark the first color and to ensure every empty singleton outside it wins against a marked partner. If this fails, the failing singleton belongs to the second color and every empty singleton outside that color beats it. The induction `marked_guard` asks about unmarked labels first and preserves the partner condition in the projections. This expresses the tournament step without choosing a sink. At a failed root x, the proof requires t to win with x only when x wins with t. The smaller hypothesis suffices because exactly those t are used for the deletion step. `thin` selects triple winners with priority for one endpoint at a time. All the tree arguments use the earlier pair and projection lemmas. They do not require a count at any unproved rank.

For an arbitrary list of interval points with repetitions or extras, `Tree.count` and `branches` count entries on the entire tree and on each side of a viable first question. In `one_label` and `among_three` the rank is k+1≥2 and the number of labels is between k+1 and k+3. The conclusion counts at least 2^k omissions in a list covering the proper outputs. `old_row` obtains an actual assignment value from each nonempty complementary output, and `one_label` excludes the dummy labels introduced when fewer than k+3 labels are present. Taking the distinct proper values once gives the stated omission result. The fractional interpretation, the arbitrary upward packing refinement and the obstructions beyond two losses are ordinary arguments.

On base `5c13e8b2d42762e5bb67b898767cc72a1f1f103d` with the six linked sources (Git blobs in link order `ad5bb615`, `ca5d9482`, `deb14c70`, `db3fe7cc`, `cf5e5e9b`, `a54820ff`), clean `python3 standalone/check.py` using Lean 4.36.0 passed all 1,323 exact checks and both kernels, 7,242 declarations. Export SHA256 `9ea591a7e5c524d72f699aae7b23c12e14a400696d176aeab74e07d5cc7d5405`. Two independent source readings of these six blobs passed, including the induction order and the bound on assignment covers. The earlier 1,248 policies were preserved. Of 75 new roots, 22 use no axioms, four use choice alone, one uses propositional extensionality alone, one uses it with choice, six use it with quotient soundness, and 41 use all three.
