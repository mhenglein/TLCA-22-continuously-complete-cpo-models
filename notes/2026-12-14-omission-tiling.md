# Counting the rows above an actual output

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

Let H be an increasing contraction of loss at most d on m=k+d labels V, k≥1. Count its **large rows**, the distinct outputs on inputs of size at least d+1. Write h(N)=H(V−N) and let M be the inclusion-minimal large rows. Every large row contains one of these. Each R∈M occurs on an input of size d+1, by shrinking an input giving R. For any large row R define P(R) by the count below, and say R is successful if

    P(R) = |{large rows containing R}| ≥ 2^(k−1).

In the [assignment problem](../research/approaches/A040.md#target-and-route) this counts proper outputs below one proper output, including that output. Each member of R is omitted by all these values.

We ask whether **at least k labels are needed to meet all successful R**. Equivalently, for each set B of at most k−1 labels there must be a successful R disjoint from B. We prove this for d≤2 at every rank and for k≤4 at every loss. It also holds whenever every minimal large row has size at least d. Meeting all minimal rows always requires at least k labels, since h(B) contains a member disjoint from B. We must retain that property after discarding unsuccessful members. The [local theorem](2026-12-14-omission-local.md) subsequently lowers the uniform size condition for this conclusion to d−1.

## How strong is this question?

At any fixed rank k, over arbitrary ground sizes, the question is **equivalent** to whether at least k labels each occur in at least 2^(k−1) large rows. One direction uses the union of the successful rows, which meets all of them.

For the other, suppose B of size at most k−1 meets every successful row. Form a new alphabet W with the labels of B and one new symbol per minimal row disjoint from B. Send each new symbol to any member of its row, and each old label to itself, by a function f. For S⊆W of size less than k use as response

* the members of B in h(f[S]), and
* every new symbol whose entire row lies in h(f[S]).

This is antitone and avoids S. It is nonempty, since some minimal row is contained in h(f[S]). Therefore |W|≥k. Taking empty responses thereafter gives the usual contraction of loss at most |W|−k by complementation of the inputs. Every new symbol has fewer than 2^(k−1) occurrences, since its row was unsuccessful and the response is a function of the old row. This violates the k-label assertion on W.

The same proof can give the symbol of a row to **every** minimal row and omit B, using |M| labels. Thus if |M|≤k+2, at least k different minimal rows are successful by the [loss-two theorem](2026-12-14-omission-tree.md#the-theorem). More precisely a violating B must leave at least k+3−|B| minimal rows disjoint from it by the first construction. These would all be unsuccessful. Since k+3−|B|≥4, and there are at most two unsuccessful rows when |M|≤k+2, the full assertion holds for |M|≤k+2.

The condition with just **one** successful R is likewise equivalent at fixed rank over arbitrary ground sizes to the one-label bound, by using the alphabet M. We do not know that demanding k high labels follows from demanding one. A failure of the k-label version alone would not settle the [model question](../research/approaches/A040.md#model-scope).

## The size of a minimal row

For R∈M of size r put e=d+1−r. On V−R project

    K(X) = H(R∪X)−R.

This has loss at most e. Indeed on an (e+1)-set X the union R∪X has size d+2 and contains a (d+1)-set omitting a member of R. Its output cannot be contained in R by minimality. Thus K(X) is nonempty, which implies the loss bound since lost labels together have empty output. There is an e-set D with empty projection because R occurs at size d+1. Every such D satisfies H(R∪D)=R by minimality. Consequently any output of K obtained on a set containing such a D lifts to an actual row containing R.

**Every minimal R of size at least d is successful.** At e=0 all outside labels survive whenever selected. At e=1 let A be the nonempty set of labels a with K({a}) empty. All other labels survive whenever selected. On A choose tournament winners from K on pairs. Use a [forced tree on A](2026-12-14-omission-tree.md#a-tournament-decides-the-two-requirements) of depth |A|−1 with nonempty witnesses. Ask all other outsiders too. This gives depth |V−R|−1=k−1. Every witness meets A, hence lifts with all of R. These lifted rows are distinct by the forced answers. At e=2 the same conclusion holds if some empty pair in K lacks a common victim for some choice of pair winners, by the [second smaller tree lemma](2026-12-14-omission-tree.md#two-smaller-tree-lemmas).

In particular if all minimal rows have size at least d, every R succeeds, and one also gets a full forced tree of depth k. For a first question take any member of any minimal R, using the subtree above in the positive branch. The negative branch is by induction with k decreased by one, as the large rows there still all have size at least d. At k=0 use the empty tree. For d=0 one can simply use all questions.

**For d≤2, even with mixed sizes, the successful rows need at least k labels to meet them.** Fix B of size at most k−1. At each (d+1)-set T choose a minimal row R inside H(T). Choose a winner from R, giving priority to members of B. Return the union of these winners on all inputs. This smaller contraction still has loss at most d. At least k labels work as roots of forced trees by the loss-two theorem or the tournament tree (at loss one any label winning a match works). Take such a label i outside B. It must win on some T by the definition of the smaller contraction, and the chosen R there avoids B. If R={i} then its success follows from the 2^(k−1) positive leaves, since all forces lift to H. Otherwise |R|≥d and the preceding argument applies.

### The size threshold is sharp at every k≥3

For any d≥2 take R of size d−1, four further labels a,b,c,f and k−3 additional labels. On the four labels return all selected winners of the matches

    a→c, a→f, b→c, b→f, c→f.

Return all selected additional labels. Also return all of R exactly when the input contains R∪{a,b}. Reset to empty through size d. This is increasing. An input of size d+1 without an additional label has at least two of the four labels. If it has no winning pair then it contains exactly a,b among the four and hence all of R. Thus the loss is at most d.

The set R itself occurs and is minimal. In any row containing it the four-label trace is one of ∅, {a,b}, {a,b,c}, all attainable. Consequently P(R)=3·2^(k−3), strictly below 2^(k−1). No such lower bound for every minimal row of size d−1 is possible. This is the [two-label guard obstruction](2026-12-14-omission-activation.md#verification-and-a-limitation-of-the-induction) in the form of an actual small upper interval.

## Counting on many input sizes at once

A depth-k input tree asks about membership of a fresh input label at each node. Each leaf fixes k bits, giving a coordinate cube with d free labels. Its upper endpoint is V−N, where N consists of the labels answered absent. Ask that the values h(N) be pairwise distinct across the leaves. This follows from a forced tree by asking the same questions and enlarging its witnesses to those upper endpoints. The weaker input-tree condition alone requires no agreement between the output and the positive answers.

Any partition into coordinate d-cubes, tree or otherwise, has binom(k,j) upper endpoints missing j labels. Indeed enumerate input sizes by

    (1+z)^m = (1+z)^d Σ_P z^|P|,

where P runs over the lower endpoints. The upper endpoint size is |P|+d. Thus distinct upper-endpoint values imply all [layer counts](2026-12-14-omission-layers.md) simultaneously. Resetting H through size d to empty preserves distinctness, since only one such upper endpoint has size d.

There are further constraints on such a partition. With M′ the labels fixed absent and P the labels fixed present in each cube, independent absence probabilities give the polynomial identity

    Σ_(M′,P) ∏_{i∈M′} x_i ∏_{j∈P} (1−x_j) = 1.

For each label i the number of cubes with i∈M′ and |M′|=j equals the number with i∈P and |M′|=j−1. Differentiate in x_i, make all variables equal, and compare the linearly independent terms x^(j−1)(1−x)^(k−j) for 1≤j≤k. For each k-set of fixed labels the numbers of even and odd |M′| among its cubes agree by the degree-k coefficient, since k≥1.

## A common row through rank four

For k≤4 and any set B of at most k−1 labels there is a depth-k input tree with distinct upper-endpoint outputs and a root i outside B. In its positive branch every upper-endpoint output contains the row D reached on answering absent to all subsequent questions. This D contains i and avoids B. Hence P(D)≥2^(k−1), and any member of M contained in D is successful and avoids B. In particular the successful rows require k or more labels to meet them, and at least k different roots are possible by varying B.

Induct on k. At k=1 ask any member of H(V). Otherwise it suffices to find the positive subtree as described. Ask i first and use induction on V−i for the negative branch, taking the restriction of H and no excluded roots there. All negative rows omit i.

Now k≥2. Let W contain one representative index for each inclusion-minimal distinct h({p}). Use notation h(p), h(pq) etc. These representative rows are incomparable with empty total intersection, since every singleton-input row contains one of them and all singleton-input rows have empty intersection. Thus |W|≥k, because h(S) is nonempty for |S|<k and lies inside each h(p) for p∈S. For p,q distinct in W, h(pq) is strictly below both h(p),h(q), and cannot equal any representative singleton-input row. All representative rows are strictly below H(V).

Suppose the desired tree does not exist. Choose k−1 distinct representatives whose rows have intersection missing B by taking a representative row missing each member of B and filling up. For k=2,3 ask those representatives in fixed order. Their upper endpoints have distinct outputs and all contain any i in the row omitting all of them. Since i is not one of those indices and lies outside B, this gives a contradiction.

Take k=4 and color each pair pq in W by h(pq). All pair colors are nonempty.

**A rainbow triangle whose triple row avoids B is impossible.** If that row differs from every pair color, asking its three representatives in fixed order works with any label in the triple row as root. Otherwise the triple row is a pair color disjoint from B, contained in at least three distinct pair colors. Take an inclusion-minimal pair color A=h(ab) with these two properties. Pick c∈W with A not contained in h(c). Then D=h(abc) is nonempty and strictly inside A, and cannot be a pair color since both properties pass to nonempty subsets. The colors h(ac), h(bc) both differ from A. If they differ from each other, the preceding fixed order works.

Suppose then h(ac)=h(bc). Choose i∈D. Some pair uv has a color containing A and different from A and h(ac), by the property of A. Interchange a,b if needed so a is neither u nor v. With i fixed present ask a. If a is absent ask b,c in fixed order. If present ask u,v in fixed order. The omission sets of the leaves are

    a, ab, ac, abc, ∅, u, v, uv.

The indices all avoid i since i survives the relevant omissions. All rows contain D, including h(uv) because it contains A. The three pair colors are distinct and D is not a pair color. The top and three representative singleton-input rows are distinct from each other and from the others by incomparability of representative rows. This is the required subtree at i, a contradiction.

**No equal class can cover B.** Suppose at a center p there is a nonempty set J⊆W−p with h(pq)=A constant for q∈J and with the intersection of h(t) over t∈{p}∪J missing B. Choose such a class of maximum size. Then A misses B. Pick z∈W with A not contained in h(z), necessarily outside {p}∪J. For every q∈J the colors h(zp),h(zq) both differ from A. They must equal each other since otherwise the triangle zpq would be rainbow with triple row inside A. This gives a larger class at z, with members {p}∪J and still missing B in the intersection, a contradiction.

The three representatives already chosen to miss B now complete the proof. Their pair colors must be distinct since any equality would give a forbidden class. But their triple row avoids B, also impossible.

## A reduction at arbitrary rank

Let C be any set of at most d labels with H(C)=∅. Suppose for each i∈C one may choose f(i)∈V−C such that i∈H(X) always implies f(i)∈X. This holds if each label in C has at most one minimal triggering input, provided V−C is nonempty, since every such trigger must extend beyond C. Define on V−C

    G(X)=(H(X∪C)−C) ∪ { f(i) : i∈H(X∪C)∩C }.

It is an increasing contraction with loss at most d−|C|, since every set of size d−|C|+1 gives nonempty output. A tiling or input tree of rank k for G lifts, with all labels of C left free. In particular a set C of size d−2 with these dependencies suffices at all ranks when d≥2. This reduction concerns distinct outputs. The decoder can represent survival of f(i) by survival of i, so it gives no direct common-row conclusion.

## Arbitrary interval selections through rank three

Let k=m−d. Choose arbitrary points H(X)⊆Y_X⊆X. For missing N write
C_N=V−H(V−N), E_N=V−Y_{V−N}. Thus N⊆E_N⊆C_N, and C is increasing with C_N proper for |N|<k. For k≤3 we show that some deterministic tree querying exactly k input bits on each path has the E_N at its 2^k leaves pairwise distinct, where N consists of the answers absent. Each leaf is a coordinate d-cube and the designated row is its upper endpoint. No consistency of the Y choices or agreement with positive answers is required.

At rank zero there is nothing to do. An element of C_empty can be removed throughout, by restricting N to avoid it and deleting it from E_N,C_N. Properness is preserved since the element is in every C_N, and distinct projected values suffice. Thus assume E_empty=∅. More generally, if W has size k−1 and the E_N on its subsets are all distinct, choose a outside C_W, query a first, and in its present branch ask the elements of W. All these colors avoid a. On the absent branch apply the smaller-rank claim with E'_{N}=E_{N+a}−a and similarly C'. All those colors contain a. This suffices for k=1 and k=2.

At k=3 suppose no such W exists. Thus whenever E_i and E_j differ, E_{ij} is one of the two. Make a directed graph on the distinct singleton colors E_i. Draw U→W if some representative u with E_u=U lies outside W. No loops exist and opposite arcs are impossible. Otherwise their representatives i,j would have E_{ij} different from both E_i,E_j. Every two distinct colors have a common predecessor by choosing one representative i,j of each and taking u outside C_{ij}. There are at least two colors by properness of C_i. Hence each vertex has at least three predecessors. Indeed its nonempty set of predecessors induces a digraph with every indegree positive, so it contains a cycle of length at least three. In particular there are at least seven vertices.

No four vertices cover all arcs. Otherwise take a vertex cover B of size four. For any b in B and w outside B, a common predecessor lies in B since the exterior is independent. Every b thus has positive indegree in B. Some b has exactly one incoming neighbor z in B by the internal degree sum of at most six. Then z beats every outside vertex as well as b. This contradicts its indegree being at least three.

Choose any c, then y outside C_c and v outside C_{cy}. Thus E_{cy}=E_y differs from E_c, and D=E_{cyv} differs from both since it contains v. Choose z outside E_c with singleton color different from E_y and D, by the three predecessors of E_c. Then E_{cz}=E_z. Choose an arc E_x→E_b avoiding the four colors E_c,E_y,E_z,D, using a representative x outside E_b. This is possible by the cover result, and E_{bx}=E_x. Finally choose a with singleton color outside these six, using the seven vertices. Use this input tree.

* Ask c. If present ask b, followed by a when b is present or x when b is absent.
* If c is absent ask y, followed by z when y is present or v when y is absent.

The labels on each path are distinct. The colors are ∅, E_a, E_b, E_x on the first branch and E_c,E_z,E_y,D on the second. These are pairwise distinct by construction, as claimed. The label v may recur on a different path.

## Limits of two simpler choices

On seven labels modulo 7 let i beat i+1,i+2,i+4, and return every selected label beating another selected label. This tournament has loss one. A natural input tree orders all labels once and always asks the first unasked member of H(X), with X the complement of the absent answers so far. It can ask six questions by the loss bound. Yet every order gives duplicate output values on the upper endpoints. By rotation one may start with 0. The [finite check](../results/omission_rank_tiling.py) tests all 720 remaining orders. In 630 cases the collision already occurs with at most one positive answer. In the remaining 90, at most three suffice. The [successful ordered scan](2026-12-14-omission-order.md#the-algorithm-and-proof) checks whether deleting the next label would lose a previous positive answer and can skip it.

Even asking a **fixed subset** of k−1 labels on just the positive branch can fail to distinguish its endpoints. Use the tournament modulo 11 with winning offsets 1,3,4,5,9. Every two vertices have two common victims, by counting the ordered differences of these offsets. A fixed positive branch at rank ten leaves two labels a,b always present, including the root. At the two endpoints using a,b and one common victim the row is {a,b} in both cases. Compare the common-victim argument in the [projection examples](2026-12-14-omission-coatom.md). The loss-one forced tree still works.

## Checks and scope

[Program](../results/omission_rank_tiling.py) · [Results](../results/omission_rank_tiling.txt). The common-row counts use all contractions through four labels and a separate set of six-label cases. The size-threshold examples have a direct check for 2≤d≤5 and 3≤k≤7. The tree search checks distinct endpoints directly. For the arbitrary-point argument a seven-label input uses no pair with four different colors on its subsets. All computations are finite controls. Neither a duplicate in a particular tree nor the absence of any such tree would establish a small image.

**Open.** At arbitrary rank does each set B of at most k−1 labels miss a successful minimal row? The version with B empty already suffices for the all-rank conjecture. A positive answer for all maps at the least failing rank gives a label appearing in at least 2^(k−1) large rows. Restricting to inputs missing it supplies 2^(k−1) further outputs including the empty one after reset.
