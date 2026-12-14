# How many ranks can projection lose after fixing one omission?

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs and finite controls

Let H be an increasing contraction on subsets of m labels, losing at most d, with k=m−d. In the [one-label question](../research/approaches/A038.md) we seek 2^(k−1) distinct outputs containing the same label i. Their complements are the extensive outputs below the coatom V−i, the set missing just i. Could those outputs alone contain a copy of a rank-(k−1) problem after dropping coordinates? That would allow induction at the preceding rank.

**Projecting can lose the full d ranks at every label simultaneously.** With every singleton occurring, the best projected rank is always at least k−1−d. The examples attain this lower bound, even in the interior regime of C030 under the parameter restrictions below. They also obstruct adding projected counts after several adaptive questions. A more general monotone map of the rows succeeds on the same examples. Their actual counts exceed the conjectured bounds.

## The smallest example used here

Use V=ℤ/7, the tournament i→j when j−i∈{1,2,4}. Every vertex has three victims and three beaters. Every two vertices have exactly one common victim and exactly one common beater, since the six ordered differences from {1,2,4} are precisely the six nonzero residues.

For each input X take H(X) equal to the members of X beating someone in X. At most one selected label fails, and singletons fail. Thus the rank is k=6. Put C(T)=V∖H(V∖T). In the short assignment (|T|<6) C is increasing, extensive and proper, fixes ∅ and all singletons, and attains every coatom, since every label occurs alone as a pair winner.

Write F for the full image of H. For each i put F_i={Y−i:Y∈F, i∈Y} on V−i. This is complementary to the actual C values below the coatom V−i.

**No coordinate projection of F_i can supply the values of a rank-five increasing contraction, for any i.** In fact monotonicity of that contraction can be dropped if loss at most the ground size minus five is required on all inputs.

On all six residual labels a rank-five map must lose at most one. Use the input J consisting of the three labels beating i. No row i+Z, Z⊆J, |Z|≥2 occurs. Indeed i needs some t that it beats, and since t is absent in the row it must lose to all of i+Z. But i and t have only one common beater. Thus the input J is impossible.

On five residual labels the map must be the identity. Let r≠i be the label dropped and let z be the common victim of i,r. Write B for the three beaters of z. Neither B+z nor (B−r)+z occurs in F. Indeed a row of either kind would need a further selected t beaten by z to make z survive. This t is absent from the row so must lose to all of B−r. But z and t have only one common beater. Thus even dropping r does not realize the trace specifying i present, z present and the other present labels exactly B−{i,r}. Projection onto fewer than five labels cannot work either.

This is an obstruction to direct compression by projection, even if the assignment can choose its inputs witnessing the projected values arbitrarily or take only some values. It does not obstruct arbitrary nonlinear recodings or using several different projected maps and adding counts. In fact there are 100 rows and each i has 51 occurrences against a target of 32. A nonempty row occurs if it has no tournament sink or has a common victim to adjoin. This gives all singletons and pairs. The beaters of any vertex form a directed triangle by rotation from {3,5,6}. Hence the realized triples are exactly the 14 cyclic ones, since each of the 7 sources of outdegree three gives three transitive triples. Of the 35 four-sets just the seven sets consisting of a vertex and its beaters have a sink, and no four-set has a common victim. Larger sets have no sink. The layer counts are 1,7,21,14,28,21,7,1 and the incidence total is 357, equally shared by rotation.


### Ordering the observed labels also has a limitation

Consider just the outputs from inputs of size d+r. They have at least r members. If in some order their first r members included all r-subsets of a k-set, this would prove a count of at least binom(k,r) on that input size. Even for the seven-label example with r=3 such an order need not exist.

Indeed put the dropped label u last, which cannot spoil any successful triple on the other six. Let x be the last of those six, and z the common victim of x,u. Form the triple consisting of z and the two beaters of z other than u. It contains x. Only u could come after x. But neither this triple nor its union with u is an output, by the preceding five-label argument. There are in fact 35 different outputs on the 35 four-element inputs. A numerical lower bound on each layer would still be possible.

## Products, arbitrary large rank and arbitrary large one-loss examples

For a row family F containing ∅ let g(F) be the maximum rank of an increasing contraction on any coordinate set U with all values in F projected to U. One has g(F×G)=g(F)+g(G) for disjoint coordinate sets. For the upper estimate take any witnessing map on U⊔W and fix W entirely present, projecting its output to U. This contraction has an empty input A of size at least |U|−g(F) since the lost part of any input is empty. Similarly choose B⊆W of size at least |W|−g(G) by fixing all of U present. The original contraction is empty on A∪B by monotonicity. This proves the upper bound, and products of maps attain it.

The tournament family has g(F)=6 (it is not the full cube) and g(F_i)≤4. Products of t copies thus have rank 6t but for every i their positive rows have g at most 6t−2. If desired reset through size t. This only removes rows. Each singleton still occurs by adding arbitrary one-point losers on all other blocks to its own winning pair, and all one-label complements are retained. No new projected certificates result. Thus even normalized short assignments with every coatom need not admit the proposed one-step projection at arbitrarily high rank.

Lastly any tournament on 4q+3 vertices with exactly q common victims and q common beaters per pair and outdegree 2q+1 works for q≥1. The first obstruction uses 2q selected beaters against a possible q, and the second after dropping r uses 2q against q as well. No existence theorem is needed for the product examples above.

## Sharp obstruction at every loss

In fact direct projection can lose the **entire d extra labels** in the exponent, for every d≥1, at arbitrarily large ranks. This is the largest possible gap. For any H as above with every singleton occurring after reset and m>2d+1, let F_i be the positive image at i with i removed. Then always

    g(F_i) ≥ k−1−d,        k=m−d.

Indeed choose a witness P of size d+1 with H(P)={i}, reducing any larger witness containing i to this size if needed by taking a (d+1)-subset with i. This reduction uses nonemptiness of the output above size d. Use the projection T↦H(P∪T)∖P on V−P. Its loss is at most d and all of its values lie in the projection of F_i.

Here are normalized examples giving **equality at every i**, including after reset, with no free (k−1)-set and all coatoms occurring. In fact their coordinate projections fail even if the new outputs can be chosen independently subject only to the pointwise loss and containment bounds. All labels nevertheless reach the actual omission count with room to spare.

### Clusters and forbidden labels

Fix d≥1 and take N vertices, called clusters, with N arbitrarily large. Give them colors modulo d+2 with class sizes differing by at most one. For the existence argument in this section take N divisible by d+2. Choose a tournament on these vertices with the following properties.

1. Every set of at most 2d clusters has a common beater outside it.
2. For distinct a,b, there are at least 4d choices of c in the color following a such that a→c→b.
3. Every cluster has at least N/4 beaters.

Such tournaments exist for sufficiently large N at each fixed d. For a uniform independent orientation, fixed nonempty s-sets in (1) fail with probability (1−2^(−s))^(N−s), and there are at most (2d+1)N^(2d) candidate sets. The empty set is trivial. For a,b in (2) at least N/(d+2)−2 independent candidates each succeed with probability 1/4. The probability of fewer than 4d successes is bounded by a fixed polynomial in N times (3/4)^(N/(d+2)−2−4d). Multiply by at most N² ordered pairs. Finally, for a vertex with r beaters, E[2^(−r)]=(3/4)^(N−1), so the probability of r<N/4 is at most 2^(N/4)(3/4)^(N−1). The three union bounds tend to zero.

Each cluster a consists of d actual labels Z_a={(a,j):1≤j≤d}. Let V be their disjoint union, m=Nd. Write U_a for the union of all clusters beaten by a. For i=(a,j) mark as forbidden for i the set B_i of the labels (c,j) with a→c and c in the color following a. Thus B_i⊆U_a and two different labels in Z_a have disjoint forbidden sets.

On a (d+1)-set S call a selected i=(a,j) eligible if

* S misses B_i, and
* S contains a member of some cluster beating a.

Always at least one selected label is eligible. There are at least two represented clusters. If a represented cluster beats all the others, set its labels aside. There is at most one such cluster and at least one cluster remains. Every remaining label meets the second condition in the original set S. No remaining label forbids any of the set-aside labels. Among the remaining labels draw arrows from a label to its forbidden labels. Each step advances color by one modulo d+2. There is no directed cycle on at most d+1 labels, so some remaining label has no outgoing arrow. This proves eligibility.

On X return the union H(X) of all eligible labels on all (d+1)-subsets of X. This is an increasing contraction, zero through size d and losing at most d labels, since d+1 lost labels would include a winner. If b→a then H(Z_b+i)={i} for each i in Z_a. The b labels have no selected beater, while i has one and forbids none of Z_b. Thus every singleton occurs at size d+1 and every one-label complement is its own output by (3), for N sufficiently large. On the C side these are the coatoms and fixed singleton inputs. For any S of size d+1, a cluster beating all represented clusters exists by (1). Its labels all fail on their respective single additions to S. Thus no (k−1)-set is free.

### No projection at greater rank

Fix i=(a,j), and any set R of r labels omitted from V−i in a projection. Put W=V−({i}∪R). To beat rank k−1−d=m−1−2d, a contraction on W must have loss **strictly less than 2d−r**. This is impossible by dimension if r≥2d. In the other cases we give one input X⊆W for which no Y=H(T) containing i can have

    Y∩W ⊆ X,        |X∖Y| < 2d−r.

For r<d use X=B_i−R. Every label t in any other cluster b≠a selected in T survives. Indeed (2) gives at least 4d distinct labels in B_i lying in clusters beating b. Fewer than 2d of these are removed by R or missing from Y, so at least d of them are in T. Together with t they certify its eligibility, since none are forbidden for t.

Any t≠i in Z_a selected in T also survives. As i is returned there is a selected label u of a cluster beating a. Use t,u and any d−1 selected members of B_i. The sets B_i,B_t are disjoint, u lies outside both, and u supplies the required beater. Here |B_i|≥4d by (2). Consequently every selected label other than i survives, so T⊆X∪R∪{i}. But eligibility of i requires d other labels outside B_i, and at most r<d are available. This is impossible.

Now let d≤r<2d. By (1) choose a cluster b beating all clusters represented in R+i. Take

    X = (Z_b∪U_b)∩W.

Every t∈T outside Z_b∪U_b must survive. Indeed write c for its cluster. By (2) applied to b,c there are at least 4d labels in U_b in clusters beating c. At most r+1 labels are hidden, and at most 2d−r−1 more are missing from Y. This leaves at least 2d selected labels, so t is eligible with any d of them. The containment condition forbids such a t, since R+i lies in U_b. Thus T⊆Z_b∪U_b. But then no member of Z_b can be eligible at all, while the whole of Z_b belongs to X. This loses at least d≥2d−r, a contradiction.

These cases prove g(F_i)=k−1−d for every i.

### Actual image

For fair independent input bits, a selected i∈Z_a survives whenever any full cluster beating a is selected. Therefore

    Pr(H(X)≠X) ≤ m(1−2^(−d))^(N/4) < 1/4

for all sufficiently large N at fixed d. The fixed inputs alone give more than 2^(m−2) distinct values containing each i, meeting the desired 2^(k−1) lower bound. This refutes a one-coatom proof by a single coordinate projection of its actual rows. It makes no assertion against more general recodings, unrestricted sums across projections, the image count, the occurrence conjecture or the model conjecture.

### The same equality for one winner per (d+1)-set

Keep d fixed and replace 4d in tournament property (2) by M=⌊√N⌋, larger than 4d. The same proof works. The factor for fewer than M successes is at most M·N^M(3/4)^(N/(d+2)−2−M), whose logarithm is negative linear in N up to o(N) terms.

Choose one eligible winner independently and uniformly on each (d+1)-set, and again use the union of the prescribed winners on subsets. The witnessing inputs Z_b+i already have a unique eligible winner. Thus the image lower bound, normalization and lack of free sets remain unchanged. To check the obstruction we ensure just the following two types of successful tests.

* For each ordered i∈Z_a,t∈Z_b with b≠a, choose M members of B_i lying in clusters beating b. Partition as many of them as possible into disjoint groups of size d. On adjoining t to each group, t is eligible. Require at least 2d+1 of the groups to choose t.
* For i,t distinct members of Z_a and u in a cluster beating a, take disjoint groups of size d−1 from M members of B_i. On adding t,u, the label t is eligible. Again require 2d+1 successful groups. This test arises only at d≥2.

Within each test at least ⌊M/d⌋ independent trials each have success probability at least 1/(d+1). The probability of at most 2d successes is bounded by (2d+1)·N^(2d)·(d/(d+1))^(⌊M/d⌋−2d). There are at most m²+m³ tests. Thus one choice of winners satisfies them all.

The first and second tests replace the two visibility steps for r<d. Fewer than 2d helper labels are lost or hidden, so some successful group remains entirely selected. For r≥d use the first test with any i′ in the newly chosen cluster b and t outside Z_b∪U_b. Its helpers lie in U_b, and at most 2d of them could be lost or hidden. Again t survives. This proves the same obstruction for a union of single winners.

## Adaptive queries followed by projections

The obstruction also applies to **adding the counts after any bounded number of adaptive membership queries** on the positive branch. Fix any positive integer L. The same construction can be required to satisfy the following statement on every nonempty trace family. Let P be the labels required present in a row, D the labels required absent, with P,D disjoint, h=|P∪D|≤L, 1≤p=|P|. Let F(P,D) consist of the traces of those actual rows on the remaining m−h coordinates. Then

    g(F(P,D)) ≤ k−h−max(0,d+1−p).                                 (*)

For this paragraph g is the same maximum over contractions with values in projected rows, including when ∅ is unavailable in the original trace family. Projecting to zero labels is always available when the trace family is nonempty.

Use tournament property (1) through size L+2d and require at least L+2d+1 successful disjoint groups in each single-winner test. Both changes merely replace constants at fixed L,d. For the proof of (*) write e=max(0,d+1−p) and suppose a projection drops r more labels R. To exceed the bound one needs r<d+e and fewer than d+e−r losses on every input to the projected map.

First consider e≤r<d+e. Choose b beating all clusters represented in P∪D∪R. Use the input X consisting of Z_b∪U_b on the displayed labels, i.e. the labels outside P∪D∪R. Suppose the displayed row lies inside X and loses fewer than d+e−r labels of X. At most h+d+e−1≤L+2d−1 labels in Z_b∪U_b are hidden or missing. Any selected t outside this union must therefore survive by the first single-winner test with i′∈Z_b. Since it would be displayed outside X this is impossible. So Z_b itself is lost, losing d≥d+e−r.

For r<e fix i∈P and take X the displayed part of B_i. The same estimate on hidden or missing B_i members now lets the two tests for r<d in the original proof force every selected t≠i, including any among D. This requires that no label of D was selected in the witnessing input. Outside B_i the input can contain only P and R, together of size p+r≤d. Thus i cannot survive, as required.

The same argument for e=0 in the first case works for P=∅ as well and gives g≤k−h, including for the original row family with h=0. In particular the original family certifies exactly rank k. These bounds do not need the monotonicity of a new contraction witnessing g, since they rule out even one of its input requirements.

Now fix i required present. Ask up to L−1 further distinct questions adaptively, each about membership in an actual row. At each leaf seek to lower-bound the number of remaining rows by 2^s via a single projected rank-s assignment. For every leaf with h total questions including i, its proposed contribution is at most 2^(k−h). Count empty leaves as zero. These upper bounds sum to 2^(k−1) in a full binary tree. But on the path answering no to all further questions (*) saves a factor of 2^d, so the sum is strictly below the desired 2^(k−1). The same bound applies if one first tries to prove the full 2^k count on both branches.

In more detail, for n≤min(d,L−1) further questions the total on the positive branch is at most

    ∑_{j=0}^n binom(n,j) 2^(k−1−n−d+j) = 2^(k−1−d) (3/2)^n.

One may expand the numerical upper bounds to a complete tree of height n, since the sum of the two children's upper bounds is at least their parent's. At n=d this gives the ratio (3/4)^d. Without restricting the type of row partition, at least 2^d positive parts would still be necessary since each part separately has g≤g(F_i).

One can take L=⌊(log₂ N)/2⌋ at fixed d as N tends to infinity. Indeed with s≤L+2d the common-beater failure probability is at most exp(−(N−s)2^(−s)), exponentially small in √N, versus exp(O_d((log N)²)) candidate sets. For the winner-group tests use L+2d instead of 2d in the tail sum with ⌊√N⌋ candidate labels. The factor becomes exp(O_d((log N)²)) and the decay is exponential in √N.

## All three C030 conditions at once

More precisely take constants c,α>0 with 2c+α<1 and any sequence d=d(k) tending to infinity with d≤c log₂ k. For every sufficiently large k the single-winner construction works at m=k+d with all three conditions of C030, Definition 1.1, and the adaptive obstruction (*) through L=⌊α log₂ k⌋ questions.

Take N=⌈m/d⌉ clusters, all full of size d except possibly one smaller nonempty cluster. Its labels use initial indices 1,…,s with s<d. Color the full clusters as evenly as possible modulo d+2, and use any color on the smaller one. In the existence proof require all candidate common beaters, intermediate clusters and counted beaters to be **full**. For (1) through s=L+2d, a fixed s′≤s test fails with probability at most exp(−(N−1−s)2^(−s)). This exponent in absolute value is at least a constant times k^(1−α−2c)/log k. The number of tests is at most exp(O((log k)²)). In (2) there are at least ⌊(N−1)/(d+2)⌋−2 eligible independent candidates, so the previous tail estimate with M=⌊√N⌋ still tends to zero even after summing over ordered pairs. Indeed M log N=o(N/(d+2)). In (3) requiring at least N/4 full beaters costs at most N·2^(N/4)(3/4)^(N−2). For the single-winner choices, the negative logarithm from the independent trials is of order at least √N/(d(d+1)), dominating both the logarithm of the number of choices and the O((log k)²) logarithm of the tail prefactor for at most L+2d successes. The eligibility proof used only that clusters have size at most d. Wherever a whole d-set Z_b is used we now explicitly choose b full.

Write t=⌊d/130560⌋, g=⌊√d⌋ as in [C030](../research/claims/C030.pdf#page=2).

* For |S|≤34t every label outside S has some entire beating cluster still present. Thus H(V−S)=V−S.
* For each 1≤|T|≤t choose a full b beating all clusters represented in T and also an extra cluster avoiding T, using (1). Then H(Z_b∪T)=T by the sole-winner certificates on Z_b+i and the inactivity of Z_b. Put W=V∖(Z_b∪T), so |W|=k−|T|. Adjoining a label of the extra beaten cluster keeps Z_b inactive. No outside label can be in every resulting row H(Z_b∪T+w), w∈W, since |W|≥2. Their intersection is therefore exactly T, which is the required union identity on C.
* For |S|=d+g, a cluster beating all the represented clusters exists by (1). Any label of that cluster fails on addition to S. This excludes a free set of size k−g.

Finally m(1−2^(−d))^(N/4)=o(1). Almost all inputs are fixed, so each label meets the actual target, even after discarding the two thin boundary layers in C030. This is a failure of projection methods in the normalized class and gives no counterexample to the conjecture.

If only a deficit δ≤d−1 is wanted below k−1, one may replace d in the final deficit of (*) by δ and use e=max(0,δ+1−p). The second case still gives p+r≤d and the first case uses at most L+d+δ represented clusters. For the no-free condition also ensure coverage through d+g clusters. Thus for d≤c log₂ k with any c<1 one can obtain a fixed positive fraction of d as deficit, by taking α small enough and δ=⌊βd⌋ with β>0 small enough that α+(1+β)c<1.

## Further compression by grouping labels

The obstruction persists if disjoint groups of labels may be merged and counted by **any** Boolean rule on each group sending the empty selection to 0 and the full selection to 1. It also persists when an arbitrary family of possibly overlapping nonempty groups is used with the rule “at least one selected”. The latter includes the usual compression by a list of covered sets on the extensive side, since a set fails to be fully included precisely when some member survives on the complementary side.

To see this, in the adaptive construction strengthen tournament coverage through L+4d clusters and require L+4d+1 successful helper groups. At fixed d,L there is no problem making these changes. In the C030 version use 4c+α<1 instead of 2c+α<1. In a fixed trace P,D, suppose q=m−h−r new coordinates are proposed, with loss less than d+e−r as before. For disjoint groups let clean coordinates be exactly the singleton groups and put aside the other groups and unused labels. At most 2r old labels are put aside, since a group of size s≥2 costs s−1 in the deficit r. In all tests specify inputs on clean coordinates only. Any actual row lifting a legal response must be incomplete on each nonsingleton group, so among the old labels put aside at most r can occur in the row.

For overlapping groups with the “at least one selected” rule, assume the new ground set has minimum size at the proposed rank. Every new coordinate must have some old label belonging to its group alone. Otherwise drop that coordinate and always supply it in the input of the new contraction before projecting it away in the output. No output can be that singleton, so any input whose projected output is empty gave an empty output before projection. The maximum size of an empty input drops by at least one, preserving the rank. The projected output law uses precisely the remaining groups. This proves the assertion using monotonicity of the new contraction.

Choose one such private old label per coordinate. There are r remaining old labels. For each remaining label belonging to any group, select one such group and forbid its coordinate in the tests, leaving all other coordinates clean. Put aside the r remaining labels and the private labels of the forbidden coordinates. Again at most 2r old labels are put aside. Since every forbidden coordinate is absent in the response, only remaining labels in no group at all can occur among the old labels put aside, so at most r occur. On every clean coordinate the response agrees exactly with its private bit.

In either case use the previous two tests restricting to the clean coordinates. When e≤r, choose b beating the clusters of P,D and all old labels put aside, at most L+2r≤L+4d represented clusters. For each test at most h+2r+(d+e−r−1)≤L+4d of the targeted helper labels can be put aside, fixed or missing from the response. The same visibility proof applies. For r<e the witnessing input can still only use at most p+r≤d labels outside B_i since all selected labels must be visible in its actual row. For e≤r all of Z_b is clean and lost. Both are contradictions. The grouped tests therefore have the same sharp deficit. This does not handle arbitrary monotone encodings across groups or a possible proof exploiting small image size before applying the compression.

## An injection into a single layer

Let W have n labels, let a be an extra label, and let R be a family on W+a containing both T and T+a for each T⊆W outside a family B. Suppose B lies in the union of q cubes 2^D with |D|≤b. If b<L≤n and

    q (1+b/L)^n ≤ binom(n,L),                                      (1)

there is an increasing encoder f:2^(W+a)→2^W, f(X)⊆X, such that the image f[R] is the entire cube.

Indeed, the bad sets T∈B can be assigned distinct L-sets Y_T⊇T. Send one unit from each such T equally to all its L-supersets. At any fixed L-set, the mass received is at most

    q Σ_{s=0}^b binom(b,s) / binom(n−s,L−s)
      = q / binom(n,L) Σ_{s=0}^b binom(n,s) binom(b,s) / binom(L,s)
      ≤ q (1+b/L)^n / binom(n,L) ≤ 1.

This gives the neighbor inequality for every subfamily, so the ordinary finite marriage theorem gives the assignment. Since L>b, all the Y_T are good and hence belong to R.

For good T put Y_T=T+a. We have Y_T⊆Y_U only if T⊆U. Indeed two bad sets have equal-length and distinct codes unless equal, a good code cannot be inside a bad code, and the two other cases follow from T⊆Y_T and Y_U=U+a for U good. Thus

    f(X) = ⋃{T : Y_T⊆X}

is increasing, is contained in X and satisfies f(Y_T)=T on the chosen rows. This encoder does not amount to restricting the coordinates of the row.

For example b≤0.55n and log₂ q=o(n) suffice for all large n by taking L=⌈2n/3⌉. Indeed 1+b/L≤1.825 while binom(n,L)^(1/n) tends to 3/2^(2/3)>1.88 by the binomial entropy estimate.

## Positive rows of the cluster examples

Apply this with two fixed distinct labels i,a on a ground set of m=n+2, and R the actual positive rows H(X) containing i, with i deleted. Suppose for each t of the m labels there is a set G_t⊆W−t, of size at least 0.47n, with the following property. If a selected input has t and at least l members of G_t then t survives, with l=o(n) uniformly in t.

Take B to consist of T having fewer than l of some G_t. Each other T gives both fixed inputs T+i and T+i+a. The bad sets lie in cubes supported on W−G_t together with at most l−1 further labels, so b≤0.53n+l and

    q ≤ m Σ_{j<l} binom(n,j) = 2^o(n).

Thus the encoder gives the full (m−2)-cube from the rows containing i, for each i. This can encode a rank-(k−1) assignment at any d≥1. As an image lower bound under the displayed neighborhood condition it is unnecessary, since the good inputs alone already make almost all inputs fixed.

For the examples returning all eligible winners, require the random tournament to have at least 0.48N full beaters per cluster instead of N/4. This is available by the ordinary binomial tail bound and union over N vertices. For each t take G_t to be the labels of all beating clusters, omitting i and a. Now l=d suffices. Any d of these labels together with t witness eligibility, since t forbids none of them.

For the random single-winner version keep the same G_t before omitting i,a, and set l=⌈(log₂ m)^3⌉, with d=O(log m). When d=1 a label together with a beater is itself the unique eligible winner. For d≥2 each fixed l-subset of beating labels has probability at most

    (1−1/(d+1))^binom(l,d) ≤ exp(−binom(l,2)/(d+1))

of failing to give a d-subset on which t wins on addition. The trials in one test are independent because they concern distinct (d+1)-sets. Here d≤l−2 eventually. Taking a union bound over at most m^(l+1) tests still gives a probability tending to zero, since l/(d+1) grows faster than log m. Thus these tests can be added to the earlier construction, with each G_t then excluding i,a. The same examples therefore exhibit both the maximum deficiency d of coordinate compression and no deficiency at all for unrestricted monotone recoding.

At Paley 7 there is a simple nonlinear recoding as well. For i=0 merge any of the three pairs {4,5}, {2,6}, {1,3} by AND, leaving the other four bits unchanged. This realizes all 32 outputs, with corresponding rotations at each i. In contrast none of the 1,344 five-group OR tests realizes 32, as checked in the checks below. Such AND mergers need not work on the large examples, where the grouping obstruction applies.

## A general limitation of the encoding question

An arbitrary row family R on s labels has an antichain of size at least |R|/(s+1) by taking one cardinality layer. If this number is at least 2^r, assign the patterns of r bits to distinct chosen antichain elements, extending monotonically by the same union formula. This argument requires no containment of encoded bits in the original row. The preceding injection is stronger in that respect.

Consequently full arbitrary monotone encoding can always reach rank within log₂(s+1)+1 of the logarithm of the actual number of distinct rows. In the C030 setting with d≫log k, an encoder of rank k−o(d) would already suffice via the amplification argument. The coatom construction above does not prove an encoder theorem on sparse near-minimal image families.

## Checks and remaining question

Use `python3 -B results/omission_rank_coatom.py` with Python 3.11 or newer and assertions enabled. [Code](../results/omission_rank_coatom.py) · [Exact output](../results/omission_rank_coatom.txt). There is no random search, solver or timeout.

For seven labels the code checks every coordinate projection for every required i, even allowing the responses to individual inputs to be chosen independently. It also constructs an increasing witness at rank four. The five-coordinate OR tests suffice alongside the ordinary six-coordinate projections by the private-label argument. A second construction checks all 5,040 orders for the prefix test. They give either 18 or 19 triples on the initial six labels, against 20 required. The 14-label example tests the eligibility rule and the stated local properties. It does not meet the large tournament hypotheses.

At d=2 a concrete tournament on 223 clusters checks those three hypotheses for the version retaining all eligible winners. The arcs are given by nonzero square differences modulo 223. To check common beaters it suffices to test four-cluster sets containing 0 and 1. Indeed orient an arc from a to b in the set and apply the permutation x↦(x−a)/(b−a). This preserves arcs because b−a is a square. Color is relevant only to condition 2, tested separately on every ordered pair. This is a check of the hypotheses on clusters. No enumeration of subsets of the 446 labels is used.

The asymptotic examples are proved by existence arguments. No such argument requires a numerical cutoff for the unresolved spectrum. Is there a way to find enough distinct positive rows in a family whose **entire** image is smaller than 2^k, without relying on projecting a single lower-rank problem?
