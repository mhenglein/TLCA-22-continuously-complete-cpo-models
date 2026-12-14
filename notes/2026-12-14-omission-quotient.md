# When can two outputs be identified?

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

## A finite alternative

Let |V|=m=k+d, with k≥2. Work with an increasing contraction H losing at most d labels, reset to ∅ on inputs of size at most d. The nonempty outputs are the [omission sets](../research/approaches/A040.md#target-and-route) in the uniform problem. Keep the partition of the inputs into fibres of H. A relabeling assigns a single new output to each fibre, still increasing, contractive and nonempty on inputs larger than d. This suffices for the loss bound, since any set of d+1 labels lost together would have empty output. The small inputs keep their common empty output. Several fibres may be given the same output.

On nonempty rows put R≤S if there is a path from R to S using steps H(X) to H(X+i). Allow zero steps, ignore loops and use only inputs of size at least d+1. This is a partial order since every step strictly increases the output by inclusion. A path may continue from **a different input** giving the same row. This order can have fewer comparisons than inclusion of the sets themselves. Define

    U(R) = ⋂ { X : R≤H(X) }.

This contains R and increases with R. It is the greatest relabeling. Indeed monotonicity of a relabeling is precisely monotonicity on this order, and contraction then requires its value at R to lie in every indicated X.

For each minimal row A choose one label i_A∈U(A), and put

    L(R) = { i_A : A minimal and A≤R }.

For these choices the allowable relabelings retaining i_A at each A are exactly the increasing selections from the intervals [L(R),U(R)]. Both endpoints themselves give relabelings. Every relabeling arises for some choices.

**Merger test.** For fixed choices two distinct rows R,S can be identified by such a relabeling if and only if

    L(R)⊆U(S)    and    L(S)⊆U(R).

Necessity follows from the intervals. For sufficiency use L elsewhere and add L(R)∪L(S) throughout the union of the upper sets of R and S. The result stays in the intervals and takes the same value at R and S. Without fixed choices the test just asks that each minimal row below R or S have U(A) meeting U(R)∩U(S). The label for each such row can be chosen independently.

## What this forces at a first failure

Suppose the uniform bound fails. Choose the least failing k, then the fewest labels m, then the fewest nonempty outputs q<2^k−1. The next claims use these minimality assumptions, and do not assert the existence of such a failure. Every relabeling as above still fails and must be injective on the q rows.

Recall the [singleton reduction of C020](../research/claims/C020.pdf#page=4). For clarity, every such map has every singleton as a row. Otherwise, if {i} is missing, on V−i use H(X+i)−i. This is still nonempty at size d, with at most q nonempty outputs and rank k, contradicting minimality of m. Here d≥1 since d=0 gives the identity. Moreover H(V−i)=V−i for every i. In fact if j≠i were missing there, then j could survive only when i was present. Adjoining i to all rows containing j and leaving all others unchanged would give another valid contraction with no singleton {j}, again impossible.

Write A_i for {i} and B_i for V−i. Each A_i is minimal. There can be no other minimal row, since a label in it would permit its merger with the corresponding singleton. Also U(A_i)={i}, since the greatest relabeling must still have every singleton and it can only attain {i} at A_i. The choices of i_A are thus forced. One has

    L(R) = {i : A_i≤R},         U(R) = {i : R ≰ B_i}.

For the upper identity, if some input above R lacks i, extend it to V−i. The converse uses that input V−i itself. Thus **every singleton A_i reaches every B_j for j≠i**, by paths in the actual transition order. In particular L(B_j)=B_j.

All [L(R),U(R)] are pairwise disjoint. In fact adding the empty row with interval [∅,∅] keeps them disjoint. This follows from the merger test and minimality of q. At a cover R<S there is a single step H(X)=R, H(X+i)=S, since a longer path has an intermediate row. The loss bound for L and contraction for U give

    |U(S)−L(R)| ≤ d+1.

On any collection of rows with upper endpoints inside a set W, the sum of 2^(|U(R)|−|L(R)|) is at most 2^|W| by disjointness. These are intervals of possible **relabelings of rows**. The [interval-packing counterexample](../research/claims/C025.md) concerns the different intervals [H(X),X] indexed by inputs.

The one-label question admits an exact formulation in this order at a first failure. For every i,

    |{R : A_i≤R}| ≤ |{R : R ≰ B_i}| ≤ 2^(k−1)−1.

Here count only nonempty rows. Indeed the greatest relabeling still has q rows. Restrict to inputs avoiding i. This gives a rank-(k−1) problem and hence at least 2^(k−1)−1 nonempty rows there. Every such row lies below B_i in the transition order. Subtract from q. Thus every row incomparable with B_i costs one of the same positions as an occurrence of i in the contraction image, even if the old row did not contain i.

## When an omission has to pass between inputs

We can also minimize the sum of the output sizes over all inputs. Then at each individual input X of size at least d+1 its row must be inclusion-minimal among the nonempty rows contained in H(X) and including the union of the outputs on immediate predecessors of X. Otherwise change just that input to a smaller such row, preserving contraction and monotonicity without increasing q. In particular every (d+1)-set has a singleton winner. Every singleton output occurs only on this layer by the loss bound.

Fix i≠j. If no (d+1)-set avoiding j gives the singleton {i}, there must be a row Y with all the following properties.

* It contains i, omits j and has size at least three. The set Y−i is missing from the image.
* Some input X avoiding j gives Y. On the immediate predecessors of X there are at least two different nonempty rows, none containing i, and their union contains at least two labels of Y−i.
* There are also inputs Z⊊Z′ both containing j with i∈H(Z)⊊H(Z′)=Y. One can take |Z′−Z|=1.

Indeed choose Y minimal in the transition order among the rows above or equal to A_i having an input avoiding j. There is at least B_j. By the assumption Y≠A_i since any occurrence of {i} forces that singleton on every (d+1)-subset of its input. The assumption also rules out |X|=d+1. Take X inclusion-minimal among its inputs avoiding j. Every immediate predecessor has nonempty output strictly below Y. Since the least relabeling has no larger sum, it agrees with H everywhere, so any row containing i lies above A_i. No immediate predecessor can therefore return i. If the union of their outputs were itself a row, one could reduce the output at X. This proves the second assertion and also excludes Y−i by the same reduction. On a path from A_i to Y take the last step Z to Z′. Then Z contains j by minimality of Y, as required.

In particular, if at a minimized table no row of size at least three without j can occur both with and without j in the input, then for **every** i≠j some (d+1)-set avoiding j has winner i. There is a further restriction on Y. Every input giving Y loses strictly fewer than d labels. Otherwise deleting i from such an input would force the output Y−i by size and monotonicity.

### Which singleton wins are necessary?

For |T|=d+1 put

    C(T) = T ∩ ⋂_{t∉T} H(T+t),       C⁺(T) = T ∩ ⋂_{t∉T} U(H(T+t)).

Both contain the chosen winner. The following statements separate three uses of minimality.

1. Even before minimizing the sum of sizes, for **each i** there is a T with C⁺(T)={i}, provided all (d+1)-sets have singleton outputs. Indeed use the greatest relabeling on all larger inputs. At size d+1 choose any singleton from C⁺(T), avoiding i if possible. This uses at most q rows, since all singletons were present and stay fixed in the greatest relabeling. The singleton {i} must still occur. Its input has size exactly d+1 by the loss bound.
2. At minimum sum, for **every cover of A_i** in the transition order, say A_i<R, some T with C(T)={i} has H(T+t)=R for some t. Reroute every optional i win on the (d+1)-sets to another member of C(T), leaving all larger inputs unchanged. This preserves the sum, so the least relabeling of the new table is still the table itself. In particular A_i still reaches R. The transitions among nonsingleton rows have not changed, and all transitions from A_i now form a subset of the old ones. A path from A_i to R must therefore be a single step. Its source is as claimed.
3. For a prescribed i we can even arrange that **every** win by i at size d+1 has C⁺(T)={i}. After minimizing m and q, first minimize the number of inputs whose output contains i, then the total sum of sizes. Local reductions to smaller rows and the least relabeling are still valid. Use the greatest relabeling on all coordinates *except i*, keeping i exactly where it occurred, and change any optional singleton i win. This is a relabeling on larger inputs since taking the union with all additional allowed labels other than i preserves monotonicity. It could only decrease the number of inputs returning i, strictly if a win could be changed. This proves the assertion for the prescribed label. There is no simultaneous choice claimed in this last part.

Here a win means the singleton actually returned at such an input.

## Removing a label while preserving specified coordinates

The following optimization works on an individual H, without minimality. Suppose d≥1. Choose a label i and a set J⊆V−i of possible replacement labels. Write W=V−({i}∪J). On the new ground V−i take inputs X of size at least d. Keep the trace

    C_X = H(X+i) ∩ W.

We seek an increasing nonempty output contained in X with exactly this trace, hence of the form C_X∪B_X for B_X⊆X∩J. Reset to ∅ on smaller inputs. This gives a rank-k test on m−1 labels, since every d-set now has a survivor. Here “rank-k” means the required lower bound on rank.

Call X with C_X=∅ a source. A solution exists exactly when every source meets J. Indeed B_X=X∩J then works. Equivalently J must meet T−i for every (d+1)-set T with H(T)={i}. For if a source missed J, then H(X+i)={i}, hence |X|=d. Conversely a T violating the requirement supplies such a source.

**Exact minimum.** Partition each group of inputs with the same C_X into classes, including the empty-trace group. Use directed steps by input inclusion and allow jumps in both directions within a class. A partition is admissible if for each source some one label of J belongs to every input reachable from that source, including itself. The minimum number of nonempty outputs is the least total number of classes in an admissible partition.

Indeed a solution partitions by equal output. Each source has a nonempty B_X and any member persists along all the steps and jumps. Conversely for each source choose a common label and add it at every reachable input. The resulting B_X are permitted, increasing and constant on each class. They can give even fewer outputs if classes coalesce. This proves equality of the two minima.

At the first failure above **any** admissible partition requires at least 2^k−1 classes by minimality of m. In particular starting with equality of H(X+i) and only splitting these classes requires at least

    Δ + q − |{H(X+i) : |X|≥d}|      additional classes,   Δ=2^k−1−q.

Thus the lower bound includes all rows that disappear on fixing i present. Allowing arbitrary splits and recombinations within each trace group still requires at least 2^k−1 classes in total.

### One possible replacement gives a minimum cut

Take J={j}. Return to the first failure hypotheses. Let q be the number of nonempty rows, Δ=2^k−1−q≥1. Suppose i≠j and every (d+1)-set returning {i} contains j.

For each A⊆W=V−{i,j} let m_A count original nonempty rows in the four-element block A, A+i, A+j, A+i+j. Thus m_∅=2+1_{ {i,j} is a row }. There must be at least

    Δ + m_∅−1 + Σ_{nonempty A} max(0,m_A−2)

different nonempty A such that **A+i is the only row of its block**, and is attained both on inputs containing j and on inputs avoiding j. In particular there are at least three such isolated rows, since the block W has at least the two coatoms and the top. Each lies above A_i in the original transition order. We also obtain paths using disjoint sets of jumps.

Write R_X=H(X+i). Seek outputs

    K(X)=C_X ∪ ({j} if b(X) else ∅),

where b is an increasing bit. Require b=1 on sources with C_X=∅, and b=0 on targets j∉X. These classes are disjoint. Indeed if a source avoided j it would give the singleton i on X+i and hence on a (d+1)-subset avoiding j. Every such b gives an increasing contraction of rank k by resetting below size d. The number of nonempty outputs equals the number c of different C_X, plus one for every nonempty block A on which b takes both values.

Use directed edges X→Y for inclusion, and allow jumps between any two inputs of the same nonempty C-block, in either direction. Splitting a block costs one and disallows all its jumps. The minimum possible number of split blocks equals the minimum cost to separate the sources from the targets. Indeed any b produces a separator, and conversely after a separation take the indicator of reachability from the sources. The latter has a constant bit on every uncut block. Equivalently, the minimum cut counts a maximum packing of source-to-target paths sharing no jump block. To see this, use one directed unit-capacity arc per nonempty block, with arcs in from and out to all inputs there. Give the source, target and inclusion arcs capacity greater than the number of blocks. Cutting all block arcs works since inclusion cannot remove j. Then integral max-flow/min-cut gives exactly the stated packing.

By minimality of m every such K has at least 2^k−1 nonempty rows, so this packing has size at least

    2^k−1−c ≥ Δ + Σ_{A:m_A>0} (m_A−1).

Discard every path using some jump block with m_A≥2. Each such nonempty block can discard at most one path. The number left is at least the claimed bound. On each remaining path the original rows R_X increase by inclusion and are unchanged across jumps. Hence the initial row must be {i}, as j cannot survive to the target. The first jump to a j-free input necessarily has an i-containing row and has nonempty C-block with no second row. Its two inputs therefore witness the assertion. More precisely all jump blocks on each remaining path have this uniqueness, and are disjoint from the jump blocks of all the other remaining paths.

The cut description remains exact without assuming minimality or that all singletons occur, whenever the two forced bit classes are disjoint. Its lower bound uses the first-failure assumption.

Every resulting terminal row has size at least three, because a singleton A would itself be a row, violating uniqueness of A+i in its block. The terminal rows need not individually be minimal in the transition order among i-containing rows attainable without j. The earlier argument about immediate predecessors applies separately to a minimal such row.

The direct dependency assumption cannot hold when a pair {i,j} is realized *on layer d+2*. Delete j from that input and its (d+1)-subset must give i. In particular [C030](../research/claims/C030.md) condition 2 at t≥2 rules out such dependencies. It is important not to transfer that condition to a smallest failing table without justification.

## A six-label check on the distinctions

Use labels 1,2,4,8,16,32 and encode each subset by its sum. With d=2 take the following table in order of input from 0 to 63.

    0 0 0 0 0 0 0 4 0 0 0 8 0 8 4 12
    0 0 0 1 0 4 16 21 0 16 2 27 8 28 30 31
    0 0 0 1 0 32 2 39 0 32 32 41 8 41 46 47
    0 16 2 19 4 52 22 55 8 56 42 59 12 61 62 63

All singleton and coatom rows occur. Here L(R)=R everywhere, the intervals are pairwise disjoint, no single input can move to a strictly smaller permitted nonempty row in the image, and every label has a forced win for C. Yet the only wins for 1 on triples occur at 19 and 35, both containing 2. The step from 35 to 43 gives the rows 1,41. One can continue from input 45 with row 41 and avoid 2. Its facets return 8 and 32, but their union 40 is absent.

The stronger C⁺ condition fails for 1. Changing just input 19 to return 16 preserves the image and permits a merger. Indeed then change 35 to return 32 and 51 to return 50. This loses rows 1 and 19 and gains just 50. For the original table the minimum cut at i=1 and j=2 has size six. There are 15 different traces on the four remaining labels so the optimum when preserving these traces is 21 nonempty rows. The original has 26 nonempty rows against a target of 15. This is only a separation between tests.

A certificate for the cut uses inputs X after fixing 1 present. The sources are 18 and 34. In each of the following paths take one inclusion step followed by a jump. The last input avoids 2. The jump blocks listed on the right are distinct.

    18 → 30 → 28       28
    18 → 50 → 48       16
    18 → 54 → 52       52
    18 → 58 → 56       56
    18 → 62 → 60       60
    34 → 42 → 44       40

Conversely, take the bit to be one precisely on the inputs containing 18 or 34. The only nonempty blocks split by this bit are the six displayed.

## Checks and remaining question

[Script](../results/omission_rank_quotient.py) · [Output](../results/omission_rank_quotient.txt). Use `python3 -B results/omission_rank_quotient.py` with assertions enabled. For all reset tables with k≥2 through three labels and all 64 four-label tournaments, the script compares the merger predicate with direct enumeration of assignments to fibres using the original input constraints. The second part compares all partitions with direct increasing output choices after removing a label on the 64 tournaments and all 81 single-winner triple systems on four labels, taking unions of wins. All choices of i and J are included. For a single possible replacement it separately enumerates cuts. The six-label table checks the two optimizations indicated above. No search limit or random seed enters the checks.

**Open.** In the setting of the [one-label problem](../research/approaches/A038.md), can one choose i and a set of replacements so that the required number of classes is at most q? This would contradict minimality of m. Even the case where all wins for i require the same j needs a bound on the possible number of paths through distinct groups of inputs. No smaller model minimum or universal bound follows just from these necessary conditions.
