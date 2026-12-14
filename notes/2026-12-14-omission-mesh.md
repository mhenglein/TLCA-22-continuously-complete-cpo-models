# A topological one-label theorem

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

Let Q be a finite family of nonempty sets ordered by inclusion, with top V. Suppose a rank-k assignment is supported in Q, meaning an antitone map h on the subsets S of V of size ≤k−1 with ∅≠h(S)⊆V−S and h(S)∈Q. Take k≥1. The following conclusions apply to Q itself. Taking Q to be the image bounds the actual number of different outputs. In the [original problem](../research/approaches/A040.md#target-and-route) take h(S)=H(V∖S). If the original ground set is larger than h(∅), keep the entire image as Q and restrict the inputs to the new ground set h(∅). Every row lies in this top. Necessarily the new ground set has size at least k, since otherwise one could input all of it.

**Theorem.** Suppose the upper interval of each member of Q is a lattice. Then Q has at least 2^k−1 elements, and at least k labels occur in at least 2^(k−1) members each. This includes images that are lattices after adding ∅. The lattice operations need not be union and intersection. Equality is attained by all nonempty subsets of a k-set.

The main step produces nonzero homology above particular rows even without the lattice assumption. With that assumption a theorem of Meshulam gives the count. The stronger guess that **every** minimal row in the argument has a large upper interval fails for genuine assignments at each k≥4.

## A trace obstruction, no lattice assumption

Work over the rational field with augmented oriented simplicial chains. For any finite nonempty set Y take C_j(Y) on its (j+1)-subsets in the full simplex on Y. On a poset use chains on the order complex, oriented by increasing order. Call F carried on Q when it is an augmented chain map to the full simplex, the identity in degree −1, sending any flag to a chain on its maximum.

Set n=k−1 and first assume k≥2. No such F can be zero in degree n. In fact if F_n=0, compose the subdivision map on the (n−1)-skeleton D of the simplex on V with the chain map induced by h on nonempty faces (reversing order, repeated vertices give zero), then with F. This augmented endomorphism of D has zero diagonal in every nonnegative degree. In a flag of nonempty faces making up the subdivision of a face X, all image vertices miss the first face of that flag, so no chain it gives contains X as a simplex. On the other hand every (n−1)-cycle maps to zero. Its image after the first two maps is a cycle in Q, so it bounds there by coning to the top, and F vanishes on that filling. Lower augmented homology of D is zero by coning. Thus the alternating sum of traces on homology vanishes whereas on chains it is −1 from the augmentation. This is impossible since splitting a finite chain complex into homology and cancelling boundary pairs gives the same sum.

Take an inclusion-minimal upward subfamily R of Q still having no such F zero in degree n. The empty family allows such a map, so R retains the top. At least k different labels are needed to meet all its minimal members, since otherwise choosing such a label in each member would give a simplicial map using at most k−1 labels, zero in degree n. In particular the union of these minimal members has size at least k.

## What is forced above every minimal row?

Suppose k≥3. For each minimal A of R choose any label a∈A and write U={Y∈R:Y>A}. Then for some n-set T⊆V−a the complex of

    M={Y∈U:T⊈Y}

has nonzero reduced homology in degree n−2=k−3. Here is an explicit extension argument for this assertion.

Take F on R−A zero in degree n. On (n−1)-flags σ in U keep from F(σ) only faces not containing a, giving c(σ). For each n-set T avoiding a its coefficient c_T is an ordinary (n−1)-cocycle vanishing on flags in M. Indeed it is zero unless the flag maximum contains T, and F(∂τ)=0 on n-flags. If every displayed homology vanishes, then c_T=δb_T for some (n−2)-cochain vanishing on M, since U is a cone with top V. More explicitly take any primitive on U, whose restriction to M is closed. By the vanishing in degree n−2 this restriction is a coboundary, using reduced cochains, including constants at degree zero. Subtract the coboundary of an extension by zero of its primitive. These cochains b_T together give b on (n−2)-flags with b(σ) a chain of dimension n−1 on max σ avoiding a, and b(∂τ)=c(τ).

Extend F to flags starting in A by coning to a, with the cone vertex first. Send A to a, and for τ in U put F(A*τ)=a*F(τ) below degree n−1. At degree n−1 add ∂(a*b(τ)) to the same formula. These are carried and commute with boundary. Set F to zero on new n-flags. This works since at any such flag A*σ the image of the boundary is

    F(σ) − a*F(∂σ) − ∂(a*c(σ)) = ∂(a*F(σ)) − ∂(a*c(σ)) = 0.

Use zero in all higher degrees, as is allowed also for the old F. This contradicts the minimality of R.

## Counting

The interval above A is unchanged in R. If it is a lattice, so is {A,V}∪M, since M is a downset strictly between them and meets below the top are preserved. Roy Meshulam’s [Theorem 1.1, On the Homological Dimension of Lattices](https://meshulam.net.technion.ac.il/files/2021/05/orde211_final.pdf) gives at least 2^(k−1) elements in this lattice. Each contains a. This proves the occurrence estimate for every label in every minimal member of R. Rational nonvanishing implies integral nonvanishing by clearing denominators. The proof of the lattice bound in the cited paper also works directly over a field. In a smallest lattice with the required homology, choose an atom and a coatom incomparable with it. Such a coatom exists since otherwise joining with the atom stays below the top and contracts the proper part. Deleting the atom leaves a lattice, so minimality and the link sequence force nonzero homology one degree lower strictly above it. The dual argument applies to the coatom. The two resulting closed intervals are disjoint, giving the bound by induction starting at rank one.

At k=2 each minimal member of R is strictly below the top since at least two labels are needed to meet them all. This gives two occurrences per label in them. At k=1 the top is enough.

For the total count, use induction on k. For k≥2 fix one of the labels a just obtained and consider h(S+a) on the ground set h({a}), for |S|≤k−2. It is supported in the interval of all rows of Q contained in h({a}). This interval again satisfies the upper-lattice assumption. By induction it supplies at least 2^(k−1)−1 rows avoiding a. Add the rows containing a. The assertion follows.

## A one-label test without the lattice assumption

For k≥3 consider all A∈Q for which the preceding homology test succeeds for each a∈A. Here one uses U={Y∈Q:Y>A}, since it is unchanged for the minimal members of R. These candidate rows need at least k labels to meet them. Each has at least 2k−2 rows above it including itself. Indeed nonzero reduced homology in degree j of an order complex requires at least 2j+2 vertices. Take an induced subcomplex minimal with this property. At j=0 two vertices are necessary. For j≥1 deleting a vertex and using the link sequence gives nonzero reduced homology in degree j−1 in its link, and at least one other vertex is outside the link since otherwise the complex is a cone. Now apply this at j=k−3 and count A and the top as well.

Keep only candidates with fewer than 2^(k−1) rows above them, counting the row itself. Each of these has a nonlattice upper interval. If t labels suffice to meet all these small candidates, then **at least k−t labels meet the absolute omission bound**. Indeed every other candidate consists of labels meeting it, so these labels together with the t meet all candidates. At a failure of the absolute one-label bound there must therefore be small candidates requiring at least k labels to meet them.

## Why one cannot simply count every upper interval


The next examples show that a minimal member of R can have a small upper interval even within an actual image. They preserve the full count and plenty of high labels.

### The obstruction

Start with the boundary of the simplex on k vertices W, including two distinguished vertices b,c. Subdivide the edge bc once by a new vertex a. Keep the larger incident faces as individual cells with this edge subdivided on their boundaries. There are two kinds of proper cells.

* all old nonempty proper subsets of W except bc, with a adjoined to those containing both b and c,
* the three additional cells a, ab, ac.

Inclusion of the vertex sets gives their face order. Adjoin a top. The resulting family R has 2^k+1 members. The upper interval of a has just 2^(k−2)+2 members, namely a, ab, ac, all old higher faces on bc, and the top. For k=4 these are a, ab, ac, abcd, abce and the top. This interval fails the lattice condition since ab and ac have incomparable minimal upper bounds.

The proper order complex is a subdivided (k−2)-sphere. Concretely triangulate each old face by coning its already triangulated boundary to a new central point, treating the broken edge as its two separate segments, each with a central point. The simplices are precisely the flags. Its oriented fundamental chain is a cycle with nonzero coefficient on every top flag, and deleting any vertex of this triangulation removes every nonzero top cycle. Indeed adjacent coefficients are determined up to sign and the top flags are connected by adjacency across ridges, as is seen in this triangulated sphere.

For the actual-image realization below labels b,c and all other old labels have extra copies in some rows. These copies do not alter the order. Project the copies back to their originals and a to b. Every proper cell and all its subcells project inside a proper old face. Under any carried chain map the fundamental cycle has the same projected image as under an ordinary selector, since a carried homotopy comparing them can be filled within these faces. In degree k−2 the difference on cycles is a boundary in the old boundary complex and hence zero. A selector prioritizing original vertices in a fixed order gives nonzero image. In the facet missing b the only subdivision is the usual barycentric one, and exactly one flag there maps to the whole facet. No other flag can contribute that face, as its largest cell misses some other old label even after projection.

Thus no carried map on R can be zero in degree k−1, by coning that cycle to the top. On deleting any minimal row, the proper part has no (k−2)-cycles. Here is the extension detail. Use an ordinary selector on the remaining proper part and set r=k−2. Map cones from the top over flags of dimension below r−1 by coning in the full simplex. For every (r−1)-chain z that is the boundary of an r-chain u in the remaining proper part prescribe the image of the cone over z to be the image of u. This is well-defined by absence of r-cycles. It has the required boundary since z is a cycle. Extend linearly on a complement by filling the required boundaries in the full simplex. Now every cone over an r-flag has boundary mapping to zero, so one may send all chains of dimension k−1 and above to zero. Restriction also works on any smaller subfamily. This proves inclusion-minimality among upward obstructions.

### Exact assignment realizing R inside its image

Make a class C_i of 2k labels at each i∈W, including i and a distinguished copy i′. Add a to the ground set V as a separate label. In R decorate every non-singleton proper cell other than ab and ac by replacing its old members i by whole classes C_i, leaving a unchanged. Keep all singletons and both new segments unchanged, and take the top to be V. Comparisons are unchanged, by examining the original labels and a.

For an omitted set S of size at most k−1, put D equal to its classes, counting the extra label a as class b. Let J=W−D. Use these outputs h(S).

* If S is empty, use V.
* For 1≤|S|<k−1, return the decorated proper face of J, except that J={b,c} gives just {b′,c′}. Here |J|≥2.
* For |S|=k−1 with only one class j omitted, distribute these choices surjectively among the rows in R inside the decorated facet of W−j. Each such row is available because the facet avoids the omitted class, including a when j=b. There are at least binom(2k,k−1)≥2^k+1 choices of S at each class for k≥4, for example by the starting value 56 and the ratio greater than two.
* For other |S|=k−1, return the singleton of a distinguished copy i′ for some i∈J.

The outputs are nonempty and avoid S. They are antitone. Before the last step this is inclusion of the corresponding cells, with the exceptional pair of copies contained in every possible earlier face. The special pair occurs only at |S|=k−2 among these steps. At the final step a one-class input sees only its own facet earlier, and a distinguished singleton lies in every earlier output. All proper rows of R occur, as each belongs to some facet. The only extra image rows are the pair of copies and singleton copies, none of which contains an original label or a. Hence R is an upward subfamily of the actual image. In particular the label a has exactly 2^(k−2)+2 occurrences there.

For the contraction on subsets X of V use h(V−X) when |V−X|<k, and empty otherwise. This is increasing and contained in X. Its loss is at most |V|−k since any |V|−k+1 lost labels would have nonempty output on their own. The construction is consequently a genuine auxiliary obstruction, with total image exceeding the conjectured lower bound. It leaves open the weaker requirement of enough frequent labels somewhere among the minimal rows.

## Checks and next question

Run `python3 -B results/omission_rank_mesh.py` with assertions enabled. [Code](../results/omission_rank_mesh.py) · [Output](../results/omission_rank_mesh.txt).

* Enumerate all distinct positive-rank assignments through four labels by resetting the small inputs of increasing contractions. The maximum loss of the reset contraction is precisely m−k. Check the counts, lattice criteria and the necessary candidate tests on 5,975 assignments, giving 1,993 distinct pairs of image and rank. At four labels 1,584 assignments satisfy the local lattice assumption even though the image with bottom is not a lattice.
* Test also all 1,024 tournaments on five labels, with H returning all pair winners and k=4. Of these, 544 fail the local lattice assumption. The candidate checks use reduced homology over the two-element field. The trace and extension arguments work over this field as well, and the field version of the lattice bound was explained above.
* Build the last construction at k=4,5 with smaller class sizes 6,7 respectively, checking capacity directly. The code checks all short inputs and immediate inclusions, containment of all required rows, upward closure and counts. On the proper cells it lists flags, tests the boundary matrix modulo two and checks the unique contribution to the chosen old facet. The counts of a are 6 and 10 where the targets are 8 and 16. This refutes the proposed auxiliary conclusion only.

**Question, since answered negatively.** Must at least one minimal member of some such R have an upper interval with 2^(k−1) or more rows? This would give the required label. A negative answer to this sufficient test alone would leave the full count undecided.

**Follow-up.** [Every candidate interval can be exponentially too small](2026-12-14-omission-candidates.md), including the interval of every minimum of every such R. The trace, the necessary transversal condition and the theorem under the lattice hypothesis are unchanged. The remaining question concerns labels that occur in rows across several of these intervals.
