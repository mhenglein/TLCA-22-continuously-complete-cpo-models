# Counting the colors on one layer by exterior projection

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

Let m=k+d and 1≤r≤k. On V of size m give every r-set R a color E_R containing R, with

    ⋃_{R⊆S} E_R ≠ V whenever |S|<k.                                  (1)

Colors here are subsets of V. Must at least binom(k,r) different colors occur? In the [input-layer problem](2026-12-14-omission-layers.md) one can take E_R=V−H(V−R), or any set between R and this set. Conversely the map C(S)=S∪⋃_{R⊆S} E_R for |S|<k, reset to V thereafter, is increasing and extensive with proper values on short inputs. For the size bound, the number of extra labels in the unreset formula is at most d. Otherwise adjoining all its missing labels gives full value before size k. Thus (1) tests exactly the integral point-cover question for inputs of size m−r when r<k. A choice of points meeting all the intervals yields these colors by taking complements. Conversely the color complements are such points for H(X)=V−C(V−X). The endpoint r=k needs only one color.

A positive answer just at r=⌊k/2⌋ for all ranks k≥2 would settle the model conjecture by taking products, as in the input-layer note. The same suffices with a subexponential loss. We test a stronger algebraic statement. It holds through loss two, but its restriction to ordinary coordinates already fails at loss one.

## Two tests

For each distinct color E form a row

    χ_r(E) = ∑_{R⊆E, |R|=r} e_R

in the exterior power of the m-dimensional coordinate space, using increasing coordinate order. We also test the **other side** using χ_r(Y_X), one row per different choice of a point Y_X between H(X) and X on |X|=d+r. These two tests concern different layers in general. In either test replace e_i by vectors in dimension k, applying the induced map on wedges. Ask for row rank binom(k,r), the whole exterior power. This implies the count. Generic rank means the rank over the rational function field in independent entries of the projection matrix, over the specified ground field. It is enough to exhibit one specialization, even over an extension field, since a nonzero minor at that specialization is not the zero polynomial.

A [forced tree of depth k](2026-12-14-omission-tree.md) proves both generic rank assertions over any field. On the color side take leaves with exactly r no answers, using as R the set of no answers. The corresponding E_R contains the no labels and avoids the yes labels. On the other side take leaves with exactly r yes answers, using as X the complement of the no answers. Each point Y_X contains the yes labels and avoids the no labels. This follows by monotonicity, since the forced witnesses omit all no labels. In both cases there are binom(k,r) leaves and the first differing answer distinguishes the rows.

For the rank, specialize the root label to the last basis vector and all others generically to the first k−1 coordinates. The rows avoiding the root span the part of degree r in those coordinates by induction. Modulo this part, the rows containing the root project, up to signs, to the rows of degree r−1 on removing the root. To avoid an ordering issue over fields of odd characteristic, in this argument work first in characteristic two, where there are no signs. The two nonzero minors hold simultaneously over the rational function field. The boundary cases of degree zero or full degree have one row with enough labels. A nonzero determinant polynomial modulo two also gives a nonzero polynomial in characteristic zero.

In odd characteristic use a separate change of sign on the projections of the labels preceding the root **in the second branch's minor**. Indeed moving the root to the front of a wedge gives one factor of −1 per such label. This replaces the second determinant polynomial by a sign substitution in its variables and preserves nonvanishing. Therefore the two minors are again simultaneously nonzero. The [loss-two theorem](2026-12-14-omission-tree.md) applies for d≤2. The absence of a forced tree in general does not refute the rank questions.

## A common spectral criterion in characteristic two

Suppose d≥1. Make a directed graph on r-sets by the following rules, choosing one side throughout.

* For colors use vertices R with E_R≠R. Use only (r+d)-sets X **unequal to every color**. For each such X draw all arrows R′→R between vertices contained in X.
* On the other side use vertices R unequal to every Y_X. Use all (r+d)-sets X. Draw R′→R between vertices contained in X whenever R′ meets X−Y_X.

Loops are allowed. For each strongly connected component D look at all X supplying an arrow inside D, and at the differences X−R for those arrows R′→R. **If the union of the differences misses a label for every D, the generic rank is full.** The missing label may depend on D. In particular it suffices that all vertices of D contain a common label.

To prove this, choose the kernel of projection spanned by d generic vectors a_i. Let Δ_J be their minors on d-sets J. A functional annihilating the projected rows pulls back to an alternating r-form α with all contractions by the a_i zero. We show that it vanishes. Only vertices can have nonzero coefficients α_R by the unit rows.

Let β be the wedge of the sum of all coordinate d-forms with α. For |X|=r+d,

    β_X = ∑_{R′⊆X, |R′|=r} α_{R′},
    (∑_J Δ_J) α_R = ∑_{X⊇R, |X|=r+d} Δ_{X−R} β_X.                   (2)

Indeed apply all d contractions to β. Only the term applying them all to the first factor survives, while the coordinate formula gives the right side. On the color side β_X=0 for X itself a color. On the other side one can remove from the first sum the terms with R′⊆Y_X, since their sum is zero. Thus in (2) the equation at R uses only the indicated arrows.

Among the components with a nonzero coefficient choose a source in their induced acyclic graph. The equations there express a nonzero vector as an eigenvector with eigenvalue ∑_J Δ_J. By hypothesis all entries of the matrix on the right are independent of some one column t of the generic vectors. The eigenvalue is transcendental over the field of the remaining columns, since the coefficient of the first entry of column t is a nonzero sum of distinct minors there (one at d=1). This contradicts the characteristic polynomial.

For d=1 this gives a direct proof on both sides. In the color graph each vertex R adds a unique t. On an allowed X containing R this t must be outside X since otherwise E_R=X. Every vertex in X adds the same t by (1) and the extra-label bound, also valid at |X|=k since only one outsider then remains. At r=k the only possible X is V itself and no vertex with an added label can occur on an allowed X. Thus t stays constant throughout a component and never occurs in the differences. On the other side an arrow requires X to lose one t. Every vertex inside X contains t, since X−t is the excluded row Y_X. It loses t under H by monotonicity. Since losses are unique when present, the same t works throughout that component. Isolated vertices with no arrow need no argument.

### A smaller witness suffices

One can use a different projection for each component. Instead of requiring a missing label it suffices that for each D the list of differences X−R on internal arrows misses **one d-set J**. Indeed the determinant of (∑ Δ)I minus the right-hand matrix on D is a polynomial. Set the columns of J to the standard basis, and all other columns to zero. The only nonzero minor is Δ_J=1, so the matrix whose determinant is tested is the identity. All these determinants are therefore nonzero over the common field of generic vectors. For instance D may have a transversal of size at most d. Then any d-set extending that transversal is unavailable as a difference.

More generally any choices of linear combinations of the rows may be subtracted from the incidence rows χ_r(X) when expressing β_X. Delete as vertices any R whose unit vector is already in the span of the rows. Draw an arrow R′→R for X⊇R if the new expression for β_X uses R′. Use only the remaining vertices. This gives exactly the same argument with an arbitrary constant coefficient on each arrow. The component matrix at the above specialization need only have I minus that matrix invertible. For instance it is enough that the internal arrows with X−R=J form an acyclic graph, even if they exist. Ordering those vertices topologically gives a strictly triangular right-hand matrix. The choice of expressions must be fixed before forming the graph, since omitting intercomponent dependencies could invalidate the source step.

These specializations certify nonvanishing generically. They need not give one coordinate projection working for the whole problem, as the following examples show.

For the next two refinements require that every retained term R′ in an expression for β_X lies in X, as holds when using only rows supported inside X. For a fixed d-set J every internal arrow with X−R=J and R′≠R goes from a vertex meeting J to one avoiding J. Thus it is enough to exclude **self-arrows with X−R=J** in the component. The arrow choices may even be made separately for each target R and X, since only that entry of (2) is being rewritten.

Here is a recursive version. Split into strongly connected components first. With d=0 require no loops. Otherwise for each component choose one label t. Delete all vertices containing t and arrows with t outside X. On the remaining arrows replace X by X−t. Recurse on the smaller ground set with d−1, again splitting into components. Use coefficient one on every drawn arrow, keeping distinct X separate.

Success implies generic invertibility. Indeed specialize one kernel vector to the coordinate t and the other d−1 to generic vectors off t. All minors vanish except those using t, which reduce to the indicated smaller minors. The scalar on the left specializes to the smaller nonzero scalar. Rows containing t thus have just this scalar on the diagonal. After those rows and columns are removed the remaining matrix is the smaller system. Splitting components factors its determinant as before. At d=0 only loops are possible, and the loop-free matrix is the identity. This proves the implication recursively. The smaller systems are purely algebraic. They need not arise from actual assignments.

For a strict improvement over the missing-label criterion take m=5,d=2,r=2 with labels the bits 1,2,4,8,16. On the triples in increasing mask order choose the winners 4,8,8,2,1,4,4,8,8,8. Take the union of the winners in each input. The four-element inputs then give 14,5,9,12,14. On the point side a single component sees all pair masks as differences except 18, and 18 occurs on no arrow. The missing-pair criterion succeeds.

## No full coordinate minor for 3≤r≤k−2

Let m=k+d, d≥1, k≥5, 3≤r≤k−2. Give each r-set R a color E_R containing R. Require ⋃_{R⊆S}E_R≠V for |S|<k. There are such examples for which **every** k-set T has two equal columns in the full matrix [R⊆E] with rows the distinct colors E and columns all r-subsets R of T. This holds over any field. In these examples the generic exterior projection still has full rank, and there are at least binom(k,r) colors.

### Six labels suffice

Use three disjoint pairs A,B,C directed cyclically A→B→C→A. Put k=5, r=3. A triple consisting of an entire pair and one label of its successor takes the union of these pairs as color. Every other triple takes itself. On any four labels there are at most five labels in all the colors together. Indeed two entire pairs cannot add an outsider, while an entire pair and two singletons can only complete its successor.

Every five-set contains two entire pairs, say P→Q. The two triples consisting of P and a label of Q each occur only in the row P∪Q, so their columns are equal. There are 17 colors versus the target 10.

### Extension

First use d=1, with f=k−5 free additional labels outside the six. Keep all the outside labels of R unchanged. Apply the six-label rule if the part of R inside the six has size three. In case its size is four and its pattern is **all of A and one each from B,C**, complete B. Do not rotate this four-label rule. In every other case return R itself.

Every added label belongs to a pair represented by just one member in R and preceded by a full pair. For any S, an added label outside S can therefore only complete a pair which is partial in S and preceded by a full pair there. In a directed triangle there is at most one such pair. Thus the union is contained in S with at most one extra label. These colors are actual layer values. For instance set C(S)=S∪⋃_{R⊆S}E_R below k and V from k on.

If T misses a core label then use the two intact pairs and a fixed set F of r−3 outside labels from T. The two columns on the old triples with F appended are equal. The same applies if T misses an outside label and r≤k−3. Indeed any other row containing such a column would have its full pair and a label of the next pair. A color on four core labels uses fewer than r−3 outside labels, while any color starting from fewer than three core labels uses too few core labels.

If T misses one outside label and r=k−2, take all f−1 available outside labels as F. Fix c∈C and use the two columns on A∪{b,c}∪F for b∈B. Their only containing row is A∪B∪{c}∪F. A color from a triple cannot contain this core pattern since it uses only two pairs. Among four-label core patterns the only nontrivial extensions have exactly the required shape.

For d>1 replace any one original label by d labels identified by a projection π to the old ground. Use E_R=π⁻¹(E_{πR}) if |πR|=r, and π⁻¹(πR) otherwise. Every union in question is contained in π⁻¹(C(πS)), so the hypothesis holds. A T with two copies has two equal columns by exchanging those copies and fixing any r−1 other labels. An injectively projecting T inherits the old equal columns since rows projecting to fewer than r labels cannot meet either.

### Why the generic rank survives

In the d=1 construction all columns except the paired ones have their own unit row. Each paired column occurs in exactly its one row as above. The nullspace is spanned by the differences of the two basis vectors of each such pair. For an exterior projection to k=m−1 dimensions take a covector ν with unequal entries on the two members of each core pair, over a sufficiently large field. Use the k-space L=ker ν as the transpose image. In the usual ordered wedge basis, order the members of each core pair consecutively.

No nonzero combination of the indicated differences has contraction by ν equal to zero. For a four-core pair read the coefficient on its common (r−1)-set A∪{c}∪F. Among the paired columns this lies only in those two, so the coefficient in the combination vanishes since the two entries of ν differ. After eliminating all such terms, for a three-core pair read its common (r−1)-set P∪F, again unique to its pair. Thus the nullspace has zero intersection with ∧^r L. Equivalently projecting all incidence rows generically to the exterior power of a k-space gives full rank. For d>1 first specialize by ignoring the extra copies and keeping one representative of each original label. All original rows project correctly, and one can use the preceding argument. This is a failure of the coordinate test only.

### Two coordinate choices for r=2 and d=1

For k≥3 at least **two** different k-sets give full column rank, over any field. Two can be sharp.

Every color has size at most three. For each triple E occurring as a color set P_E={x∈E:E_{E−x}=E}. Call E doubled if |P_E|≥2. Draw a tournament on V in which each z outside a triple E beats each x∈P_E. There is no conflict. If conversely x were outside F with z∈P_F, then V−{x,z} would have its colors covering V. Complete any undecided matches arbitrarily. Every added label x beats at most two labels. For two doubled triples E,F we have P_E⊆F or P_F⊆E, since otherwise there would be a conflict between their respective added labels outside the other triple. Thus any two meet in at least two labels.

Consider T=V−u for an added label u. In a column dependence on pairs of T, a pair R with nonzero coefficient must have a triple as its color and this triple must be inside T. Otherwise its color's trace on T gives the unit row R. Its triple equation gives another supported pair R′ in that triple. If no two supported pairs have the same color, the new added label is outside the old triple and so beats the old added label. Both lose to u. Iteration would give a cycle among at most two labels, which is impossible. Thus omitting u works whenever it meets every doubled triple.

With no doubled triples, this suffices if there are at least two added labels. Otherwise the same proof without the restriction to labels beaten by u works for every omission, since all steps use at most one added label. With just one doubled triple either of its added labels works. With several, choose two, say 123 and 124. Both 1 and 2 are added labels by the containment of one of the P sets in the other triple. Every other doubled triple contains 12 or equals 134 or 234. In the first case alone we are done.

Suppose therefore that 134 also occurs, by symmetry. The fourth triple 234 cannot also be doubled, as each vertex in the four-set would have two wins there. Nor is any doubled triple 12x possible with x outside these four, since it would meet 134 only once. On these six pairs the three doubled triples claim two pairs each, exhausting them. The labels 2,3,4 each beat both added labels of the opposite triple. These are all six wins, so each beats 1 and the three form a directed cycle. All four labels are added. In addition to omitting 1 we can omit 2. The only doubled triple left inside T is 134. Its two pairs involving 1 have unit traces from 123 and 124, and the triple then forces the coefficient at 34 to vanish. Thus no doubling among supported pairs is possible. This proves the two-choice assertion.

For sharpness use 123 on the two pairs 13,23 and 124 on 14,24. Use all other pairs as their own colors, with any number of extra labels. Only 1 or 2 can be added, and each requires the other to be present, so at most one outsider is added. On omitting any label outside 12, at least one of 123 and 124 remains intact and its two assigned pairs give identical columns. Exactly two omissions work.

## Checks and remaining question

[Control](../results/omission_rank_spectral.py) · [Output](../results/omission_rank_spectral.txt). Run `python3 -B results/omission_rank_spectral.py` with Python 3.11 or later and assertions enabled. For each loss d from one to four and m from d+3 through eight the first check uses 36 winner systems, including arbitrary point selections in some trials (seed 625427). It tests all interior layers. The displayed criterion counts concern the original missing-label criterion. Independently the checker appends all contraction equations to the actual row equations using kernel bases [I | B] over the field with 256 elements, modulus 283 in binary polynomial notation. It tries seeds 7028 through 7039 until a full-rank witness is found. The maximum offset needed was one. All 1,728 cases on each side have witnesses. A failed finite search would have been inconclusive. A direct graph check covers the five-label example.

For the coordinate failures the checker tests all layers 3≤r≤k−2, k from five through nine, d from one through three. It builds each incidence matrix, tests every k-set for collisions and checks a full-rank specialization by binary elimination. For pairs it enumerates every color choice at d=1 on four and five labels, pruning precisely the conflicts in the tournament rule. These are 729 and 42,550 valid assignments respectively, each with at least two successful coordinate choices over the binary field. The argument for arbitrary fields is the ordinary proof above. An earlier attempt to finish the pair proof using only unit rows overlooked dependencies between triples assigned to just one pair each. The directed-cycle argument resolves them.

**Follow-up.** [Both generic ranks can fail on the same middle layer](2026-12-14-omission-exterior.md) in characteristic two. The earlier question asked if at least one always attained full dimension. Compare colors at r with points at k−r on the same inputs. Even the weaker count on that layer would suffice. The examples rule out a coordinate proof on the color side alone, and have no adverse implication for actual output counts or represented maps.
