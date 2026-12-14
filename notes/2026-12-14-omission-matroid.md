# A basis on a flag of inputs

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

**Theorem.** Let |V|=k+d with d≥0 and 1≤r≤k. Put a rank-r matroid M on V in which every k-set spans. On each B of size between d+1 and d+r choose any label w(B) in B. There is a flag

    B₁ ⊊ ⋯ ⊊ Bᵣ,     |Bᵢ|=d+i,

on which the r chosen labels form a basis of M.

Consequently if H is an increasing contraction losing at most d labels, choose w(B)∈H(B). There is some X of size d+r with H(X) spanning M, since all r chosen labels belong to H(Bᵣ). The same conclusion holds for **any** choice of points Y_X∈[H(X),X] on this layer. It even suffices to choose one winner in each (d+1)-set and use just the unions of these winners for H. The same M must be used on the entire layer, and X may depend on M.

This is one consequence of compatibility across inputs. The [layer count](2026-12-14-omission-layers.md) asks for binom(k,r) different outputs. Below we show that passing all these basis tests for the family of output rows alone **loses an exponential factor**, even for d=o(k). The assignments in that separation are incompatible with any such H. They leave the count and the [model conjecture](../research/approaches/A040.md#model-scope) open.

## Proof of the theorem

We use the [augmented trace method](2026-12-14-omission-mesh.md). For comparison, [Matroid colorings of KKM covers](https://arxiv.org/abs/2409.03026) studies a related independent choice problem for covers of polytopes. The proof here uses only simplicial chains and the basic rank properties of flats.

A hyperplane is a maximal proper flat, of rank r−1. The hypothesis is equivalent to every hyperplane having at most k−1 elements. Discard loops and use only inputs avoiding them. There are at least d+r nonloops. Indeed a hyperplane contains r−1 independent elements, and its complement contains at least d+1 elements, all nonloops. After discarding loops the complement of each proper flat still has at least d+1 elements. For r=1 take any d+1 nonloops. Assume r≥2 and write U for the remaining ground set.

For W⊆U of size at least d+1 let D(W) be the order complex of the sets B⊆W of sizes d+1 through d+r. Faces are flags of such sets. Its reduced homology vanishes through degree r−2 over any field. Add the larger sets of W in increasing order of size. On adding a set B the newly attached part is a cone on the order complex of the proper subsets of B of size at least d+1. By complementation its base is the barycentric subdivision of a simplex skeleton of dimension |B|−d−2≥r−1. Cycles through degree r−2 bound in that skeleton by coning in the simplex, so the attachment induces isomorphisms on homology through degree r−2 by the relative homology sequence. The final complex has top W. This includes the case when the top was already present.

Suppose no flag works. Let P be the order complex of the nonempty proper flats of M on U. It has dimension r−2, since each strict inclusion increases rank. On the barycentric subdivision of D(U) send each nonempty flag to the closure in M of its chosen labels. This is a nonempty proper flat. Shorter flags have fewer than r labels and flags of length r are assumed to give dependent sets. The map preserves inclusion of flags, so gives a simplicial map

    f : sd D(U) → P.

Construct an augmented chain map G in the other direction, the identity in degree −1, sending each flag F₀<⋯<F_j of flats to a chain in sd D(U−F₀). Work in order of dimension. The already prescribed boundary lies in that same subcomplex by nesting. Fill it there using the homology vanishing above. For a vertex this just needs a nonempty complex. The induction works since |U−F₀|≥d+1 and subdivision preserves homology.

No nonempty flag has a diagonal term under fG. Every flat occurring in the image of the indicated flag contains some label outside F₀, so the original minimum cannot occur. Thus the alternating sum of traces on augmented chains is −1. On reduced homology the composite is zero since it factors through sd D(U), acyclic through the dimension of P. This contradicts equality of the two alternating traces, obtained by cancelling the boundary terms in successive degrees. The theorem follows.

### A consequence for alternating forms

In a k-dimensional vector space choose m vectors u_i with every k independent, over a field admitting this choice. For any nonzero decomposable alternating r-form α, some r labels in the same output Y_X have α nonzero on their vectors. Indeed write α as the wedge of r independent linear functionals and use the rank-r matroid of the vectors of their evaluations on the u_i. Every k-set spans. The theorem gives the required basis determinant.

This tests all decomposable forms on **all** r-tuples in a single output. It does not rule out cancellation when summing over r-tuples. The [exterior rank problem](2026-12-14-omission-spectral.md) tests arbitrary forms against one sum per output.

## All the basis tests can hold with too few rows

Take 1≤d≤k/4. On each of d disjoint five-label blocks use labels 1,2,4,8,16, writing each subset as the sum of its labels. Allow just the following local rows.

    0,   1,2,8,16,   6,9,12,17,18,   11,19,25,26,   23.

The pairs are the five edges in cyclic order 8,1,16,2,4. The triples are precisely the triples of A={8,1,16,2}. The four-set is missing 8. Form the product family F, allowing also every selection of k−4d additional labels. Then |V|=k+d and

    |F| = 15^d 2^(k−4d) = (15/16)^d 2^k.

**For every 1≤r≤k and every rank-r matroid on V with each k-set spanning, F contains a basis.** This simultaneously tests every restriction to W⊆V with |W|≥d+r and hyperplanes of size at most |W|−d−1, by extending the restricted matroid by loops on V−W. Here the family tested on W consists of rows contained in W. This makes no assertion about realizing those rows at inputs contained in W.

### One block

In every matroid on the five labels, some listed row S is independent with closure containing at least four labels. For rank 0,1 or 3 of A just take a basis of A. At rank 4 of A use 23 if independent, and otherwise the independent triple 19, which then spans 23.

Suppose A has rank two. Take any independent edge on the path 8,1,16,2 if possible. Otherwise neighboring nonloops on the path are parallel. There must be a loop and at least two separate runs of nonloops. With one loop the longer run has two elements and includes an endpoint. With two loops at least one nonloop is an endpoint. Thus some nonloop endpoint x spans at least three labels counting the loops. Use x alone if it spans 4, and the listed pair of x with 4 otherwise. In either case the closure has at least four elements. Here 4 denotes the label outside A.

### Combining blocks

Choose S as above on one block. Contract S and delete the rest of the block. The rank drops by exactly |S|, since the retained labels together with S span all but at most one label, and every proper flat misses at least d+1≥2. If the new rank is positive, each new hyperplane lifts to a hyperplane by taking the old closure of its union with S. Indeed it gains |S| in rank, reaching old rank minus one. The lift contains at least four block labels, so the new hyperplane has at most k−5 labels. This is the required bound for k′=k−4 and d′=d−1.

Continue until no blocks remain, then take any basis on the remaining unrestricted labels. If the rank reaches zero earlier, use empty rows thereafter. Successive bases lift by adjoining the chosen independent sets. This proves the simultaneous assertion.

### Realizing the rows without compatibility

One can give **every** input X a row Y_X⊆X of size max(0,|X|−d) with exact image F. Within a block every nonempty input has a listed subset one label smaller. For sizes two and three this uses the four singletons and the fact that every triple contains a cycle edge. Every four-set contains a listed triple. Also every nonempty listed row can itself be reduced by one label to another listed row. Reserve the following realizing inputs, one per local row in the displayed order.

    1,   3,6,9,17,   7,11,13,19,22,   15,23,27,30,   31.

For every product row reserve the product of its realizing inputs with the same unrestricted labels. This prescribes it at an input of size d plus its own size. On any other input make the local choices, using the empty row on empty blocks, and keep all selected unrestricted labels. If too many remain use the single-label reductions until the required size is reached. Thus F on each layer d+r is exactly its r-element part.

Let A(z)=(1+z)^4 and B(z)=A(z)−z². The product rank polynomial is B(z)^d (1+z)^(k−4d). It has middle coefficient at most

    (15/16)^d binom(k,⌊k/2⌋).

Indeed replace A by B one factor at a time. All other factors have nonnegative symmetric unimodal coefficient sequences, and so does their product R. To see preservation, decompose each sequence as a nonnegative sum of indicators of integer intervals centered at its midpoint. Convolving two interval indicators gives a symmetric sequence increasing up to its middle. For j=⌊k/2⌋ the coefficient R_{j−2} is a maximum. Thus [z^j] AR ≤ 16 R_{j−2} and [z^j] BR=[z^j] AR−R_{j−2} ≤ (15/16)[z^j] AR, as desired.

Even when d tends to infinity arbitrarily slowly with d=o(k) the gap is exponential in d.

### The exact failure of compatibility

On **each** layer 2≤r≤k−2 there cannot be a compatible increasing contraction H of loss at most d with H(X)⊆Y_X for all inputs on that layer. In one block use the triple masks 7 and 21. Their only listed pairs are respectively 6 and 17, disjoint. In each other block we can prescribe any capacity j from zero through four. Use respectively one of the masks 4,3,7,15,31, of size j+1, whose maximum contained row size is exactly j. Take identical choices for both inputs and the same unrestricted labels, with the capacities plus the number of unrestricted labels totaling r−2. This is possible up to 4(d−1)+(k−4d)=k−4.

The resulting inputs of size d+r force the stated pairs in the first block, so their chosen rows share at most r−2 labels. Their common subinput of size d+r−1 needs at least r−1 survivors, a contradiction. This applies at the middle layer and explicitly identifies a condition lost by testing only the family of rows.

## A second limit on the flag argument

For a general choice w in the theorem, call an r-set found if it occurs as the r distinct labels on a flag. Could one force the flag to find an edge of **any** nonempty r-uniform hypergraph in which each (r−1)-set occurring in an edge has at least d+1 extensions? A matroid basis family in the theorem has this property, since the closure of any independent (r−1)-set is a hyperplane.

This strengthening would imply at least binom(k,r) different **label sets on flags**. Indeed otherwise one could take a nonzero alternating r-form annihilating the found wedges on m vectors in k dimensions with every k independent. Among all r-sets the nonzero evaluations would form such a hypergraph. A nonzero contraction on r−1 fixed arguments is a linear functional annihilating at most k−1 of the m vectors. At least d+1 extensions would therefore give nonzero evaluations.

It fails at m=9,d=3,r=2. Use labels modulo nine. The [control](../results/omission_rank_matroid.py) gives one chosen member of each four- and five-set as a string of 252 digits in increasing bit-mask order, label zero the low bit. The found pairs are exactly the 18 pairs of cyclic distance three or four. The missing pairs have degree four everywhere. This witness came from assigning a domain of possible labels to each input, deleting choices lacking any compatible choice on a neighboring input and branching on remaining choices. The certificate checks all flags directly without the search. The 18 found pairs still exceed the target 15. In addition, when several flags end at one input many different found sets may be contained in its single output. This test does not refute the layer count.

## Checks and remaining question

[Program](../results/omission_rank_matroid.py) · [Output](../results/omission_rank_matroid.txt). Run `python3 -B results/omission_rank_matroid.py` with Python 3.11 or later and assertions enabled. It generates all candidate basis lists and checks the independent-set augmentation axiom after taking their downward closure. All admissible matroids and all selectors on the indicated inputs through four labels give a successful flag (195,564 combinations at four). Independently all 406 labeled matroids on five elements pass the local fifteen-row assertion. The numerical fractions at larger ranks are exact integer calculations on the product polynomial (1+4z+5z²+4z³+z⁴)^d (1+z)^(k−4d). There is no sampling in the control.

**Open.** Can a count use the compatibility across neighboring inputs together with the freedom to choose the matroid? In particular, if Y_X is tight (has size r) and Y_Z is tight at a neighboring input, their intersection has size at least r−1. With larger rows available, a common choice on every smaller input is required. The all-rank basis theorem and the two negative examples are ordinary results. Neither negative example gives an undersized image of an increasing contraction.
