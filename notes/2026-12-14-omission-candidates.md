# All the candidate intervals can be small

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

The answer to the [interval question](2026-12-14-omission-mesh.md#checks-and-next-question) is **no**. For every k≥4 there is an actual rank-k assignment in which every candidate row lies in fewer than 2^(k−1) rows, counting itself. At k=3ℓ+b≥6 with 0≤b≤2 the maximum can be as small as

    4 · 7^(ℓ−1) · 2^b = 2^(k−1) (7/8)^(ℓ−1).

This defeats the proposed proof even with a choice of the minimal upward subfamily. Each candidate in the examples still contains a label occurring at least 2^(k−1) times. A single label can occur across many different upper intervals.

Let h be antitone on |S|<k, with ∅≠h(S)⊆V∖S. The rows are the distinct values of h, ordered by inclusion. They are the omitted sets for the extensive assignment. Recall that a row A is a candidate when for each a∈A there is a (k−1)-set T avoiding a such that the order complex of

    {Y : Y is a row, A ⊊ Y, T ⊈ Y}

has nonzero reduced homology in degree k−3. We use rational coefficients, and the proofs below also work over any field. The [trace and link argument](2026-12-14-omission-mesh.md#what-is-forced-above-every-minimal-row) shows that every minimum of every inclusion-minimal upward obstruction is a candidate. Here an obstruction is a family on whose flags no carried augmented chain map vanishes in degree k−1.

## A small example at every rank

Take k disjoint classes C_i of size k on a cyclic set W of k indices. In class i name the labels y_i and x_ij for j≠i. Use the following rows.

    Y_i = {y_i},       X_ij = {y_i,x_ij},
    C_i,
    B_ij = X_ij ∪ X_ji                         for unordered pairs ij,
    D_J = union of C_i for i in J              for |J|≥3, including V=D_W.

For omissions S of size less than k let J be the unhit classes. Use these outputs.

* If |S|≤k−2, return D_J when |J|≥3 and B_J when |J|=2.
* If |S|=k−1 and S hits just one class h, use the k possible S bijectively to return the k rows C_i and X_ij for the successor i of h.
* Otherwise return Y_i for any i∈J.

All outputs are nonempty and avoid S. Up to size k−2 the values are antitone by inclusion. A final input hitting only h has all nonempty predecessors of output D_(W−h), which contains its assigned row. Other final outputs Y_i lie in every earlier row because class i was never hit. Every listed row occurs. For D_J and B_J hit each complementary class once, and do the same for a singleton of unhit classes to obtain Y_i. The image has 2^k−1+k² rows.

Each X_ij has just X_ij,C_i,B_ij and the D_J with i∈J in its closed upper interval. The total 3+2^(k−1)−k is below 2^(k−1), and every other nonsingleton is above some X_ij.

It remains to exclude Y_i as a candidate. Its strict upper interval consists of X_ij and B_ij for j≠i, C_i and the D_J through i. Take *any* downset M there. If C_i is absent so are all those D_J. This leaves subsets of disjoint two-element chains X_ij<B_ij, with zero reduced homology in degree k−3≥1. If C_i is present, remove each B_ij in M. It has the unique strict predecessor X_ij, so its link is a cone, and removal preserves homology. Every remaining row is comparable with C_i, giving a cone. Again the required homology vanishes.

Thus every minimum of every upward-minimal obstruction has a small closed upper interval. The example does not refute the absolute omission target. Each y_i occurs in 2^(k−1)+k rows, counting all Y_i, X_ij, C_i, B_ij and D_J through i. The construction illustrates how a high label may be shared among many small candidate rows.

### Which rows are candidates?

The X_ij are exactly the candidates. For X_ij choose T consisting of all y_l other than y_i. It avoids both labels of X_ij. The downset in its strict upper interval is the entire proper part. This is a union of two cones, one with apex C_i on all higher proper D_J through i, the other with apex B_ij on the D_J through both i and j. Their intersection is the order complex of nonempty proper subsets of W−{i,j}, a (k−4)-sphere. The reduced homology sequence of this union gives nonzero homology in degree k−3. For C_i and B_ij, and for any D_J, the proper strict upper interval has at most k−3 vertices on any flag, too short.

## A product with some bottom rows omitted

Use ℓ blocks of three indices, plus b blocks of one, giving a set W of k indices. In a three-block use this poset of twelve states, with j ranging over its three indices.

    0, X_j, C, B_j, D_{pq} (one per unordered pair), 1.

The covers are 0<X_j, X_j<C, X_j<B_j, C<D_{pq} for all pairs, B_j<D_{pq} for pairs containing j, and D_{pq}<1. Mark a subset of the three indices active at each state. None at 0,X_j,C, just j at B_j, the pair at D_{pq}, and all three at 1. This marking is increasing. The eight states 0,B_j,D_{pq},1 are the anchors, ordered as the Boolean lattice of their markings. On a one-block use just 0<1 with the usual two markings and both as anchors.

Form the product. Retain exactly the tuples s with nonempty active set A(s), the union of their markings. This is an upset. All nonempty subsets J⊆W index anchor tuples p(J). Every retained tuple except the top is at most p(W−j) for some j. In a proper three-block state this just uses that it is at most some D_{pq}.

Realize precisely this order by sets. At each i∈W take a class of 4k labels including one marker (i,g,t) per block g and nonzero local state t there. There are 11ℓ+b<4k markers in each class. The remaining labels are plain. A row s takes no labels of inactive classes. In each active class i take every plain label and take exactly the markers with t≤s_g. This is an order embedding. A row inclusion forces inclusion of the active sets by the plain labels, and reading any one active class of the smaller row recovers every state comparison. The top is the full ground set V.

For omitted inputs S of size ≤k−1, let J be the nonempty set of classes not met by S. Normally use the row at p(J). Only at size k−1 with S in a single class j, assign instead any prescribed row at most p(W−j). Use these exceptions to realize every proper row. There is ample room, since there are at most 12^ℓ·2^b ≤ 4^k tuples and at each j

    binom(4k,k−1) ≥ k · 4^(k−1) ≥ 4^k

by using one point in each of k−1 distinct groups of four. Choose a suitable j for each row and inject the requests at each j into these terminal inputs, leaving spare inputs unchanged. Outputs avoid S and are antitone, since every proper nonempty predecessor of an exceptional input is assigned precisely p(W−j). Hence the whole retained poset is the actual image Q. The corresponding contraction is h(V−X) on |V−X|≤k−1 and empty otherwise, with loss at most |V|−k by the nonempty outputs at size |V|−k+1.

## Why candidate intervals are small

We use the following elementary observation. If a downset of the strict upper interval of s has nonzero reduced j-homology with j≥0, then some open interval (s,t) has nonzero reduced j-homology. Indeed insert the remaining strict successors one at a time, in increasing order. The full strict upper interval is a cone. Some insertion t must kill a nonzero class. The newly attached complex is the cone on (s,t), so that interval has nonzero j-homology by the exact sequence, or just take a new filling of the killed cycle and read the boundary of its part through t.

All intervals above s are unchanged by the restriction to nonempty markings. Use the following weights for the starting states.

    three-block   0    X_j    C    B_j    D_{pq}   1
    weight        2     3     2     2       1      0

    one-block     0     1
    weight        1     0

Whenever (s,t) has nonzero reduced j-homology,

    j+2 ≤ sum of the starting weights of s.

For a nonzero starting state its weight is just the maximum number of strict steps left in that factor. At a zero starting state in a three-block the same height bound of two holds unless the ending state is D_{pq} or 1. In those exceptional cases the *whole product open interval* is contractible. To see this, in the indicated factor [0,t_g] first lower B_j to X_j wherever present, fixing all other states. In the image raise X_j to C, then lower all remaining interior D states to C. These are monotone maps pointwise comparable to the identity at each step. They preserve endpoints and take interior states to interior states, so they act on the proper product interval. The resulting factor is 0<C<t_g. Now raise 0 to C, then lower t_g to C, still preserving the proper product. The final image has a least element, with C in this coordinate and all other coordinates at their respective starting states. This contracts the open interval. Outside these exceptional cases the sum of the local height bounds bounds the length from s to t, proving the inequality.

The weight sum is at most 3ℓ+b=k, with the maximum requiring X_j in every three-block and 0 in every one-block. A candidate needs sum at least k−1, by applying the observation to j=k−3. Since A(s) must be nonempty there is exactly one unit of deficit and it comes from a single active block. There are only two possibilities.

* One three-block starts at B_j, all other three-blocks at X states and all one-blocks at 0. Its upper interval has size 4·7^(ℓ−1)·2^b.
* One one-block starts at 1, all three-blocks at X states and all remaining one-blocks at 0. Its upper interval has size 7^ℓ·2^(b−1), which is smaller.

Indeed a local X_j has seven successors counting itself, and B_j has four. This proves the exponential deficiency.

The image contains the nonempty k-bit anchors. At each i the plain labels occur on every anchor using i, hence in at least 2^(k−1) rows. In fact *every* candidate contains plain labels of an active class. Thus this defeats the interval bound for all candidates, including all minima of all inclusion-minimal upward obstructions. Individual label frequencies can still be high.

## Exact candidates and controls

Each row of the two indicated types really is a candidate. In the active class of s take as T all markers for the top local states in blocks not already at top, completed to k−1 labels outside the row. This is possible since at most ℓ+b markers are prescribed, and all k−1 inactive classes are disjoint from the row. Among strict successors of s precisely the global top contains T. The required downset is therefore the proper interval (s,top).

Here is a direct cycle in it. In a three-block starting at X_i use the four paths

    X_i < U < D_{ij} < 1    with U in {B_i,C}, j one of the two other indices.

Give them checkerboard signs, alternating in each of the two choices. Starting at B_i take the two paths B_i<D_{ij}<1 with opposite signs. Starting at a zero bit take the one edge, and already-top factors contribute no steps. Interleave these paths using every shuffle of their steps. Delete the common endpoints and weight each resulting flag by the product of the local signs times the shuffle sign. This is a nonzero (k−3)-cycle. Indeed the paths have k−1 steps total and yield distinct maximal flags. Omitting any interior vertex merges two successive steps. If they are in different coordinates the two interleavings cancel. If they are in the same coordinate the two local choices cancel. There are no higher-dimensional chains, since all starting states now have height equal to their weight. Thus the cycle does not bound. This argument works over any field.

Moreover, every inclusion-minimal upward obstruction has a minimum of each required active class. Its minima are candidates by the mesh note. Their active classes cover W since otherwise one plain label in each represented class gives a transversal of size below k. Permuting the three indices in each block independently induces an automorphism of the ground labels and Q. Within a fixed active class it acts transitively on choices of the X states in the other blocks. Consequently every candidate occurs as a minimum of some inclusion-minimal upward obstruction.

## Adding both boundaries to the image

One can require all small and all almost-full rows. The following version keeps **every candidate interval** exponentially small relative to 2^(k−1). It also fixes every singleton input of the extensive assignment and realizes every one-label omission with the prescribed intersection on extensions.

For sufficiently large k use the same product and ground set of m=4k² labels. Put

    t = floor(k / (2048 ceil(log₂ k))),      u = 34t.

Keep the product image, including the top. Add every nonempty row of size at most t, and every row missing at most u labels. Every old row has size greater than t since an active class supplies at least 4k−11ℓ−b plain labels. Every proper old row misses at least 4k labels since a state activating all indices is top.

### Realizing exactly these rows

Use h(S)=V−S through |S|=u. Thereafter keep the ordinary class rule with exceptional terminal addresses as before. Every proper old row still has an address, and we may assign terminal addresses to all new small rows T as well. A label in class i depends on the block containing i, and for a marker also the block whose state it reads. Thus T depends on at most 2t blocks. Use an address F of size k−1 in a single class j outside these blocks. The ordinary row of a nonempty proper subset of F contains T since it is the anchor with j missing. The replacement by near-full rows higher up preserves this.

For each singleton T={x} use its address F to give a stronger witness. Use two different plain labels in one further class whose block is outside the blocks for x and j. Assign each r∈F one of these labels z_r, using both possibilities. Put

    h(F)={x},      h(F−r)={x,z_r}.

On F−r+w with w outside F choose a singleton from these two labels whose blocks of dependence avoid the block of w. The choices for x and z_r have disjoint dependencies. The chosen label avoids the input and lies in every other ordinary immediate predecessor since the only classes hit are j and possibly that of w. The outputs at F−r are themselves allowed by each of their immediate predecessors. The intersection of all the values on F−r is exactly {x}. All these altered rows are small.

Use addresses such that |F∖G|≥3 for any two different addresses. Then no short input can contain a (k−2)-set from each, so the prescriptions do not clash. There are enough choices even if all requests use the same class. There are at most 4^k old requests and at most (4k²)^(t+1)≤2^(k/500) new ones for large k. From one class there are binom(4k,k−1) addresses, which exceed 5^k for large k by successive ratios tending to 256/27. Each earlier choice forbids only O(k^4) addresses. Thus greedy choice works.

### Homology under these insertions

We bound the possible degrees of nonzero reduced homology over a field of **every downset** of the strict upper interval above a row.

We use a counting rule for adding a layer of incomparable vertices. At a vertex appended above all vertices comparable to it so far, its link is its lower interval among the old vertices. If the old complex and all such links have no homology in degrees above h≥0, adjoining this layer cannot create homology above h+1, by the link sequence. This also works from below with upper links.

Start at a proper old row s, with weight sum w as above. Before adjoining the high rows including the top, the observation on open intervals bounds the degree on downsets by w−2 whenever the degree is nonnegative. Adding the high layers, from more missing labels to fewer, gives degree at most max(0,w−2)+u+1. Indeed each lower link is still a downset on the preceding layers. Thus a candidate has w≥k−u−2. All but at most u+2 three-blocks must start at X. Its closed upper interval has size at most

    7^ℓ (12/7)^(u+2) 2^b + (4k²)^(u+1)
       = 2^((log₂7)/3 · k + o(k)).

A high row alone has too short an interval to be a candidate.

Finally start from a new small row T. For the moment keep only old rows containing T and omit the top. In every downset there one may set to zero all the blocks outside the at most 2t blocks on which T depends. This is a decreasing idempotent order map into the same downset. It preserves at least one active class since T is nonempty. Hence it preserves homotopy type by the order homotopy with the identity. The image has height at most 8t in strict steps, so there is no homology in degrees above 8t. Add the remaining small rows above T in decreasing order of size, using at most t layers. For any downset strictly above T, the upper link at a small row T′ as it is added consists of the part of this downset strictly above T′ already present. It is a downset of that strict upper interval restricted to old and previously added layers. The same bounds apply with T′ in place of T, so the layer rule works inductively for all T at once. Then add the high layers as before. The resulting bound 9t+u+1 is below k−3 for large k. Thus no small row is a candidate either.

This argument gives fixed boundary rows and the one-label extension witnesses. Its loss 4k²−k and choice of t differ from the regime of [C030](../research/claims/C030.md). It asserts neither the absence of good sets nor the intersection witnesses for every size up to t required there.

## Evidence and next question

Run `python3 -B results/omission_rank_candidates.py` with assertions enabled. [Code](../results/omission_rank_candidates.py) · [Output](../results/omission_rank_candidates.txt).

* For the first example at k=4,5 check every short input and immediate inclusion, all possible T at each Y_i, one common witness per X_ij, and the absence of chains of the necessary dimension at all other rows. The calculation uses homology modulo two.
* For k=6,7,8 check every ordinary class pattern and exceptional input in the product, including immediate predecessors of exceptions, and compare all pairs of realized rows. The code computes homology modulo two on all open intervals where degree k−3 is possible by height. It first deletes vertices with a greatest strict predecessor or least strict successor, whose links are cones. An earlier dense calculation was stopped for memory use and provided no conclusion at k=8. The revised check also uses a common witness T for each predicted candidate. The maximum counts are 28,56,112 against 32,64,128.
* The last control checks the new singleton witnesses directly at k=18 with t=2, u=3, an instance separate from the asymptotic choice. In each class choose one address label from each of 17 groups of four. Use the two bits of these choices independently as binary codewords whose selected positions have XOR zero. Reserve powers of two for the five checks per bit. A nonzero difference cannot occupy just one or two positions since the position names are distinct and nonzero. Thus there are 2^24 addresses per class, enough even for all requests together. The code tests all 1,296 singleton addresses, all pairwise distances between them, the two extension labels, their intersection and the 396,576 cases of a removed label and an outside insertion class. It does not enumerate all inputs or calculate homology at this size.

**Open.** Does some candidate contain at least one label with 2^(k−1) occurrences, allowing rows outside the candidate’s upper interval? The examples here leave that route open. They have many more outputs than required and give no counterexample to the model conjecture.
