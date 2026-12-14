# The basis tests can lose nearly the entire elementary covering factor

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs

We strengthen the [five-label separation](2026-12-14-omission-matroid.md#all-the-basis-tests-can-hold-with-too-few-rows) by using larger blocks. Put m=k+d, d≥1. A family on m labels passes the basis test at rank r if it contains a basis of every rank-r matroid for which every k-set spans. Tight choices mean Y_X⊆X with |Y_X|=max(0,|X|−d) at every input. When k/d tends to infinity there are families F passing the basis test simultaneously for every rank and realizable as **tight** choices on every input, with

    |F| ≤ 2^k (C d log(k/d)/k)^d,

for an absolute C. The number of rows at size ⌊k/2⌋ is bounded by the same factor times a constant times binom(k,⌊k/2⌋). The tests alone therefore cannot rule out a loss of order d log(k/d) in the exponent even for d=o(k). The result includes d=1 with a shrinking fraction O(log k/k). It does not give a compatible monotone contraction.

## A local list on n labels

Call a family G of nonempty subsets of [n] sufficient if every partition of [n] into nonempty classes admits a transversal in G, taking exactly one representative from each class. Use the complementary list F₀={[n]−G : G∈G}.

For any matroid M on [n], some member of F₀ is independent and has closure of size at least n−1. To see this, take the dual matroid N. Partition the nonloops of N by the successive differences of any maximal chain of flats, starting with the loops. A choice of one label per difference is a basis of N, since each next label is outside the closure of all earlier ones. Include the loops as an additional class if nonempty. Take a transversal in G. Its complement is either a basis of M or a basis with one coloop removed, as asserted.

This condition is exact. For any partition, let N be the direct sum of rank-one matroids on the classes. It has no loops, so M has no coloops, and an independent set whose closure misses at most one label must be a basis. Its complement is a transversal.

Every proper U⊂[n] has some extension U+i in G. Use a partition with all labels of U singleton classes and one remaining class. Thus every nonempty input X has a listed subset of size |X|−1. In particular every nonempty listed row can drop one label and stay in the list.

Assume G inclusion-minimal. Each member G has a private partition, one for which no other member of G is a transversal. Then all members have **distinct realizing inputs** of exactly one larger size on the complementary side. We prove this by linear algebra over the two-element field. At fixed g form the matrix with columns the g-element members G and rows all (g−1)-subsets U. Put 1 for U⊂G, 0 otherwise. For a private partition of G into g classes mark one class. Sum the rows indexed by transversals of the other g−1 classes, requiring that they avoid the marked class. This sum equals 1 on a column if and only if that column is a transversal of the entire partition. The only other way to contribute is with two labels in one of the g−1 unmarked classes and none in the marked class. That column occurs twice and cancels. Thus every unit row lies in the row span. Extract a nonsingular square minor. A nonzero term of the determinant pairs every G to a different U⊂G, as desired, including g=1.

## A sparse sufficient family

There is a sufficient G with O(2^n log n/n) members. For g>2n/3 take all g-sets temporarily. Expand (1+2)^n to bound this tail by 3^n 2^(−2n/3)=o(2^n/n).

For the remaining sizes include each nonempty set independently with probability p=90 ln(n)/n, taking n large enough for p≤1. Repair every uncovered partition by adding one transversal. To bound the expected number of repairs, group partitions by their singleton classes S and their number h of nonsingleton classes. Write N=n−|S|≥n/3. Here h≥1. When h=1 there are N transversals and at most one such partition for fixed S, so the miss probability is at most n^(−30).

When h≥2 put a equal to the number of labels outside a largest nonsingleton class among the N. For fixed S,h,a there are at most n^(2a) partitions, by choosing these a labels and assigning them to classes. The largest class has size at least N/h. The other h−1 classes have sizes at least two, sum a, and product at least 2^(h−2) a/(h−1) by taking a largest of those factors. Hence the number of transversals is at least

    (N/h) 2^(h−2) a/(h−1) ≥ N a/3 ≥ n a/9.

The middle bound follows from 3·2^(h−2)≥h(h−1) for h≥2, by direct check at 2,3,4 and induction. Each miss has probability at most n^(−10a). Summing over at most n choices of h and all a≥1 gives expected repairs at most 2^n (n^(−30)+n Σ_{a≥1}n^(−8a)). Adding the initial choices and pruning to an inclusion-minimal family proves the estimate.

## Product with simultaneous assignments

Use d disjoint blocks of size n=1+⌊k/(2d)⌋ and f=k−d(n−1)≥k/2 unrestricted labels. In each block use F₀ and on the unrestricted labels the entire cube. This gives at most

    2^f |F₀|^d ≤ 2^k (C d ln(k/d)/k)^d

rows. On each layer the number is at most |F₀|^d binom(f,⌊f/2⌋), giving the stated middle estimate by the elementary central binomial bounds and f≥k/2.

Given a rank-r matroid on all labels with every hyperplane of size at most k−1, take a listed independent set S closing at least n−1 labels in the first block, using the local property for the restriction. Contract S and delete the rest of this block. The residual rank is r−|S| since S together with the remaining labels closes all but at most one label, and d≥1. Each new hyperplane lifts to an old one with at least n−1 block labels in it. Its size is thus at most k−n, as required for k′=k−(n−1) and d′=d−1. Continue as long as rank is positive, filling any remaining blocks at rank zero by empty rows. The empty row occurs locally by the all-singletons partition. Finish with any basis on the unrestricted labels. Lifting the bases proves the simultaneous assertion.

Reserve the product of the distinct realizing inputs for each product row, using exactly its unrestricted labels there. They are distinct and have size d plus the row size. At every other input, choose the allowed local subset of size one less on each nonempty block and keep the unrestricted labels. The total is at least max(0,|X|−d). Reduce by single-label deletions within the list until equality. This realizes precisely the required family at every size.

## Scope and the elementary lower bound

Even just covering all inputs by such tight subsets needs at least binom(m,d+r)/binom(m−r,d)=binom(m,r)/binom(d+r,r) rows of size r. For r=⌊k/2⌋ this bound is at least binom(k,r)(c d/k)^d for some constant c>0 when d=o(k), since binom(d+r,d)≤(e(d+r)/d)^d. For the total size, sum the same bound over all r=0,…,k using d+r≤2k for large k/d. This gives at least 2^k (d/(2ek))^d rows. Thus the exponential order of the separation is sharp up to the logarithmic factor in the base.

## Rigidity and a count of the larger rows

Return to an increasing contraction H with loss at most d on V. One may also take arbitrary points Y_X between H(X) and X. For |X|=d+r call its point tight if |Y_X|=r, loose otherwise. For each d-set D put

    G(D) = {i∈V−D : i∈H(D+i)},         g = max_D |G(D)|.

These numbers satisfy g≥k/(d+1) by counting incidences from the (d+1)-sets, each with at least one survivor. If there is a tight point at layer d+r then g≥r. In fact writing X=D∪R with R=Y_X, |D|=d, monotonicity forces H(D+S)⊆R for S⊆R and cardinality then gives H(D+S)=S. In particular R⊆G(D).

Take D attaining g. For every S⊆G(D), every input containing D with trace S on G(D) gives a point with the same trace. When g=k this gives the full count and at least k labels with the required 2^(k−1) occurrences each. In particular the layer d+r gives at least binom(k,r) points and the incidence matrix on the r-subsets of these k labels contains an identity matrix.

Suppose g<k. Fix t outside D∪G(D) and take j∈H(D+t), necessarily in D. Put D′=D−j+t. We have j∈G(D′), so by maximality some y∈G(D) does not belong to G(D′). Fix v∈H(D′+y), necessarily in D′. For every S⊆G(D) containing y we have

    H(D+t+S) ⊇ S∪{j,v}.

Thus at layer d+r there are **at least binom(g−1,r−2) distinct loose points** for every 2≤r≤g+1. Indeed take S of size r−1 containing y. Distinct traces on G(D) give distinct points, and the two additional labels are distinct and outside G(D). Independently of looseness, varying S over sizes r and r−1 respectively on inputs D+S and D+t+S gives at least binom(g+1,r) points on the layer. In particular g≥k−1 suffices for the full count *on each layer*. Points on different layers can coincide.

For g=k−1 the same test actually gives a full coordinate minor on G(D)+j at every layer. For |S|=r−1 the latter inputs force j, so the trace on these k coordinates is S+j. The former inputs have trace S or S+j. The incidence matrix on r-subsets is therefore triangular by blocks with identity diagonal blocks, ordering first the subsets avoiding j. Moreover **j occurs in at least 2^(k−1) distinct points** by varying S on D+t+S over all subsets of G(D). This last argument is the [one-label test](../research/approaches/A040.md#target-and-route) itself. It uses no separation across layers for the other inputs.

Consequently if even one layer d+r, 2≤r≤k, consists entirely of tight points, we have g=k. In that case taking inputs D+S for |S|=r actually gives **all r-subsets** of G(D), with no extra labels. The same proof works inside each W⊆V of size at least d+r with k replaced by |W|−d. The sparse assignments above are therefore incompatible even on the middle layer alone for large k/d. They have no bearing against the conjectured minimum in actual models.

## Evidence and next question

[Script](../results/omission_rank_sparse.py) · [Output](../results/omission_rank_sparse.txt). Run `python3 -B results/omission_rank_sparse.py` with assertions enabled. At n=6,7 the script thins deterministic lists against all 203 and 877 partitions. It checks private partitions by a separate predicate, tests the binary sums, reserves inputs by matching and checks the closure property directly on all 2,825 and 29,212 binary reduced row echelon matrices on those labelled columns. The sizes are 30 and 56. These finite constructions make no optimality claim. The existence bound uses the probability argument above.

The last control forms H by taking all the winners of (d+1)-subsets in each input. It checks all winner choices at (m,d)=(4,1),(5,2),(5,3),(6,4), counting images and loose rows directly. The assertion for arbitrary interval points is an ordinary proof.

**Open.** Can one count the middle layer when g≤k−2 by combining the guaranteed traces for different d-sets D? Counts from different trace families can overlap. The [middle-layer count](2026-12-14-omission-layers.md#why-the-middle-layer-matters) for the actual outputs would suffice for the model question.
