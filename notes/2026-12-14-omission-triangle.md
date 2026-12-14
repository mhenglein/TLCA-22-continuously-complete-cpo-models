# Counting marked answers over several directed triangles

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof and a finite case check

## A local test at any rank

Take an increasing contraction H on m=k+d labels, losing at most d labels, with k≥1. A large row means a distinct answer on inputs of size above d. Fix an integer t≥1 and a set C of d+1−t fixed labels. Outside C put t disjoint directed triangles and a remaining set E of exterior labels. A word A chooses one vertex from each triangle. Require these survivals on the first layer above d.

* On C+A+x for an exterior x, the label x survives.
* On C+A+x for a triangle vertex x outside A, the winner of the pair in its triangle survives.

The other survivors can be arbitrary. At larger inputs containing a word, every selected exterior label and every winner of a selected pair survive, by monotonicity. For a large row D let M(D) be all words A such that H(C+A)⊆D. Say the marks are rectangular if every combination of the coordinate choices in M(D) lies in M(D). Require this only on answers to inputs containing C and a word. For instance it suffices if H(C+A) is a union of sets depending on one letter each.

**Theorem.** If the marks are rectangular, then for any number t of triangles,

    Σ_D |M(D)| ≥ 3^t · 2^(k−1).                                     (1)

For t≤3 this holds for **arbitrary marks**, with a finite calculation at three. A second condition allowing any t is given below. Thus some actual H(C+A) occurs as a subset of at least 2^(k−1) different large rows. Each of its labels has that many omissions in the complementary assignment. The first-rank argument of [A040](../research/approaches/A040.md#target-and-route) then precludes failure. No size lower bound on those rows other than nonemptiness is assumed. The unrestricted one-label bound and [model question](../research/approaches/A040.md#model-scope) remain open.

The single-triangle case also follows from [the tournament estimate](2026-12-14-omission-marks.md). [Stationary weights for general triples](2026-12-14-omission-skewcheck.md) can fail. The point here is to handle repeated answers across several blocks even when their values depend on the selections in the other blocks.

## From triangles to a counting problem

Fix an exterior trace and always select C. Consider just the inputs meeting every triangle, so the exterior trace can be read from the answer. It suffices to count 3^t · 4^t distinct pairs (answer D, marked word B), since k−1=2t+|E|. We use only that the mark families increase with the input, that they include all words selected in the input, and that the answer determines both the marks and the surviving vertices. In the arbitrary-mark version M(D) can therefore be any family with these properties.

Fix a reference word A. In a triangle name its vertices a,b,c in cyclic order with a the letter of A and a beating b, b beating c, c beating a. Always select a. Fix the set L of triangles taken in full. On the remaining set R of triangles, take disjoint N,S⊆R and select

    {a,c} on N,     {a,b} on S,     {a} elsewhere in R.

Write D(N,S) for the resulting answer. For I⊆N we count this answer with the word B changing a to b just on I, provided it is marked.

**Decoding.** The pair (D,B) determines I. In a changed triangle B's vertex b is absent from D and its victim c survives. In an unchanged triangle the letter of B was selected, so if its victim survives it must survive as well. Thus one recovers A. The full triangles are exactly those returning all three vertices. In the other triangles c survives exactly on N. Hence these counts are disjoint across A,L,N,I. We must still count distinct answers as S varies.

Let f(N,S) consist of all T⊆R such that **every** change from a to b on a subset of T gives a marked word. It is a family closed under taking subsets, determined by D for fixed A,L. It includes all subsets of S. Increasing either N or S while keeping the other fixed and disjoint can only enlarge it.

Fix M=N∖I. Work on U=R∖M and write

    f_I(S) = f(M∪I,S),             I,S disjoint subsets of U.

Our sufficient inequality, stated for any such increasing families on U containing all subsets of S at (I,S), is

    Σ_{I⊆U} |{ f_I(S) : S⊆U∖I, I∈f_I(S) }| ≥ 2^|U|.              (2)

Indeed each counted family supplies a distinct answer for that I with the desired change marked. Summing over M gives 3^|R| by the binomial theorem. Summing over L gives 4^t and then summing over A proves (1) on including the exterior choices.

## Two cases in every dimension

If each f_I(S) is the family of all subsets of some set F_I(S), there is an injection. For every P⊆U take an inclusion-maximal I disjoint from P with I⊆F_I(P). The empty I qualifies. Then

    F_I(P) = I∪P.

Indeed it contains P by hypothesis. Any additional element x could be added to I, since F increases in the first argument. Thus the counted key (I,f_I(P)) recovers P by subtraction. This proves (2) in the rectangular case, since the choices of b in a rectangular family containing A are independent.

There is another sufficient condition. Suppose f_I(S) depends only on S. For each distinct value D form its fibre of sets S. If this fibre shatters I, there are members containing I and members disjoint from I. The first gives I∈D and the second realizes D at index I. Thus every shattered I supplies a counted key. Any family shatters at least as many sets as its size. To see this, split on one label. The sets shattered by the union of the two sections are shattered without that label, and those shattered by their intersection are shattered also with it. Induction and the sum of the two sizes suffice. Summing over fibres gives (2). It suffices here that adding c at a singleton position never changes the family of allowed a to b changes, for each reference word and each fixed L and exterior choice.

## Arbitrary marks in low dimensions

At one coordinate either the two initial answers differ or the singleton index supplies the extra answer. At zero the assertion is immediate.

At two coordinates, call i available when some f_{ {i} }(S) contains {i}. An unavailable coordinate is read exactly from f_∅(S), since {i} cannot be marked there without i present. If both are unavailable we get four initial answers. If both are available two initial answers suffice, and with only one initial answer all changes are marked everywhere. Otherwise say only i is available and j unavailable. Three initial answers suffice. With just two, the initial answer depends exactly on membership of j. At index {i}, both inputs mark {i}, and the one with j also marks {i,j}. Either these are different answers, or index {i,j} supplies the fourth by monotonicity. This proves (2).

### Three coordinates

Here is the exhaustive argument behind the [integer control](../results/omission_rank_triangle.py). A family is coded by the bit mask of its subsets. For the eight inputs at index ∅ enumerate every equality partition. Take the least families containing all subsets of each input, identifying families in a class by union and propagating marks from smaller inputs until stable. Any realization must contain those markings. If two assigned classes now have identical least families we may discard that partition for the following reason.

**Coarsening rule.** It suffices to use the partition given by equality of the least families. Its cost at the initial index is no greater, all later lower requirements are unchanged, and repeating the closure with that coarser partition gives exactly the same least families. In particular the coarser partition is among those retained. For the same reason when testing equality partitions at later indices we may just count the distinct least families that mark the index. For a prescribed partition this is a lower bound on the number of actual distinct families marking the index.

For each singleton i enumerate all 15 partitions on the four remaining inputs. Start with the forced families at ∅ on these inputs and again take the least closure. Retain the count of distinct families marking {i} and the following consequences.

* At index {i,j}, on the input consisting of the remaining vertex, the occurrence of {i,j} is forced if it already occurs on that input at either singleton index i or j. The same implication holds for U. Also record whether the pair is forced on the empty input by either singleton index.
* At index U with input ∅, occurrence of U is forced when already seen at a singleton index with empty input.

Count one answer for each forced pair on the nonempty input at its index and one for the forced final index. If that last answer has yet to be counted, we can still add one whenever some pair index forces **both** the pair on the empty input and U on the nonempty input. Indeed both inputs there count. Either they give different answers, or the empty input also marks U and forces the final index.

Of the 4,140 root partitions, 880 remain. Minimizing this lower bound over the independent singleton choices gives 8, 9, 10, 11 on respectively 367, 389, 118, 6 of those roots. This proves (2) through three coordinates. A preliminary calculation omitted the condition on the empty input at a pair index. Those counts are discarded. The [recorded transcript](../results/omission_rank_triangle.txt) uses the corrected test.

## Actual examples

Take t≥2, no exterior labels and one fixed label in C for each word, so d=3^t+t−1. Reset through d. On larger inputs give the winners of all selected pairs within each triangle. When all of C is selected include also the labels of all selected words. The map is an increasing contraction. At least t triangle vertices are selected on every large input. With no selected pair these t are a word and all of C is present. Thus every large input has nonempty output, proving loss at most d. Indeed the lost subset of any input has empty output.

Each H(C+A) is the singleton naming A. Every input giving a fixed label contains C and meets every triangle. Its word marks recover all selected triangle vertices by taking their projections. Hence each fixed label occurs in exactly 4^t different rows, showing sharpness of (1).

At t=2 one change exhibits a genuine trade between labels. When vertex a of the first triangle and the entire second triangle are selected, retain a and use also b as selected for the word marks with C present. This preserves all hypotheses and the singleton answers at words. The selections a and ab in the first triangle with the second full now merge. Each word starting with a loses one marked answer. The selection ac with the second full contributes a new mark for each word starting with b. The three resulting frequencies are 15, 16 and 17 with three labels each. There are 72 proper values.

Another variant adds just the first word mark when C and the first triangle are full, even if the second triangle is missed. This gives nonrectangular marks on some inputs meeting both triangles. For example choose a different second letter while selecting all first letters. There is one extra word, without all the combinations it would require.

Run `python3 -B results/omission_rank_triangle.py` with Python 3.11 or later and assertions on. Besides the three-coordinate check, it tests all triangle selections and numbers of selected fixed labels on the examples. With a proper subset of C its identity cannot affect the output. At t=2 the script separately tests every d-set, including the identities in C, for the [one-loss tournament condition](2026-12-14-omission-marks.md). **None passes** in any of the three examples.

## Remaining question

Is (2) true for all increasing families of subsets closed under taking subsets, with the stated inclusion of all subsets of S? For general markings the maximal choice of I need not recover P, since a family can have several incomparable maximal faces. Even a proof of (2) would still require a way of treating projections without the directed triangles.
