# Stationary pairs give too little weight to actual omissions

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof and finite witness

The [marked tournament inequality](2026-12-14-omission-marks.md#the-two-maps-on-a-tournament) does not extend to two losses with stationary weights. On seven vertices the proposed bound is 32 and the exact mean is 478/15. This also occurs for the numbers of **actual large rows above singleton rows** in a rank-six assignment. Some of the same singleton rows succeed. This is a counterexample to an average, leaving the existence question open.

## The proposed extension

On n vertices fix one winner in each (j+1)-set. Let K be an increasing contraction retaining all winners of contained (j+1)-sets, and F any increasing extensive map. Take the stationary law π on j-sets for the chain that adds a uniform outsider and removes the winner. Ask for

    Σ_{distinct (Y,T)=(K(S),F(S))} Pr_{A∼π}(A⊆T) ≥ 2^(n−j).          (1)

At j=1 this is the tournament result. For F constant equal to the whole ground it asks for the full image count on K. For F the identity it always gives equality, since every A has exactly 2^(n−j) extensions. In general one counts for each A how many different answers mark it, meaning their T contains A. With the identity as starting point one can test what happens when two inputs give a single answer.

## Two mergers

Use bits 1,2,4,8,16,32,64 and j=2. On the five low bits take the following triples and winners, giving sets by sums of bits.

    triple     7  11  13  14  19  21  22  25  26  28
    winner     1   1   8   4   1  16  16   8   2   4

With exactly one high bit it wins. With both high bits and one low bit, choose the low bit if 8 or 16 and otherwise 32. The stationary weights are

    pair       5    6   10   17   18   24
    weight     2    3    3    2    1    4        (divide by 15).

Indeed these six states communicate and the total incoming weights are five times the listed weights, counting all five choices from each state. All other states reach them. The [direct control](../results/omission_rank_skewcheck.py) checks these finite facts on all 21 states.

Take K(S) to be exactly the union of winners of triples inside S. Put Q={8,16,32,64}. Let F(S) add bit 1 if Q⊆S and otherwise leave S unchanged. This is increasing. The only possible collisions are at S and S+1 where S contains Q but misses 1. Both high bits and both 8,16 already win on Q. When S includes 2, adding 1 reveals 1 by the triple of mask 11. When S misses 2 the bit 1 cannot win, and bit 4 if present already wins by triple 28. Thus there are exactly two mergers, at masks 120 with 121 and 124 with 125.

Starting from the identity F, count the change in the number of answers marking A. For a pair containing 1, each of the two mergers leaves just the one formerly marked answer if the other bit was selected, and no mark otherwise. The gain comes on extensions containing 2, when 1 was absent and is added, with the other bit present. For a pair missing 1, there are just the losses at the two mergers when the pair is present. On the stationary support this gives

    pair       5    6   10   17   18   24
    count     33   32   32   34   32   30.

The weighted change is (2+4−8)/15=−2/15, proving the failure of (1). The unweighted average on all 21 pairs also falls short, with total 667 against 672.

## Actual assignment and products

For t≥1 use t independent copies of the seven vertices, calling their union W. Use the coordinatewise K and F. Let C be a disjoint set with one label c_A per balanced set A, meaning a choice of one pair in each block. Put

    m=21^t+7t,       d=21^t+2t−1,       k=5t+1.

For each input X write S=X∩W. At sizes through d return ∅. At larger sizes return K(S) together with the labels

    {c_A : A⊆F(S)}      if C⊆X,

and no C labels otherwise. This is an increasing contraction. It returns a nonempty row at every size above d. Indeed |S|≥2t, and some triple supplies a winner unless S is balanced. In the latter case all of C must be present and c_S survives. Thus the loss is at most d since any set of lost labels has empty output.

At C∪A for a balanced A the answer is the singleton {c_A}, since F(A)=A. At any row containing a C label every block of S has at least two elements, because F cannot even enlarge a singleton. Conversely every such S with all of C selected gives some C label. The answer determines both K(S) and F(S), since the union of the marked balanced sets recovers F(S). These answer counts therefore multiply across blocks. In particular, with π independently on each block the mean number of large rows containing c_A is

    (478/15)^t = (239/240)^t · 2^(k−1).

The stationary interpretation persists. Choose on every (2t+1)-subset of W the winner from a triple in its first block containing at least three members, using any fixed triple when there are more. This winner survives in the projection H(C∪S)∩W. On balanced states the transition is exactly a uniform block followed by one local update. From other states adding into a deficient block reduces the total deficiency since removal is from an overfull block. This proves uniqueness of the product stationary law by the local reachability and communication just checked. Even if one uses only unions of these chosen winners for the lower map in (1), on selections meeting each block at least twice every local winner can be obtained by adjoining exactly two selected vertices per other block. These are the only selections contributing weight.

There are 118 different marked answers locally, from all 128 selections except the empty and seven singletons, less the two mergers. Thus the actual image has at least 118^t different answers with C labels. This exceeds 2^k. Taking mask 17 in every block gives a singleton with 34^t occurrences, above 2^(k−1). Complementing the answers on large inputs gives an extensive assignment on inputs of size below k. The averages above count proper outputs omitting actual labels. They give **no** failure of the absolute one-label bound or the [model spectrum](../research/approaches/A040.md#model-scope).

## Verification and limitation

Run `python3 -B results/omission_rank_skewcheck.py` with assertions enabled and Python 3.11 or later. [Transcript](../results/omission_rank_skewcheck.txt). It forms the individual answers and counts directly. At t=1 it checks the full assignment by grouping inputs with a fixed subset of W and a fixed number of C labels. All proper subsets of C contribute no C labels, and their identities are irrelevant. The direct result is 168 rows including the empty one. The product formula is proved above, with just the arithmetic checked at selected larger t.

The search leading to this witness tested identifications of input pairs. An initial exploratory score for one identification was wrong because it counted extensions containing an entire second input instead of extensions containing the marked seed. Direct recomputation rejected that candidate. A subsequent search with several identifications suggested the pattern of these two mergers. The witness check uses no search, random seed or asymptotic inference.

**Open.** Could a distribution on pairs chosen after seeing the triple winners, without the stationarity requirement, work for every increasing marking? The failure of this particular law leaves that test unresolved.
