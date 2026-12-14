# Counting outputs by exchanging one label

14 December 2026 · Working proof for [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174)

## A sufficient collision bound

Let H be an increasing contraction on the subsets of V, |V|=m, losing at most d labels on each input. Put k=m−d>0. For every (d+1)-set W choose a winner w(W) in H(W). Choose i uniformly outside the current d-set A, then move to (A+i)∖{w(A+i)}. Self transitions are allowed. Fix any stationary probability π for this chain. Such a law exists, for instance by taking a limit point of Cesàro averages of successive laws on the finite state space. Taking one further step changes an average by a difference of two probability vectors divided by the number of steps.

For X ⊆ V write p(X)=∑_{A⊆X}π(A), and take the input X by first sampling A from π, then including each of the k remaining labels independently with probability 1/2. Thus Pr(X)=2^(−k)p(X). Set

    q(Y) = sum of p(X) over all X with H(X)=Y.

The proposed inequality is ∑ q(Y)² ≤ 2^k. This would bound the probability of two independent outputs agreeing by 2^(−k). Since ∑ q(Y)=2^k, Cauchy–Schwarz would give at least 2^k distinct outputs. The collision condition is only sufficient. We prove it below when d=1 and **disprove it in general**, even for single winners and a unique stationary law. At d=1 [C016](../research/claims/C016.md) already gives the count by an injection. No extra restriction is placed on the outputs at larger inputs.

## Consistent transitions at every rank

For i ∈ X put aᵢ(X)=∑ p(W), summed over the (d+1)-subsets W of X with winner i. By stationarity,

    sum over i outside A with w(A+i)=i of p(A+i) = kπ(A).

Indeed all predecessor d-sets obtained by removing one label of A+i contribute, each with transition probability 1/k. For every X of size at least d,

    ∑_{i in X} aᵢ(X) = (|X|−d)p(X),
    ∑_{i outside X} aᵢ(X+i) = (m−|X|)p(X).

The first identity counts a d-set A inside X with a further label of X. For the second sum the stationarity equations over A ⊆ X and subtract the first identity. The contribution of each W inside X occurs exactly once, at W minus its winner on the left of the summed equations. All other terms have just one outside label and it wins.

Start at a π-distributed d-set X₀. At a positive-mass state X smaller than V, add i with probability aᵢ(X+i)/((m−|X|)p(X)). By induction the law of X_j on level d+j is p(X)/binom(k,j). Indeed the sum of its incoming weights is j p(X), and j binom(k,j)=(k−j+1)binom(k,j−1). Terms with p(X−i)=0 vanish by the outgoing identity. Each added i survives by monotonicity, and all earlier additions still survive. Thus

    X_j ∖ X₀ ⊆ H(X_j),     X_j = X₀ ∪ H(X_j).

The outputs strictly increase along the chain. Choosing j independently with probabilities 2^(−k)binom(k,j) gives exactly the input law above, although the starting d-set need not have the same conditional law given X as in the independent sampling description.

One consequence is a weighted bound for each Y. Summing the hitting probabilities over the mutually exclusive steps gives

    ∑_{H(X)=Y, |X|≥d} p(X)/binom(k,|X|−d) ≤ Pr_{A∼π}(H(A∪Y)=Y).

This uses the equality X_j=X₀ ∪ Y on a hit. This estimate alone leaves room for collisions near the middle levels.

## One deletion

Assume d=1, so m≥2. Write i beats j if i wins on {i,j}. Let L_j be the labels beating j and r_j the number j beats. Put π_i=π({i}) and s=∑ π_i². Stationarity gives

    p(L_j)=r_j π_j,     ∑_j r_j π_j²=(1−s)/2.

For the first identity subtract |L_j|π_j from both sides of the stationarity equation at j. For the second multiply by π_j and sum, using each unordered pair once. Also p(X)=∑_{i∈X}π_i. Thus the diagonal of the collision sum is

    ∑_X p(X)² = 2^(m−1)(1+s)/2,

by expanding the square and counting the sets containing each label and each pair.

Charge each unordered pair of different inputs giving the same output to a pair (U,j) with U ⊆ L_j. Its contribution is at most p(U)p(U+j).

* If one input is contained in the other, they are U and U+j, with output U by the loss bound. Every label in U beats j since otherwise j would survive by monotonicity. Here H(U)=U.
* Otherwise the inputs must be Y+i and Y+j with common output Y. Name the two extra labels so that i beats j. Use U=Y+i. Again Y ⊆ L_j and now i ∈ L_j too. The second weight p(Y+j) is at most p(U+j) by inclusion. Here H(U)=Y≠U.

The cases are disjoint and the pair is recoverable. In the second case H(U) recovers Y and the other input is Y+j. The argument does not require that j actually be erased on U+j. Thus the ordered off-diagonal contribution is at most

    2 ∑_j ∑_{U ⊆ L_j} p(U)p(U+j)
    ≤ ∑_j 2^|L_j| p(L_j)p(L_j+j)
    = 2^(m−1) ∑_j 2^(−r_j) r_j(r_j+1)π_j²
    ≤ 2^(m−1)(1−s)/2.

The first inequality after the sum bounds p(U+j) by p(L_j+j) and uses inclusion of each element in half the subsets. If L_j is empty the summand is zero. The last step uses 1+r ≤ 2^r for every nonnegative integer r. Adding the diagonal proves the collision bound.

## Obstacles at higher loss

For d=2 take two pairs A,B of labels. On triples consisting of A and b in B let b win, and symmetrically for B and a in A. Let H return the union of winners on all triples inside the input. The law assigning mass 1/2 to each of A and B is stationary. From either state the outsider wins, giving a self transition. The only positive p(X) are 1/2 on the two pairs and the four triples, and 1 on the full set. The empty output has q=1, each singleton has q=1/2 and the full set has q=1. The collision sum is 3. But the diagonal is 5/2, and no nested strict pair U ⊊ X with H(X) ⊆ U has both weights positive. A triple's sole positive-weight subpair omits its winner, and the full output leaves no room. Thus even allowing all such nested pairs cannot pay for the off-diagonal term. The target 4 still holds.

For d=1 one cannot simply show q(Y) ≤ 1 for all Y by choosing a suitable law on initial singletons. Take three disjoint pairs A,B,C with A beating B, B beating C and C beating A on cross pairs. Within each pair keep both labels. Let H be the union of these pair outputs within an input. It loses at most one label since any two discarded labels would have a winner. The sets A and A+b for each b in B all give A. Hence q(A) ≥ 3π(A)+π(B), with π(A) the total probability of its two labels. The cyclic sum gives at least four across three outputs, irrespective of the initial law. Here the stronger peak constraint fails even though the collision inequality holds for stationary laws.

A separate simplification of the hitting estimate also fails. Write h(Y)=Pr(H(A∪Y)=Y) under π. One could try bounding the geometric mean of h(H(X))/p(X) by one under the input law. On six bits numbered 1, 2, 4, 8, 16, 32 take pair winners in increasing mask order

    1,4,4,8,8,4,1,2,4,8,1,2,32,8,16.

Use the union of winners on each input. The unique stationary weights on the six labels are 5,10,12,3,30,48 divided by 108. The geometric mean exceeds one by [an integer test](../results/omission_rank_flow.py). This was an exploratory comparison. The collision sum is 19409/729, below 32.

## The collision bound is false in general

We give a finite existence proof with a **unique stationary law and exactly one winner per (d+1)-set**. Even the larger outputs are just unions of those winners. The exceptional winner choices use a single layer of a large product. Their unions can affect larger inputs too. A small part of the input probability can be concentrated on too few outputs for a collision estimate. We will also certify a large image and an absolute one-label bound in these very examples.

### Local data

For five labels numbered by bits 1,2,4,8,16, the following rows specify a map G. Use the union of all indicated winners within an input, with empty union allowed.

    triple      7  11  13  14  19  21  22  25  26  28
    winner      4   1   8   4  16  16   4  16   2  16

Here d=2. The exchange chain has a single closed communicating class with weights as follows.

    pair        3  5  9  10  12  24
    12π         2  2  1   4   1   2

Give X the resulting input law and let n(x)=96 Pr(X=x). On potential interval points choose a law Q specified below.

    point u     1    2    4   9    13  16   19   22   24   31
    1000 Q(u)  63  118  118  45   135  53  108  115  120  125

Put b(x)=1000 Q([G(x),x]). The crucial integer comparison is

    (∏_{n(x)>0} b(x)^n(x))^250 > 2^96 · 125^(96·250).

Equivalently, the expectation of log₂(8 Q([G(X),X])) exceeds 1/250. The [direct check](../results/omission_rank_flow.py) computes all 32 inputs, the reachability relation between all ten states, the stationary equations, the individual b(x), and both sides using integers. [Exact data](../results/omission_rank_flow.txt). Q was found by trying to increase this expectation. No assertion of optimality enters the proof. In particular this average says nothing about the minimum interval probability.

### Fewer words on one layer

Let t be a multiple of both 96 and 250. Take t independent copies of X and use the class D of tuples in which each x occurs exactly tn(x)/96 times. Its probability is at least (t+1)^(−32). Indeed this is a most probable count vector. From any other positive-probability vector, moving one unit from a coordinate above its integer mean to one below increases its probability by the multinomial formula. There are at most (t+1)^32 vectors. Every tuple in D has total size 7t/2 since the starting pairs have size two and the three remaining labels are fair. Each component has size at least two.

For each tuple in D a word sampled from the product of t copies of Q lies in its product of intervals with probability

    ∏_x (b(x)/1000)^(tn(x)/96) > 2^(−3t+t/250),

omitting zero exponents. Sample M=(5t+1)·2^(3t−t/250) independent words. The probability of missing even one tuple of D is less than 32^t exp(−5t−1)<1 by the union bound. Fix a list hitting **all** tuples in D. For each such tuple x choose a word Y(x) from this list in its product of intervals. In each component it contains the local winners and is contained in the input.

### Implementing the choices with single winners

Take L=3t/2+1 additional labels, called dummy labels. Use

    m = 5t+L,      d = 2t+L,      k = 3t.

Every (d+1)-set E has at least 2t+1 old labels, so some block has at least three. Normally use the winner of the first triple in the first such block, with any fixed orders. There is just one exception. If the old part x of E is a hit tuple of D, then E has exactly two dummy labels. As this pair varies, assign the winners surjectively to the elements of Y(x). This is possible for t=384000 and all larger admissible t since binom(L,2) ≥ 7t/2. The word is nonempty by the existence of an overfull block and contains only old labels in x. Use the union of winners inside each input to define H. Thus H increases and loses at most d labels. Otherwise a set of d+1 lost labels would contain its own winner. The loss is exactly d on every d-set.

For an input consisting of every dummy label and a hit tuple x, the output is Y(x). All ordinary winners are allowed by the local intervals. A special (d+1)-subset must have the same old tuple since old cardinalities agree. The exceptional winners supply the entire word.

The only stationary law of the exchange chain contains all dummy labels and has the product of the t local pair laws on the other labels. Indeed one can add a missing dummy at a time since the winner is always old. Once all dummies are present, every step uses the ordinary rule as 2t+1 < 7t/2. When a block has fewer than two labels one can add there, forcing the winner in a block with more than two, decreasing the total shortfall. In balanced states every block has two labels. Each step chooses a uniform block, then makes the local transition on it. The product law is invariant. The product of the local closed classes is communicating since updates can be made one block at a time. It is accessible from every state and closed. A stationary law must be supported there, since from every other state there is a positive chance of entering it within a common finite number of steps. On a finite communicating class a positive stationary law is unique. The largest ratio of any second stationary law to the first must also occur at all predecessors, hence everywhere.

Consequently the input has precisely the product law used above, with the dummy labels always present. At least 1/(t+1)^32 of its probability goes to at most M words. By Cauchy–Schwarz the output collision probability is at least

    1/((t+1)^64 M) = 2^(−3t) · 2^(t/250)/((5t+1)(t+1)^64).

At t=384000 the last factor exceeds one since t+1 < 2^19, 5t+1 < 2^21 and t/250=1536. The excess grows exponentially along this sequence. More generally, for any fixed real α>1 the sum of the α-th powers of output probabilities is at least ((t+1)^32)^(−α) M^(1−α), by convexity on the selected words. The Rényi entropy of order α, obtained by taking the base-two logarithm and dividing by 1−α, is at most 3t−t/250+O_α(log t). This argument leaves Shannon entropy open.

### Why this is not a failure of the count

The nine old inputs

    31,30,29,27,26,21,15,14,11

give pairwise disjoint intervals for G. All have at least two labels. Use them independently in every block and include every dummy label. Every local triple winner is forced, by taking that triple, two labels from each other block, and all dummies. Such a (d+1)-set uses the ordinary rule. Thus these inputs still give disjoint intervals and H has at least 9^t outputs. In five of the nine old rows bit 16 is forced. The corresponding label of the first block occurs in at least 5·9^(t−1) outputs, above 2^(3t−1). This proves the absolute occurrence estimate for the construction.

## Checks and remaining question

Run `python3 results/omission_rank_flow.py` with Python 3.11 or later and assertions enabled. On at most five labels the program enumerates all single-winner tables, uses all label permutations to remove duplicates, and checks the flow equations and collision inequality by exact arithmetic for each closed communicating class. Any stationary law is a mixture of the class laws by the same reachability and uniqueness arguments as above. The sum of squares is convex in the law, so the checks extend to mixtures. These finite checks apply to the unions of winners. Arbitrary additions are covered by the ordinary proof for d=1 only. The code checks the five-label data and the parameter comparisons of the product proof, without constructing its exponentially large table.

The probability argument refutes the proposed collision bound. The entropy question for the stationary input and the original count of distinct outputs remain open. A promising test is whether monotonicity, which the choice of points used only on a single layer, prevents the same concentration on a set of input probability tending to one.

[Follow-up](2026-12-14-omission-shannon.md). A monotonicity comparison proves strict Shannon surplus on these examples and gives a test for the general question.
