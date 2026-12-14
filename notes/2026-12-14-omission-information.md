# Loss one with arbitrary random output choices

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary argument with finite certificates

The [collision estimate](2026-12-14-omission-product.md) allows arbitrary deterministic choices. Here the output can even be a randomized choice. The aim is to recover information about the input when the choices in different groups depend on one another. This gives another affirmative case of the product question in [A039](../research/approaches/A039.md).

## Result and strong product

Take a tournament on m≥1 labels. Say i beats j if i wins their pair. For input X allow any random answer Y⊆X including the winners of all pairs in X. No monotonicity of the probability kernel is required.

**Theorem.** There is a product input law depending only on the tournament for which every allowed kernel has

    I(X;Y) ≥ m−1.

If no label loses every match, this construction gives at least m−1+1/4096 bits. At most seven bits need probabilities different from 1/2. When a label loses every match, fix it present and leave all other bits fair. All those bits are revealed.

This implies the assignment-specific product entropy bound for any number of independent tournament blocks with arbitrary cross-block dependence in the answers. Suppose each block answer lies in its permitted local interval on every sampled input. Choose the product law in each block and take the blocks independently. Then

    entropy(Y) ≥ I(X;Y) ≥ Σ_i I(X_i;Y_i) ≥ Σ_i (m_i−1).

The middle inequality follows by subadditivity of conditional entropy and dropping conditioning. The local channel is obtained by averaging over all other blocks. This argument permits arbitrary extra random markers. It does require the local interval condition on the support, which need not persist under a global reset.

We will also prove a uniform-input estimate. If no vertex loses every match, fair input gives I(X;Y)≥m−29/20 for every allowed kernel. This preliminary estimate will be used for the product-law construction.

## A general estimate for fair tails and high win counts

All logarithms below have base two. Write μ for the input law, K for the kernel and ν for the answer law. Define

    C = 2^m Σ_y (Σ_x μ(x)√K(y|x))².

Then I(X;Y)≥m−log C. Indeed, the mean of √(ν(Y)/K(Y|X)) is at most √(C/2^m) by Cauchy–Schwarz. Apply Jensen to −2 log. Terms of zero joint probability do not enter.

Let O_i be the labels beaten by i, L_i the labels beating i and r_i=|O_i|. For a product input with probabilities p_i in [1/2,1) let

    s_i=2p_i−1,   v_i=(1−s_i)²/(1+s_i²),   t_i=(1−s_i²)/(1+s_i²),
    P=∏_i (1+s_i²),     Q=Σ_i 2^(−r_i) t_i ∏_{j∈O_i} v_j.

We claim C≤P(1+√2 Q). If only labels from a prescribed set can be lost, restrict the sum defining Q to those labels.

Indeed at most one selected label can be lost, because two would contain their own winner. A pair of distinct inputs sharing an answer y is either y and y+i, or y+j and y+i with j beating i, up to order. Charge the former to (U,i) with U=y and the latter to (U,i) with U=y+j. In both cases U⊆L_i. At most one pair of each kind is charged there, since in the second case j is the unique label of U losing to all other labels in U. The input probability product in either charge is at most μ(U)μ(U+i), as adjoining j cannot decrease the product probability of y+i. Their square-root factors sum to at most

    √K(U|U) + √K(U−j|U) ≤ √2,

dropping the second term if unavailable. The diagonal of C gives P. For each i the remaining sum 2 Σ_{U⊆L_i} μ(U)μ(U+i), divided by Σ μ(X)², equals t_i ∏_{j∈O_i}(v_j/2) by independence. This proves the claim.

For the following tail estimates suppose S has h labels and beats its complement in e matches. Among any specified labels outside S with at least a wins each, the first l win counts in increasing order sum to at least

    F(l)=max(a l, h l+l(l−1)/2−e).

This counts internal matches and wins over S. Hence the sum of 2^(−r_i) on those labels is at most

    T(h,e,a)=Σ_{l≥1} 2^(F(l−1)−F(l)).

Indeed the increments of F increase weakly. For any integer z, the sum of (z−r_i)_+ is the maximum of l z minus the first l win counts, including l=0. Replacing the prefix sums by F(l) bounds this by the sum of positive parts against its increments. Multiply by 2^(−z−1) and sum over positive z, using Σ_{z>r}(z−r)2^(−z−1)=2^(−r).

Consequently on any number n of fair bits, if only labels with at least a wins can be lost, the information is at least n−λ_a, where

    a                    0       1       2        3
    T(0,0,a)             2      7/4    21/16    57/64
    λ_a                  2      9/5    38/25    59/50.

Each λ_a exceeds log(1+√2 T(0,0,a)). The estimates include n=0.

If every label has at least three wins, the fair assertion follows at once. For the product assertion use S consisting of the h labels with exactly three wins, so h≤7 and e=h(7−h)/2. Give S probability 11/20 and the others 1/2. On S write v=81/101 and t=99/101 for the common factors. For a vertex of S with b wins inside S, use the chord bound v^b≤1−b(1−v³)/3 and sum using Σ b=h(h−1)/2. For an outside label losing l matches against S, use v^(h−l)≤v^h+l(1−v^h)/h and sum using Σ l=e. The result is

    Q ≤ (t/8)[h−h(h−1)(1−v³)/6] + v^h T(h,e,4) + e(1−v^h)/(16h),

with the last term omitted at h=0. All eight values give (101/100)^h(1+√2 Q)<1.83. These rational checks use √2<283/200.

## A local certificate

Choose a set L of vertices and let U consist of L together with all their beaten opponents. Write n=|U|, R=V∖U. Every vertex of R beats every vertex of L. Give U a product law of our choice and R fair independent bits. The chain rule gives

    I(X;Y) ≥ I(X_U;Y_U) + I(X_R;Y_R | X_U).

The first channel is averaged over the outside bits. A local input x has answer x or possibly x−i for its unique potential loser i. If i beats at least e_i labels outside U, the probability of the latter answer conditioned on x is at most 2^(−e_i), since none of those outside labels could have been selected.

To certify a lower bound on this first term, choose positive trial numbers w(x,y) on every allowed pair, zero otherwise. Put

    c(y) = Σ_x μ_U(x)w(x,y),      l(x,y) = log(w(x,y)/c(y)).

For each y the numbers μ_U(x)w(x,y)/c(y) form a probability law. Comparing the actual posterior with this law by nonnegativity of relative entropy gives I(X_U;Y_U)≥E l(X_U,Y_U). At x use the lower bound

    l(x,x) + 2^(−e_i) min(0, l(x,x−i)−l(x,x)),

omitting the correction if there is no loser. Multiply by μ_U(x) and sum to obtain a certificate B.

For the second term, all outside bits are revealed whenever X_L is nonempty. If the other labels have at least a wins in the whole tournament, we use the following upper bound D on the outside information loss. For a=3 simply take D=2 Pr(X_L=∅). For a=4 use

    D = Pr(X_L=∅) E λ_{max(0,4−n+|X_{U∖L}|)}.

Indeed given X_L empty and the other choices in U, a label lost outside beats none of the selected labels in U. Its wins inside R therefore number at least 4−n+|X_{U∖L}|. This index is at most three since L is nonempty. The fair tail estimate applies only to the eligible labels. In either case the combined bound is m−n+B−D.

## Reduction to at most seven vertices

Assume there is no vertex with zero wins. At most three have one win. If three do, they form a directed triangle losing to all outsiders, treated separately below. The minimum-three case has already been proved. Let L₀ be all vertices with one or two wins. It has at most five vertices by counting their internal matches. Use the following choices, with win lists sorted. Unless a=4 is specified take a=3.

* If |L₀|≥3, or its win list is (2,2), take L=L₀.
* For (1,1) or (1,2), append any vertex with three wins if one exists. Otherwise use L=L₀ and a=4.
* For (1) or (2), if at most one vertex has three wins append all such vertices and use a=4.
* For (1) with at least two vertices with three wins, append two of them.
* For (2) with at least two vertices with three wins, write x for the two-win vertex. Append one three-win vertex whose win set differs from {x}∪O_x. Such a choice exists since no two vertices have identical win sets.

This ensures each vertex outside L has at least a wins. In U=L∪N⁺(L) take e_i=0 for i∈L and e_i=max(0,a−r_i^U) for the other vertices, where r_i^U counts wins in U. For h=|L|, the number of extra vertices is at most Σ_{i∈L} r_i−h(h−1)/2. The listed cases therefore have n≤7.

The supplied integer check enumerates all tournaments on L of each listed profile, then all possible sets of extra vertices and all matches among them. Each extra vertex is encoded by the nonempty subset of L beating it. These masks can be sorted with repetitions. Their multiplicities must give exactly the prescribed win counts after adding internal wins. For (2,3) with a=3 the excluded win set is skipped as above. This is exhaustive, with harmless duplication. In all 1,127 cases the check proves

    B−D > n−29/20        at fair probabilities,
    B−D > n−1+1/4096     for one listed product law.

This proves both assertions except for the triangle.

## A final triangle

Suppose exactly three labels have one win. Their tournament T is a directed triangle losing to every outsider. Here the core U starts as T. We may enlarge it by appending a vertex losing every match in the remaining tournament, up to twice. Then every label outside U beats every label in U.

Use the same local certificate with L=U, e_i=0 and outside cost D=λ Pr(X_U=∅). For the fair assertion use just T and λ=2. The certificate gives B−D>3−29/20. This completes the fair assertion for all tournaments without a label losing every match.

For the product assertion append such outside vertices until none is available or two have been appended. Give each triangle bit probability 67/100 and each appended bit 51/100. Give all other labels fair probabilities. With zero or one appendage the remaining tournament has no label losing every match, or is empty. Hence use the just-proved fair assertion with λ=29/20. With two appendages use λ=2. In all three cases the checked certificate gives B−D>n−1+1/4096. This concludes the proof.

## Exact checks

Run `python3 -B results/omission_rank_information.py` with Python 3.11 or later and assertions enabled. [Code](../results/omission_rank_information.py) · [Output](../results/omission_rank_information.txt). No solver, seed or timeout is used. The calculation uses integer and rational operations. Its iteration is merely a way to find trial weights. Start q_x proportional to the product probability. For a node x with parent y=x−i try w(x,y) near 2^48 q_y/(q_y+q_x), rounded down and clipped between 1 and min(2^48−1,2^(48−e_i)). Set the stay weight to the complementary part of 2^48. For a node with no parent use the full stay weight. Replace q by the column sums and repeat 40 times, or 128 for the final triangles. No convergence is assumed.

At the final trial the checker recomputes every column sum and evaluates the certificate. For the logarithm of a positive rational it extracts an integer power of two, rounds the remaining mantissa down to 48 fractional bits and then extracts 18 binary logarithm digits by repeated squaring, rounding downward after each operation. At a step with lower approximation k+log z, where 1≤z<2, doubling gives 2k+log(z²). Rounding z² down and dividing it by two if it reaches two preserves a lower bound after adjusting the integer. Thus every rounded logarithm used is a lower bound. Taking the minimum of the two endpoint scores preserves this direction. The final positive margins are compared by exact rational arithmetic.

The proof controls arbitrary random answers satisfying tournament intervals on the product support. A limited extension to a global reset follows.

## A global reset when the total target rank is large

There is a useful extension. Let d be the number of tournament blocks and k=m−d. Only require the local intervals on inputs of size greater than d. With the same product law, the total information is still at least k if k≥195.

Indeed let t count the blocks without a label losing every match. There are d−t fixed bits, one in each other block, and n=k+t free bits, each with probability at least 1/2. Since a block without such a label has at least three labels, n≥3t. Modify the answer on the small-input event E to be the union of the local winners, leaving the other answers unchanged. This new answer Y* satisfies the theorem everywhere, so I(X;Y*)≥k+t/4096. On E, Y* contains only free labels since none of the fixed labels wins any match. Hence

    I(X;Y) ≥ I(X;Y*)−entropy(Y* | Y) ≥ k+t/4096−h₂(p)−np,

where p=Pr(E), by exposing the event flag and then the modified answer on E. At t=0 the event means every free label is absent, and the free labels are always exactly revealed by their own bits in Y. Otherwise Markov's inequality applied to 2 raised to minus the number of selected free bits gives

    p ≤ z=2^t(3/4)^n ≤ 2^(−n/13),

using 3^39<2^62. Since 2^t/t increases weakly for positive integer t, z/t≤3·2^(−n/13)/(n−2). Moreover h₂(p)≤z log₂(e/z)≤z(2+n/2). Therefore

    (h₂(p)+np)/t ≤ 3(2+3n/2)2^(−n/13)/(n−2)
                      ≤ 5·2^(−15) < 1/4096

for n≥195. This extension uses only on-support membership in the tournament intervals on large inputs and Y⊆X on all inputs. The general larger-loss product question and a global reset at small ranks remain open here.
