# A product input suffices at loss one

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · [A039 product question](../research/approaches/A039.md#outcome-and-next-test) · Ordinary proof

## Result

On m≥1 labels orient every pair toward one winner, writing i beats j if i wins. Let H(X) be any subset of X containing all winners on pairs inside X. There are independent input bits with probabilities determined solely by the tournament such that

    2^m Pr(H(X)=H(X′)) ≤ 2,

where X′ is an independent copy. If nobody loses every match, the right side improves to 248/125. Hence output Shannon entropy is at least m−1 bits, and in the latter case at least m−1+log₂(125/124), by Jensen's inequality for the negative logarithm.

This treats every increasing contraction with loss at most one. Choose a survivor on each pair and use monotonicity. The proof even permits unrelated interval choices at different inputs once the pair forcing holds. Only five bits ever need to be biased. Their probabilities belong to {3/5, 2/3, 7/10, 1}. A label losing every match can be fixed present, with all other bits fair. All other selected labels then survive, proving the assertion in this case, including m=1. The sharp constant 2 is attained by the rule always deleting one specified label.

## Charging collisions under a product law

Let O_i be the labels i beats, L_i the labels beating i, and r_i=|O_i|. Suppose for now that bit i is present with probability p_i in [1/2,1). Set

    s_i=2p_i−1,   v_i=(1−s_i)²/(1+s_i²),   t_i=(1−s_i²)/(1+s_i²),
    P=∏_i (1+s_i²),          Q=Σ_i 2^(−r_i) t_i ∏_{j∈O_i} v_j.

The scaled collision probability is at most P(1+Q). Use the loss-one charge in the [flow note](2026-12-14-omission-flow.md#one-deletion) with input probabilities μ. A common answer Y has only possible inputs Y and sets Y+i, since two lost labels would include a winner. For a nested pair Y,Y+i charge it to (U,i) with U=Y. For two incomparable inputs Y+j,Y+i, take j beating i and charge to (U,i) with U=Y+j. In both cases U⊆L_i. A charge is unique since H(U)=U distinguishes the nested case, and otherwise H(U) recovers Y. The product of the input probabilities is at most μ(U)μ(U+i), since in the incomparable case adding j to Y+i cannot reduce its probability. Thus the collision probability is at most

    Σ_X μ(X)² + 2 Σ_i Σ_{U⊆L_i} μ(U)μ(U+i).

The diagonal gives P/2^m. Relative to the diagonal the i-th term has factor 2p_i(1−p_i)/(p_i²+(1−p_i)²)=t_i at i and (1−p_j)²/(p_j²+(1−p_j)²)=v_j/2 at each j in O_i. This proves the estimate.

## An elementary degree bound

Take a set S of h labels, beating the other labels in a total of e matches, and put R=V∖S. Suppose each label of R has at least a wins in the whole tournament. In increasing order, the first l win counts in R sum to at least

    F(l)=max(a l, h l+l(l−1)/2−e).

Indeed they include their internal wins and at least h l−e wins against S. Consequently

    Σ_{i∈R} 2^(−r_i) ≤ T(h,e,a) = Σ_{l≥1} 2^(F(l−1)−F(l)).

For a proof let Δ_l=F(l)−F(l−1), an increasing sequence in the weak sense. For every integer z, summing (z−r_i)_+ over R gives the maximum of l z minus the first l win counts, including l=0. Replacing those sums by F(l) can only increase it. The resulting maximum over 0≤l≤|R| equals Σ_{l=1}^{|R|}(z−Δ_l)_+. Multiply by 2^(−z−1) and sum over positive z, using Σ_{z>r}(z−r)2^(−z−1)=2^(−r) for integers r≥0.

In particular T(0,0,0)=2, so fair input on any tournament gives scaled collision at most 3. All the degree bounds used below have F(l)=h l+l(l−1)/2−e for l≥8, making the tail after eight equal to 2^(1−h−8).

For p_i=3/5 write v_i=v=8/13 and t_i=t=12/13. For p_i=7/10 write v_i=w=9/29 and t_i=u=21/29. Fair bits have both factors one. Unspecified bits below are fair.

## No label has exactly one win

We already treated any label with no wins. Take S to consist of those with exactly two wins. Then 0≤h≤5 by counting internal matches, e=h(5−h)/2, and the rest have at least three wins. Give S probability 3/5. For i in S let b_i count its wins inside S. Then 0≤b_i≤2 and Σ b_i=h(h−1)/2. By convexity v^b lies below the chord from b=0 to b=2. Thus

    Q_S ≤ (t/4)[h−h(h−1)(1−v²)/4].

For j in R write l_j for its losses to S. Then Σ l_j=e. Use the chord for v^(h−l) from l=0 to l=h and 2^(−r_j)≤1/8 to obtain

    Q_R ≤ v^h T(h,e,3) + e(1−v^h)/(8h),

omitting the last term at h=0. Here P=(26/25)^h. Substitution gives the following upper bounds.

    h            0        1          2           3             4               5
    T          57/64    45/64      35/64       13/32          7/32           1/16
    P(1+Q)    121/64   183/100   60231/32500  29313/15625  721041/390625  17138592/9765625

All are below 248/125.

## Exactly one label has one win

Let x beat only y. Give x probability 7/10 and y probability 3/5. Use S={x}, so T=T(1,1,2)=15/16. The contribution of x to Q is u v/2. Every label other than x,y beats x. If y has at least three wins, then

    Q_R ≤ w T + (t−w)/8.

If y has two wins, all the other labels of R beat y except for these two opponents. Thus

    Q_R ≤ w v T + (t−w v)/4 + 2 w(1−v)/4.

With P=(29/25)(26/25) the scaled bounds are respectively 9593/5000 and 248/125.

## Exactly two labels have one win

Write them x,y with x beating y, and y beating z. Give x,z probability 3/5 and y probability 7/10. Use S={x,y} so T=T(2,1,2)=5/8. Every label in R beats x and all except z beat y. Hence

    Q_S = t w/2 + u v/2,        Q_R ≤ v w T + v(t−w)/4.

With P=(26/25)²(29/25) the scaled bound is 30968/15625, below 248/125.

## Three labels have one win

There are at most three by counting internal matches. These three form a directed triangle, each losing to every outside label. Give each triangle bit probability 2/3. All outside bits are fair. A sharper collision calculation handles this case.

For each outside output Z let M_Z be the number of outside inputs giving Z when the triangle is absent. As the restricted rule still respects its tournament, the fair bound above gives E_Z M_Z²≤3 for uniform Z, also when there are no outside labels.

Whenever any triangle label is present, every selected outside bit survives. Group all inputs according to their outside output Z, using probability units 2^(−(m−3))/27. An empty triangle contributes M_Z units on the empty triangle trace. For nonempty triangle inputs the outside input is exactly Z. Each triangle singleton has mass two, each pair four, and the full triangle eight. A singleton survives or disappears. Every pair forces its winner, and these three winners are distinct. Full selection forces all three labels.

If r singletons disappear, the sum of squared masses in this group is at most

    (M_Z+2r)² + (3−r)6² + r 4² + 8².

Indeed a pair can merge only with the singleton of its own winner. The quadratic in r is convex, so the maximum on [0,3] is at an endpoint. Writing M=M_Z this gives

    M²+172+12(M−2)_+ ≤ 172+(5/2) M²,

since (M−2)_+≤M²/8. After averaging, the scaled collision is at most

    (8/729)(172+15/2)=1436/729 < 248/125.

This completes the proof. The product question for larger loss remains open. The estimate does not require a stationary mixture. The assignment-specific law here is consistent with the [lower bound for lists fixed in advance](../research/claims/C031.md).

## Checks and scope

Run `python3 results/omission_rank_product.py` with Python 3.11 or later, with assertions enabled. The [direct checks](../results/omission_rank_product.py) use integer and rational operations. [Output](../results/omission_rank_product.txt). No solver, random seed or timeout is used.

Independently of the charging argument the program maximizes the collision probability over all allowed choices of rows for every tournament on one through five labels. Direct an edge from each input to the result of deleting its only possible loser when one exists. These edges form a forest, since each parent is smaller and unique. In decreasing mask order, visiting children before parents,, keep two optima for each node, according as it sends its own mass to its parent or keeps it at the node. For every choice at the children, add the child optima to the square of the mass collected at the node. A root must keep its mass. This enumerates all allowed combinations since no mass moves twice. For one or two labels every tournament has a sink.

At loss one, at least one of the different labels of two incomparable colliding inputs can be deleted from their union without deleting a pair winner. It need not actually disappear there. Both singletons could return ∅ and their pair could return itself. At loss two even this possibility fails. On four labels modulo four choose i+1 on the triple missing i and use the unions of winners. Two disjoint pairs both return ∅ while their union forces all four labels. This obstructs the charge. Can one choose product biases with a Shannon bound of m−d even if the collision estimate must be relaxed?
