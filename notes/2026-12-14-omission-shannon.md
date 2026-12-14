# Why the five-label compression cannot lower stationary Shannon entropy

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · [Exchange law](2026-12-14-omission-flow.md) · Ordinary proof and finite certificates

## Result

On each of any finite number of disjoint blocks choose one winner on every (d_i+1)-set, 0≤d_i<m_i, where m_i is the number of labels in block i. All entropies below are Shannon entropies in bits unless an order is specified. Write G_i(x) for the union of those winners on subsets of x. Sample the blocks independently by the stationary scheme. On block i first choose a d_i-set from any stationary law of its exchange chain, then add each remaining label independently with probability 1/2. Write X_i for the result and k_i=m_i−d_i. Allow arbitrary independent auxiliary randomness, including additional marker coordinates.

Let an output Y on all these labels satisfy, on the sampled inputs,

    G_i(X_i) ⊆ Y_i ⊆ X_i

on every block, where Y_i is the projection. Require that, for each fixed setting of all other inputs and auxiliary randomness, Y_i increases with X_i on its support. No restriction on its dependence on the other blocks is needed. If each block has m_i≤5 or k_i≤2 we have

    entropy(Y) ≥ Σ k_i.

Each occurrence of the specific five-label block of the collision counterexample gives **more than 1/50 extra bits** above this bound. In particular no simultaneous choice of words on many layers, or additional independent markers, can turn that counterexample into a Shannon deficit while preserving monotonicity and those local lower endpoints. The output may be chosen using the other blocks. This result does not treat all exchange schemes. The certificate for the five-label example can be checked on 32 columns alone, without the exhaustive search.

## An information certificate

For one block omit subscripts. Let μ(x)=n_x/(D·2^k), where n_x is the sum of the stationary integer weights of d-sets inside x and D the sum of all stationary weights. Only use x with n_x positive. Write I_x=[G(x),x]. Pick positive numbers r(x,y) for y in I_x with

    Σ_{x:y∈I_x} n_x r(x,y) ≤ D                    (each y).

The numbers n_x r(x,y)/D, with zeros off the interval, form a subprobability on x at each fixed y. Comparing the conditional law of X given Y=y with that subprobability by the log-sum inequality yields

    I(X;Y) ≥ k + E log₂ r(X,Y).

Indeed the conditional relative entropy against μ is bounded below by the conditional expectation of log₂(2^k r). Averaging gives the displayed estimate. For independent blocks,

    entropy(Y) ≥ I((X_i)_i ; Y) ≥ Σ I(X_i ; Y_i),

by the chain rule and the fact that conditioning reduces entropy. Thus separate certificates suffice. Equivalently take the product of the r’s and compare the joint posterior to the product of the column bounds. This latter proof works because the input law factors even when the outputs are coupled. In applying a local comparison to a product, conditioning on a particular input of the block leaves the law of the other inputs and auxiliary random bits unchanged. Hence the event probabilities are increasing. If block laws are mixtures of closed-class laws, first condition on the choices of classes. The assertion survives mixing by concavity of entropy.

To make the expectation nonnegative, start with r(x,y)=s_x where ∏ s_x^(n_x)≥1. We may also choose two positive-mass inputs u⊊v, an increasing event E on the output block, λ>1 and positive integers a,b with a n_u=b n_v. When E occurs, multiply r(u,y) by λ^(−a) and r(v,y) by λ^b. By monotonicity,

    Pr(E | X=v) ≥ Pr(E | X=u),

so the added term in the expected logarithm is nonnegative. Multiple comparisons may be used. The capacity test above is performed **after** the changes. This correction uses precisely the information lost by optimizing points separately on one layer.

## An explicit certificate for the block used in the counterexample

Use the ten triple winners on five labels in increasing mask order,

    4   1   8   4   16   16   4   16   2   16.

As in the flow note the unique stationary weights on pairs 3,5,9,10,12,24 are 2,2,1,4,1,2 with D=12. Here are the positive inputs with row multipliers.

    x      3    5   7    9   10   11   12  13   14   15   19
    128s 208  114  99  111  114  155  167  83  148  120  100

    x     21   23  24  25   26   27  28   29   30   31
    128s 308  139  76  94  162  148  94  136  139  128

When y meets mask 3, divide the row multiplier at input 3 by four and double the row multiplier at input 7. This uses 3⊊7 in bit notation and n₃=2, n₇=4. All 32 capacity inequalities hold and

    (∏ (128s_x)^(n_x))^50 > (2·128^50)^96.

This proves a strict gain greater than 1/50. No optimization claim is needed.

## All local winner tables through five labels

Run `python3 -B results/omission_rank_shannon.py` with Python 3.11 or later and assertions enabled. [Code](../results/omission_rank_shannon.py) · [Output](../results/omission_rank_shannon.txt). There is no solver, seed or timeout. For each winner table up to relabeling the program uses the existing exact closed-class and stationary equations in `results/omission_rank_flow.py`. It obtains the following certificates, each independently checked by integer arithmetic.

* 361 closed classes use s_x=1 without corrections.
* 207 use varying row multipliers alone.
* 9 use row multipliers and a single comparison between two nested inputs.

All 577 class cases pass. The search for multipliers uses 160 fixed integer updates followed by scaling. The proof only uses the directly checked capacities and products. The code separately checks the explicit certificate above.

## Arbitrary block sizes at ranks one and two

The result also allows blocks of any size with k≤2, using r(x,y)=1. At rank one the stationary d-set is unique and every added label is forced.

At rank two work in complements. A state is a pair. Keep one uniformly chosen member i, replacing the other by f(i), the winner on V∖{i}. The kept member evolves by staying or applying f with equal probabilities. A stationary class therefore uses the edges of a directed cycle of f, with uniform weight per oriented edge, including the two orientations when the cycle length l is two. The input complement S is a fair subset of the edge.

Fix the output complement T. The scaled weights 4 Pr(S) are one at the empty input, 2/l per cycle singleton and 1/l per oriented cycle edge. Empty S requires T to avoid the entire cycle by the winner constraints. If T misses the cycle entirely the empty input is the only possibility. Otherwise let t>0 be the size of T on the cycle and let r count cycle arcs leaving T. An allowed singleton i must belong to T and have f(i) outside T, giving at most r choices. An allowed edge lies in T, giving at most t−r choices with orientation. The total scaled weight is at most (2r+t−r)/l≤1 because the r destinations outside T are distinct. This proves the unit certificate. Together with the finite test, these blocks can be mixed arbitrarily in the independent products.

## Consequences for the two constructions in the flow notes

In the [single-winner construction](2026-12-14-omission-flow.md#implementing-the-choices-with-single-winners) all the dummy labels are present in the stationary input. Each block contains at least two letters. Any local triple winner is forced by using that triple, two letters from every other block and all dummies. The old count is 2t+1, so this is an ordinary winner. Thus the hypothesis holds on the entire product support and Shannon entropy exceeds 3t+t/50.

In the [boundary construction](2026-12-14-omission-interior.md), all B and unused labels are forced present. The old assignment input lies inside K. A small input of size at most 34b is fixed, so it only enlarges the complementary contraction. An ordinary input preserves the local lower intervals. When the old contraction is reset at size r, all old blocks are pairs and the old identity coordinates are absent, so all those lower endpoints are empty. The same applies to the outer reset. All k−3t identity bits have their original lower endpoints. Hence the lifted Shannon entropy exceeds k+t/50 as well.

There is also a conditional version on this latter construction. Write Z for the contraction output. For v in a five-label block or an identity position, the event F={v∈Z} is increasing and has probability at least 1/8 by taking the relevant block full or the identity bit present. Use the product certificate on all blocks and identity bits. Conditioning on F contributes at worst log₂ Pr(F) to its lower bound. In detail the new prior μ_F is at most μ/Pr(F) on each input, so the same subprobability comparison gives

    entropy(Z | F) ≥ k + E[Σ log₂ r_i(X_i,Z_i) | F] + log₂ Pr(F).

Under the event F the comparison corrections still have nonnegative mean, now using the increasing event F intersected with the event that Z_i meets mask 3. Indeed for the two rows being compared the other inputs have a common law before conditioning, and the intersection is increasing. The uncorrected sum Σ log₂ s_(X_i) has mean greater than t/50 and variance O(t) by independence and boundedness. Cauchy–Schwarz bounds the loss in its conditional mean by O(√t). The k−r final independent identity bits have fair outputs. Failing the interior size condition forces one of their two binomial tails within O(d) of an endpoint, of probability 2^(−Ω(k)) since d=o(k). Dropping this event changes the conditional entropy by o(1) by the chain rule and the support bound m. Consequently

    entropy(Z | F and interior) ≥ k+t/50−O(√t).

Complementing preserves these entropies. For B and unused labels the low conditional support estimate in the interior note still applies. Neither the full stationary Shannon question nor the original image bound is settled by this argument.

The next test for this approach is whether every local winner system admits an information certificate with finitely many monotonicity comparisons. Failure of this sufficient test would still require a separate monotone construction to disprove the entropy target.

## Why the certificate test is natural

There is an exact interpretation of the best achievable gain, allowing arbitrary positive real row multipliers and comparisons of all increasing output events. In describing the optimum, do not require the product of the row multipliers with exponents n_x to be at least one. That inequality is the test for a nonnegative gain. Let K range over stochastic kernels on the stated intervals whose probabilities of each increasing event are nondecreasing on comparable inputs. A mixture of monotone maps qualifies. This stochastic condition alone need not provide a common random monotone map.

The supremum certificate bound is precisely the minimum of I(X;Y) over these K. To see this, first use positive factors R on the intervals with Σ_x μ(x)R(x,y)≤1 for each y, i.e. R=2^k r. For a fixed R minimize E log₂ R(X,Y) over K. This is a finite linear program with a row-sum equality per x and an inequality for each increasing event and ordered input pair. Its dual takes the largest mean of row constants which, after adding nonnegative multiples of the event differences, lie pointwise below log₂ R. In detail a multiplier t for (u,v,E) contributes −t/μ(u) at (u,y) and +t/μ(v) at (v,y) when y is in E. Exponentiating and replacing R by that smaller array gives exactly the certificate form. Finite linear programming duality applies since the primal polytope is nonempty and compact.

For the reverse information inequality, fix any kernel W positive everywhere on the permitted intervals, and choose feasible K minimizing I for the smoothed kernel K'=(1−ε)K+εW. Its output law ν' is positive at every used output. Put R(x,y)=K'(y|x)/ν'(y). Then the column constraint holds with equality. Differentiating mutual information along line segments toward other feasible kernels shows K minimizes E log₂ R under the unsmoothed linear objective. The constants from differentiating u log u cancel. This minimum is at least

    [I(K')−ε H(X)]/(1−ε),

since E_W log₂ R ≤ I(W) ≤ H(X) by the same column comparison. Feasibility is never required of the auxiliary W beyond the interval and row constraints. As ε tends to zero, uniform continuity on the finite kernel simplex gives the asserted optimum. Thus a strict lower bound for every stochastically monotone kernel can always be detected by this form of certificate. Conversely, a stochastic kernel with too little information would first disprove the certificate route.
