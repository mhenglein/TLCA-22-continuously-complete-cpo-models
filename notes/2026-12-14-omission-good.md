# What is lost in collisions of good inputs?

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof

## The estimate

Let H be an increasing contraction on subsets of m labels V, losing at most d labels. Choose at most one winner on each pair, always from the output of the pair. Say the winner beats the other label. We may leave a pair without a chosen winner even if its output is nonempty.

Call X good when **every outsider beats a member of X**. This uses just the chosen matches. Let G be the family of good inputs, F any upward family, g=|F∩G|. Let W be the total weight of a fractional point cover of the intervals [H(X),X] for X∈F∩G. Thus each point p⊆V has weight w(p)≥0 and each interval contains weight at least one. In particular W can count the distinct outputs on those inputs.

**Theorem.** For d≥3,

    W ≥ g / min(2^(d−2), c^d),      c < 1.503.

More precisely c is the limit of the 2^j-th roots of 1,2,5,26,677,…, starting at j=0 and iterating z↦1+z². The c^d estimate holds also for d=0,1,2. It improves on 2^(d−2) from d=5 onwards.

If each pair without a winner has a common victim, meaning a third label beaten by both, then G contains at least one side of every complementary pair. Indeed two failing outsiders on opposite sides could not beat each other, and could have no common victim. For nonempty V, |G|≥2^(m−1), hence g≥|F|/2 by [positive correlation](2026-12-14-omission-upward.md#an-upward-selector-in-the-second-case). Thus W≥|F|/2^(d−1) for d≥3, the larger alternative of the [proposed dichotomy](2026-12-14-omission-two.md#scope-and-next-test) for F the entire cube. For d=2 see the [interval repair](2026-12-14-omission-tree.md#an-arbitrary-upward-family), which may use inputs outside G.

**Omissions.** Under this same common-victim premise at d≥3, every label i surviving on any pair belongs to at least 2^(m−d−1) distinct outputs. Indeed take F to require that pair. It has size 2^(m−2), and every interval counted forces i. The same bound applies to the weight on points containing i in any fractional cover of all intervals. There is at least one such i when m≥2, since with no chosen match the common-victim premise fails. For the actual image these occurrences give omissions in the complementary extensive map. If the small inputs are subsequently reset, this argument need no longer apply.

More generally |G|≥2^m(c/2)^d suffices for the full matching count |F|/2^d by positive correlation. This does not resolve the all-ranks problem. After resetting all small inputs in the single-winner formulation, the only good input at d≥2 is V.

## Why the union helps

Use just the inputs in F∩G below. Write l(X)=|X∖H(X)|. At each X allocate one unit of the weight on its interval. In symbols choose a(X,p) in [0,1], zero off this interval, with ∑_p w(p)a(X,p)=1. For two inputs define

    r(X,Y)=∑_p w(p)a(X,p)a(Y,p).

The diagonal r(X,X) is at most one. A positive r requires meeting intervals. For distinct X,Y with r(X,Y)>0 set

    U=X∪Y,    A=U∖X,    B=U∖Y,    L=U∖H(U),    e=d−|L|.

Each a in A beats someone in X by goodness and nobody in Y since H(Y)⊆X. Thus the labels it beats in U form a nonempty subset of B. The reverse holds for b in B. Both sides are nonempty. Following wins yields an alternating cycle of length at least four, so each side has size at least two. All members of A∪B survive on U. Consequently

    l(X) ≥ |B|+|L|,       l(Y) ≥ |A|+|L|.

Here H(X)⊆Y and each member of L lies in X but cannot survive there. The union U is again in F∩G.

## Bounding all collisions with the same union

Hold U fixed. For each member v of U beating someone there choose one such label f(v), the same choice for all pairs. For each even cycle of this partial function take an independent fair alternating coloring in black and white. Color predecessors oppositely to their successors, leaving other vertices uncolored.

The support A∪B is closed under f, with sides alternating. Write s for the number of cycles in this support, all even, of length at least four. For an **ordered** pair X,Y the event that A is black and B white has probability 2^(−s). The required colors fix one choice on each of the s cycles and then follow back along the arrows. Keep just these pairs for the given coloring.

* The union A* of the black sides of all kept pairs has size at most e. Indeed the intersection of all their inputs Y contains A* and L. Its output must miss both sets, by monotonicity and the individual losses. These sets are disjoint. The white union satisfies the same estimate.
* For each fixed black side A the sum of r(X,Y) over the kept pairs using it is at most one. Here X is fixed, and the distinct Y have disjoint intervals. Indeed if b lies in B but not B′, it survives on Y′ because it beats a member of A⊆Y′, yet is absent from Y. If necessary interchange B,B′. Sum over points using the one unit allocated at X. The same holds for the white sides.

For 0<t≤1 we get the ordered-pair estimate

    ∑_{X≠Y, X∪Y=U} r(X,Y) t^(l(X)+l(Y)) ≤ t^(2|L|) ((1+t²)^e−1).       (1)

Indeed multiply each kept term by 2^s before averaging. Drop t^(2|L|) from both sides using the preceding loss estimate. Bound t^(|A|+|B|) by the average of t^(2|A|) and t^(2|B|). On the black side we now sum at most 2^s t^(2|A|) per different A. For every cycle occurring in a kept support, A contains either all its black vertices or none. If there are h≥2 such black vertices the factor 1+2t^(2h) is at most (1+t²)^h. Off the cycles allow arbitrary choices in A*. Subtract one for the forbidden empty A. The white estimate is identical. Taking expectations gives (1).

At t=1 there is also the bound

    ∑_{X≠Y, X∪Y=U} r(X,Y) ≤ 2^(e−1).                                  (2)

In fact if any pairs are kept and j≥1 cycles occur among their supports, the sum with the 2^s factors is at most 2^(e−2j)(3^j−1), using at least two black vertices per cycle and requiring at least one cycle. Now 3^j−1≤4^j/2 for j≥1 by induction. If e<2 no pairs occur.

## Iteration

Put Z(t)=∑_X t^l(X). Assume g>0 so W>0. Cauchy–Schwarz applied at the points gives

    Z(t)^2 / W ≤ ∑_{X,Y} r(X,Y)t^(l(X)+l(Y))
               ≤ (1+t²)^d Z(t²/(1+t²)).

The second step groups by union and adds the diagonal to (1). Start with t=1 and write z=1/t. At one step z changes to 1+z². For z₀=1 and z_{j+1}=1+z_j² this yields

    g/W ≤ z_j^(d/2^j) (Z(1/z_j)/W)^(1/2^j).

The first factor telescopes. The second is at most (g/W)^(1/2^j), tending to one. The logarithms of z_j^(1/2^j) increase by 2^(−j−1) log(1+z_j^(−2)), a summable sequence. From j=4 on the remaining increase is at most 1/(16·677²). Using exp(x)≤1/(1−x) for 0≤x<1 gives c<1.503 by raising to the sixteenth power.

## The smaller losses

Let a count the inputs with loss at most one and b the rest. Each of the first a intervals meets no other interval in this family. On the remaining intervals the available cover weight is thus at most W−a. If b=0 we are done. For b>0 use Cauchy–Schwarz there, the diagonal bound and (2). For K=2^(d−2) this gives

    b²/(W−a) ≤ b + 2Ka + (K/2)b.

Indeed each low-loss union receives at most 2K in ordered-pair weight and every other union at most K/2. At d=3 the final term vanishes since e<2 for these other unions. Then W≥a+b²/(b+4a)≥5(a+b)/9 by (b−2a)²≥0. At d=4 the bound gives W≥a+b²/(3b+8a)≥(a+b)/4, using b²+ab+24a²≥0. For d≥5 use 1.503^d≤2^(d−2). This proves the theorem.

## Checks and next step

[Program](../results/omission_rank_good.py) · [Output](../results/omission_rank_good.txt). Run `python3 -B results/omission_rank_good.py` with Python 3.11 or later and assertions enabled. All 3, 27, 729 and 59,049 partial match orientations on two through five labels respectively are tested, with H returning the union of the chosen winners. Test (1) at t=1,1/2,1/5,1/26 and (2) directly, without using the coloring. One allocation puts a unit at each lower endpoint. A second spreads a unit uniformly on each interval and gives each point the largest of its allocations as its cover weight. There is no seed, solver or timeout.

The local bound (2) is sharp for every d≥2. Take four cyclic wins on a square, with alternating sides A₀ and B₀. Add d−2 pairs (xᵢ,yᵢ). Each xᵢ beats one fixed vertex of B₀ and each yᵢ beats one fixed vertex of A₀. Return the winners of all these chosen matches and both labels of each fully selected extra pair. There are at most two losses on the square and one per extra pair, with equality on A₀ and all xᵢ together. For each subset J of extra indices, omit A₀ and all xᵢ indexed by J for one input, or B₀ and the corresponding yᵢ for the other. Both are good and both return exactly the extra pairs outside J. Thus with the first allocation the full union receives 2^(d−1) ordered pairs, attaining (2). The program checks d=2 through 6. This example concerns the local inequality only.

The next question is how to replace the pair witnesses. When a winning label requires several companions, the forced alternating cycles used in (1) can disappear. The estimate above gives no uniform density of good inputs then.
