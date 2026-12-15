# Deleting labels when one extra incident value is available

15 December 2026 · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · [A040](../research/approaches/A040.md) · Ordinary proof and finite checks

**Result.** Use the [rank-seven setup](2026-12-15-a040-122.md#1-prices) on m labels at a fixed image budget with m minimal. Fix a centre i. Let its e incident values be all distinct C({i,y}) for y≠i. Fix a minimum cover by r≥7 maximal incident values and put t=m−1−r and Δ=Σ_B(m+1−r−|B|) over the e incidents. When e=r+1, let G count the good positions as in [the two pair inequalities](2026-12-15-a040-122.md#2-single-and-repeated-pairs). Then **each isolated position has at least e−G−1 repeated partners with frequency two**. We also strengthen the [deletion bounds](2026-12-15-a040-delete.md). For instance with m=16 or 17, r=8, e=9 and G=6 we obtain Δ≥t+8, in place of t+5, and at least six terms of frequency two at isolated positions.

The [control](../results/a040_overnight_triangledelete.py) supplies simultaneous lower bounds on Δ, unlisted positions, strict improvements and frequency-two terms. The proof keeps the cover and its generating partners fixed.

## 1. Choosing private labels

Assume e=r+1. For a label y≠i define its support to be the set of incidents at i containing y. Write I_y for the incidents at y. The shared frequency f_iy=|I_i∩I_y| is at least one and at most the size of this support. An incident B at i is good if some y with B∈I_y has f_iy=1, and isolated otherwise.

Call an incident private here if some label has singleton support consisting of that incident. Such an incident is good. Let l be the number of incidents without a private label. These include the one extra incident E outside the retained cover. Thus 1≤l≤e and G≥e−l.

For any two of these l incidents there is a label supported on exactly that pair. Indeed deleting both leaves r−1 incidents, which cannot cover the ground set. A label left uncovered cannot have singleton support. Choose one such label on each pair. They are distinct, and distinct from a choice of one private label for each of the other e−l incidents.

In particular every pair of isolated positions forces a different label y with f_iy=2 shared on precisely that pair. Its own pair value with i is one of the two, and frequency one would make that position good. This gives

    N=(e−G)(e−G−1)

ordered contributions from i at isolated positions with f=2, and the same number into i. There are at least N/2 distinct repeated partners. For inequality (1) of [the proof of 122](2026-12-15-a040-122.md#first-inequality), replace its bonus at e=r+1 by N(5/3−a), where a=2/(m−2). Each indicated incoming term at an isolated target pays at least 8/3 after clipping. The outgoing terms give the same constraint as in its certificate, now with the larger N. For the older [120 payment](2026-12-15-a040-120.md#2-the-extra-contribution-when-er1) use N(3−a) instead. Each version replaces the corresponding previous bonus at i.

For the r private representatives within the retained cover take the e−l singleton choices and the l−1 pair choices involving E. Exactly Y=l−1 of these representatives are in E. We use this choice throughout. No change is made to the actual partners that generate the retained incidents.

Put h=binom(Y,2). The full set of chosen labels, including all the pair choices, has size r+h. Thus t≥h. On the remaining t−h labels let s_v count the incidents at i omitting v. We have 1≤s_v≤e−1 by trivial intersection and coverage. Counting sizes gives

    Δ = t + r h + 1 − Y² + Σ_v(s_v−1).                                  (1)

Indeed the support sizes of the chosen labels sum to e−l+2 binom(l,2), and each remaining label has support size e−s_v. Subtract all these sizes from e(m−r).

For Y≥3 we use (1) alone, giving Δ≥t+3r−8 or better. For Y=0 or 1 every incident meets the retained private representatives at most once. Apply the [sparse deletion bounds](2026-12-15-a040-delete.md#3-bounds-in-the-sparse-case), keeping the extra 1−Y in (1) beyond the sum of the s_v. It remains to handle Y=2.

## 2. The three pair witnesses

Now l=3 and h=1. Write R₀ for the r+1 chosen labels. Three of them are the pair witnesses on the three nonprivate incidents, forming a triangle. Each of these incidents meets R₀ in exactly two labels, and every other incident meets R₀ once. In particular

    Δ = t+r−3+Σ_v(s_v−1).

Order the t−1 remaining labels by decreasing s_v. For 0≤u<t−1 let U be the first u and L the rest. Keep R=R₀∪U besides the centre, deleting L. Use every such cut for which

    max_{v∈L} s_v + u ≤ 3.                                                (2)

Assign each label y≠i its actual incident C({i,y}). On R₀ the only choices are the three triangle labels, each assigned to an endpoint of its edge. At most one incident receives two of these labels. Thus any s incidents receive at most s+1 partners in R₀. For v∈L at most s_v+1+u≤4 members y of R have v missing on C({i,y}). The [deletion theorem](2026-12-15-a040-delete.md#1-the-deletion-theorem) applies, since |R|≥6.

It requires at least 2|L|+1 distinct increasing blocks. Each is an old value generated on {i}∪J with J⊆R, missing some v∈L, and having trace of size at least two on R. Every such J has at most four labels. Let o count v∈L with s_v=1. At most A blocks are incident, where

    A = min(e, 3+ue−Σ_{v∈U}s_v, Σ_{v∈L}s_v−o+min(o,⌊(t−1)/2⌋)).

For the second entry only the three triangle incidents already meet R₀ twice. The others must meet U. For the last entry, an incident uniquely missing some v must have at least three actual partners. Otherwise deletion of v alone would require three increasing blocks from that incident and at most one further input with both partners, as in the sparse deletion proof. Each incident has at least one partner and m−1−e=t−1 partners remain after assigning one to each. This proves the bound.

### Counting eligible inputs

Set F(n)=2ⁿ−1−n and b₀=F(2+u). At least n₀=2|L|+1−A nonincident blocks are required. These need different J of size at least two. We have

    n₀ ≤ b₀ + Σ_{v∈L, s_v≥2} (F(s_v+1+u)−b₀).                            (3)

To see this, count subsets of the partners in R assigned to the s_v incidents omitting v. When s_v=1 the union of all such families has size at most b₀. Distinct incidents have disjoint partner groups. On R₀ at most one group has size two, and the others have size at most one. The u further partners maximize the sum of F by all going to a largest group, since consecutive differences of F increase.

For s_v≥2 a family with fewer than s_v+1+u available partners contributes at most F(s_v+u)≤F(s_v+1+u)−b₀. This follows from (2) or directly by taking the difference. Every family attaining the full partner count includes all of U and the two R₀ partners of the unique incident receiving two. Hence these full families have at least b₀ common subsets of size at least two. Moreover each full family already contains every subset counted at s_v=1. Every incident outside its set of missing incidents has no partners in U and at most one in R₀. Taking one full family first when there is one proves (3).

### Unlisted and strict positions

Use any fixed list of distinct lifts on two to four retained representatives besides i, choosing one generator per lift, as in [the sparse argument](2026-12-15-a040-delete.md#3-bounds-in-the-sparse-case). Let X count nonincident positions outside that list, and let W count listed lifts on two or three retained representatives with strict size cap at the chosen input. Then

    X ≥ n₀ − Σ_{v∈L} F(s_v),                    X+W ≥ n₀.                 (4)

Indeed a listed lift missing v uses only retained incidents missing v, even if its generating partners are outside R. There are at most s_v≤3 such incidents. Every listed increasing block therefore uses at most three retained representatives and has strict cap by the deletion theorem. Maximize the two bounds in (4) independently over the cuts and zero. These bounds apply to the same fixed list throughout.

## 3. Exact comparison and scope

For r≥7, e≥r, t≥e−r and 0≤G≤e, call `levels(r,e,t,G)` in the [control](../results/a040_overnight_triangledelete.py). Some returned quadruple (D,x,z,N) must satisfy

    Δ ≥ t+D,                X ≥ x,                X+W ≥ z,

with the frequency-two guarantee of §1. At e=r+1 the function tries all canonical Y from max(0,r−G) through r with binom(Y,2)≤t, using the same N throughout. For Y=2 it enumerates the nonincreasing lists of s_v, rejects a failed (3) and uses (4). Once a row with x=z=0 occurs, larger deficit sums cannot help the minimization. The list starting with 4,3,2 and continuing with ones, truncated to length t−1, skips all cuts. Coordinatewise dominated rows can be dropped.

For e=r one needs G=r and uses the sparse table. For e≥r+2 the function retains the [previous deletion table](2026-12-15-a040-delete.md#4-finite-comparison-and-rank-seven) with the [good-position bound](2026-12-15-a040-119.md#3-how-many-positions-are-good), taking the maximum of D and (r−3)max(0,2r−e−G). Both cases use N=0. Apply the same price increments and list choices as in [122](2026-12-15-a040-122.md#1-prices), minimizing over the returned rows. An empty table excludes that profile.

Run with Python 3.12.4 and assertions enabled.

    python3 -B results/a040_overnight_triangledelete.py | diff -u results/a040_overnight_triangledelete.txt -

The [transcript](../results/a040_overnight_triangledelete.txt) includes support tests at five incidents, direct partner subset counts on eight incidents and a second traversal without early stopping on 27 small tables. The comparison tests necessary conditions only. It gives no realization or formal proof and leaves the overall rank-seven count unchanged by itself. The next test is to insert these bounds in the global price comparison.
