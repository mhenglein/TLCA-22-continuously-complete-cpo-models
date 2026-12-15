# Intersections of incident values force 113 at rank seven

15 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proof with finite rational comparisons

**Theorem.** Every increasing extensive assignment of proper subsets on all inputs of size less than seven, including ∅, has at least **113** distinct values on any finite ground of size m≥7.

The earlier [bound of 112](2026-12-15-a040-seven.md) used pair traces and a comparison over histograms. Here a singleton argument pays for most cases. Equality leaves enough information to distinguish seven further pair values.

## The extra incident cost

Suppose the budget is 112 and minimize m among examples meeting it. As in [C028 §3](../research/claims/C028.tex), 9≤m≤33, the empty set and singletons are fixed, every coatom occurs and no six-set is free. These facts apply at every budget through 126. The proofs of the local costs in C028 §§3–4 use only these conditions, extensivity, properness and monotonicity. We use the notation and the rank-six projection Q of the [previous comparison](2026-12-15-a040-seven.md#setting-up-the-comparison). The middle budget is M=111−2m. The lower bounds A(6),…,A(9) on used positions are 56,57,56,54 and A(r)=62−r above nine.

**Intersection lemma.** At each i the intersection of all its incident values is {i}.

Replace just C({i}) by that intersection. It is proper, contains i and lies in every larger value on an input containing i. The old singleton has no other generator, so the count cannot increase. The new assignment must also fix singletons by minimality of m. Indeed the normalization in [C020 §3](../research/claims/C020.tex) first forces every coatom by restriction. Replacing each output B by the labels whose singleton outputs are contained in B again respects the budget. The coatom missing j in that new table forces the original singleton at every i≠j to omit j. This applies to the modified assignment too.

If r=r_i=e_i, choose a private y in each incident value B_y, put Y equal to these r labels and H=V∖Y. Then i∈H, C({i,y})=B_y and B_y meets Y just at y. Write b=m+1−r and δ_y=b−|B_y|=|H∖B_y|. By the lemma,

    Σ_{y∈Y} δ_y ≥ |H|−1 = b−2.                                      (1)

At equality each member of H other than i is absent from exactly one B_y. Thus any two different B_y together contain H. This argument works at any rank at least three whenever the singleton normalization holds for all assignments at the given budget and minimum m.

For r≥8, or r=7 with a sink-free projection, the price g(r) from the earlier proof counts r incident values at a(r) each, plus a separate nonincident contribution. Let Δ(r) be the minimum of a(t+1)−a(t) for r≤t≤m−2, or zero for an empty range. We may add to g(r) at least

    h(r) = min{a(r), (m−1−r)Δ(r)}.                                  (2)

For e_i>r there is at least one more incident value. Otherwise use (1) and telescope the prices up to the actual sizes, including the exclusive discount. The same addition applies to g₀(r) when the free five-set row is excluded. At r=7 take g₀(7)=g(7).

## Eliminating two small projections

Use w* for the minimum of all C028 local bounds. Outside 12≤m≤21 even mw* exceeds M, with minimum excess 3137/19380. Inside that range use these comparisons.

1. At r=6, or r=7 with a sink, the [six-label test](2026-12-15-a040-seven.md#two-tests-for-many-omissions) forces six labels each missing from 30 middle values. At each such label A(r_y)≤M−30, hence r_y≥8 unless m=12. Use the least eligible g(r_y)+h(r_y) for sizes at least eight. For m=12 also allow the C028 rows for six incident values and seven with a sink and no extra. Indeed M−30=57. A maximum uses at least 64 positions by [C021, Lemma 2.1](../research/claims/C021.tex), seven colours without a sink use at least 60, seven with any extra at least 58 and e≥8 with r≤7 at least 8+50. These are counts of distinct used middle values at the label. Charge w* at the other m−6 centres. The sum exceeds M whenever eligible labels exist.
2. All centres now have r≥7 and any r=7 has no sink. If a projection at r≥8 has a free five-set, at least one label misses 30 middle values by the same trace argument on the five-set. The peak R=max r_i must satisfy R≥8 and A(R)≤M−30, since A decreases weakly from seven on. Charge g(R)+h(R) at this centre and the least g(r)+h(r), 7≤r<m, elsewhere. Again the sum exceeds M whenever applicable.

No assertion about a free five-set in a seven-index projection is needed.

## When the intersection estimate is tight

Put E(r)=m(g₀(r)+h(r))−M, so Σ_i E(r_i)≤0. The only nonpositive cases have r=9 and m=16,17,18. The following bounds follow by charging every unspecified label the minimum E. For instance a possible peak R requires E(R)+(m−1)min E≤0, and t labels below nine require t min{E(7),E(8)}+(m−t)min E≤0.

| m | min E | R at most | Number below nine at most | Next excess |
|---|---:|---:|---:|---:|
|16|−289/5005|9|1|163/715|
|17|−883/4095|11|4|671/32760|
|18|−11/130|11|1|3/26|

Take i with w_i≤M/m, necessarily r=9. The last column replaces h(9) in E(9) by min{a(9),(b−1)Δ(9)}. Strict positivity forces e_i=9 and equality in (1). Use the private labels themselves as partners. This is a legitimate projection for the preceding comparisons. If it had a free five-set the second test would already give a contradiction. For clarity, at the start one may always choose the private labels as representatives when e_i=r_i.

Every D_J with 2≤|J|≤4 contains H, since any two retained B_y together do. Hence |D_J|≥b+1, and Q(J)=D_J∩Y after indexing by Y, since each part contains its own y and no other member of Y.

Count missing labels from Y among all middle values, with multiplicities across the nine labels. By (1) of the [previous comparison](2026-12-15-a040-seven.md#the-number-of-positions-needed-before-pricing) the total is at most 9(M−A(R)), at most **225, 234, 216** respectively. But the following disjoint collections require at least 236.

* The nine B_y omit 9·8=72 labels in total.
* The projection has at least 45 middle values by [C023, Lemma 3.1](../research/claims/C023.tex). They miss at least two labels each, with at least 23 missing at least three and nine missing at least four. Indeed each projected label has at least five incident values and at least 15 used values through triples by the rank-six selections of [C022 §4](../research/claims/C022.tex) and [C027 §4](../research/claims/C027.tex). By the rank-six cap a pair value uses at most five positions, and a value through triples at most six. The counts are therefore at least ⌈9·5/5⌉ and ⌈9·15/6⌉. Exact traces give at least 90+23+9 omissions on the lifts.
* Choose y∈Y with r_y≥9 and δ_y≤1. This is possible since the number below nine plus ⌊(b−2)/2⌋ is less than nine in each case. Take C({y,z}) for z∈Y∖{y}. Each has size at most b by the cover bound at y, so differs from every lift. It meets Y at least twice, so differs from each B. Completing a cover at y from B_y and this pair value bounds their union by m+2−r_y≤b+1. Hence the pair value meets Y at most three times. Together all these pair values and B_y cover Y and all but at most one member of H. Adding at most one further incident value covers V. As r_y≥9, there are at least seven distinct pair values besides B_y. These give at least 7·6=42 more omissions.

Thus 72+122+42=236 exceeds the available quantity in all cases. This proves the theorem.

## Checks and implication

Run `python3 -B results/a040_overnight_intersection.py` with assertions enabled. The [control](../results/a040_overnight_intersection.py) uses [the previous price functions](../results/a040_overnight_seven.py) with exact rational arithmetic. The [transcript](../results/a040_overnight_intersection.txt) gives all three comparisons at each m, with a dash for an empty test. There is no search over assignments or time cutoff. The finite inequalities concern the fixed published prices.

By [C018](../research/claims/C018.md) and the restriction argument of [C028 §1](../research/claims/C028.tex), under C017 and representation through two the least failure cannot be 111 or 112. This result leaves 113–126 open and does not establish the stronger fractional cover bound. The new argument concerns actual assignments and has no new Lean verification. To go further, count omissions outside Y when one or more labels of H are missed more than once in (1).
