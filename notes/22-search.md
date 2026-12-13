# A rank-six table needs at least 58 values

13 December 2026 · [#91](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/91) under #58 and #57 · base 520a01f75f56f73fab1ef1416e8e81615e386f29

Paper argument with two finite arithmetic checks. No Lean claim. For a finite set V of m ≥ 6 labels, let C be inclusion monotone on every subset S of size below six, with S ⊆ C(S) ⊊ V. Then the image has at least **58** members. For this assertion, first minimize the number of labels at a fixed failing budget. The following bounds apply to a smallest ground set giving fewer than 63 values, with a fixed upper budget at most 62. They also apply directly to tables fixing singletons and containing all coatoms (sets missing one label), within the indicated window.

|m|8|9|10|11|12|13|14|15|
|---|---|---|---|---|---|---|---|---|
|lower bound|60|58|58|58|59|60|61|63|

Thus no budget of 57 works. The label-specific bounds do not apply automatically after adding redundant labels.

## Reductions and route

Use the [lead's minimality argument](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/58#issuecomment-7679810967). At m=6 the cap |C(S)| ≤ m−6+|S| forces identity. The cap always holds since adjoining all missing elements otherwise gives a forbidden input with full output. At seven labels use [C016](../research/claims/C016.md). A least failure at a fixed budget contains all coatoms, or deleting the omitted coatom's missing label and intersecting outputs with the rest gives a smaller failure. Apply this again to D(S)={j : C({j}) ⊆ C(S)}, extensive by monotonicity, proper since D(S) ⊆ C(S), with no larger image. Each coatom in D forces the identical value in C and shows all other singleton inputs omit the missing label. Hence C fixes singletons and the empty set.

We can now use the image ordered by inclusion as a reduced table in [C017](../research/claims/C017.tex), evaluating lists on their underlying sets. Conversely for a reduced rank-six table in C017 take the set of singleton atoms below each value on a subset of labels. This is monotone, extensive and proper, with no more outputs than cover entries. One can minimize the ground set again. All coatom and containment arguments below concern these sets of labels. They do not identify underlying domain elements with equal supports. [C017 rank-six extraction](../standalone/EndpointBound.lean#L59) proves R(31) ⇒ R(56) in Lean. Combining it with the count below gives R(31) ⇒ R(57) on paper. Here the carrier is a pointed bounded-complete algebraic dcpo with separately Scott-continuous application, Kxy=x, Sxyz=xz(yz), Lxy=y and order reflection from pointwise comparison of application rows. R(j) means that every continuous self-map with at most j values is a row. Under R(2), a first failure at 57 would in particular satisfy R(31). No converse realization, shattering, or identification of one table's size with a minimum is used.

C017 gives 8 ≤ m ≤ 15. We refine its counts by selecting a minimum cover separately at each label, then checking which pair outputs can also occur as local triples. The exact SAT experiment below is independent of this proof.

## Counts

Write Q, P, N for the nested families of values attained on inputs of sizes 2 through 2, 3, 4 respectively, also using their names for cardinalities. At least 2m+1 further values occur (empty, singletons and coatoms). Put b=m−4. Call a pair value maximal when its size is b. Write d(B)=b+1−|B| for each pair value and Z for their sum. The endpoints of B are the labels in pairs producing B. By the grouping lemma in C017 §5, a maximal value has at most m−6 endpoints or we already have 63. Other values have at most their size.

At each label i select a minimum number r of distinct incident values C({i,j}) whose union is V. Keep one partner j for each. All partners together cover V, and r ≥ 5 by monotonicity and properness on inputs of size at most five. The local table on the retained partners evaluates U at C(U ∪ {i}) for |U|<5. Its atoms are the selected pair values. Each has a private element outside all other selected values by minimality. The global coatom missing that element dominates the others and misses this atom. This proves local reduction with the global image as cover. Also every incident pair value B satisfies r ≤ 1+m−|B| by adding one partner per outside label.

Count distinct local values on nonempty inputs through size two and through size three. By C017 §5 these counts are at least 15 and 24. For r=5 the local supports are exact by the local cap, giving 15 and 25. For r=6 the second count is at least 26. Indeed the grouping case gives 3+23 and the other case gives 6+21 in C017. Count incidences once per label and value. The short count gives (m−3)P ≥ 15m+Z. The long count gives

    (m−2)N ≥ sum of local long counts + Z + P + loss.

Here loss can count any unused incidences of maximal pair values at labels they contain. This follows by bounding each member of N outside P by m−2, each in P outside Q by m−3, and each in Q by m−3−d. A repeated value pays only once, even across input sizes.

## Four outside partners

If i has a maximal incident B, select B and the four pairs with partners x outside B. These five values are distinct because C({i,x}) lies in B ∪ {x} by the cap on the triple with the original pair. They cover V. Suppose all four are maximal. Then C({i,x})=(B ∖ {h_x}) ∪ {x}. For two outside partners x,y the triple {i,x,y} cannot contain B ∪ {x,y} in its output. Thus all h_x equal one h, different from i.

Put H=B ∖ {h} and W=V ∖ H. For every proper T ⊂ W meeting an outside partner, C(T ∪ {i})=H ∪ T by monotonicity and the cap. C(T) is strictly smaller by the cap. Both intersect W in T. For T empty or {h}, C(T)=T and C(T ∪ {i}) intersects W in T by intersecting the two upper bounds obtained by adding different outside partners. It differs from T by i. These give two values per proper T and C(W) gives one more, reaching 63. Hence we can select at most four maximal values among the five. For r>5 none are maximal.

## Weighted bound and the two remaining cases

Distribute each d equally over actual endpoints. Each selected maximal incidence receives at least 1/(m−6), each other one at least 2/(m−5). When r≥7 all incident values have size at most m−6, so the share is at least 3/(m−6). Write z=4/(m−6)+2/(m−5). Each label receives at least z, and its long count plus charge is at least 25+z, since 24+21/(m−6)>25+z throughout the window. Round up first mz, then P, then N. The [second check](../results/22-search/check.txt) lists m, lower Z, lower P, lower N and total before the following refinements.

* At m=10 a total ≤57 gives N≤36, P≥24, and 288=250+14+24. All labels must have r=5 and equality in the charges, so each selects four maximal values and one other. Z=14. There are ten maximal values with four endpoints each and two size-five values with five endpoints each. Indeed at least ten maximal values are needed for 40 selected incidences and two others for ten. No loss is allowed. Yet a maximal B has two labels in it that are not endpoints. At either, B cannot be a selected local singleton. Any larger local input contains two selected atoms, one maximal, which would have to equal B by inclusion and equal size. The other selected atom has a private label outside B, a contradiction.
* At m=8 a total ≤59 gives N≤42, P≥29. Above 8(25+z)+29 there are only 5/3 units left in 252. Even one r=6 costs at least 26+4−(25+z)>5/3 extra, and r≥7 costs more. All r=5 and Z+loss≤23. Let M count maximal pair values and L count all other pair values. Write u_i for the number of nonmaximal selections at i. Then 1≤u_i≤5, 40−Σu_i≤2M, Σu_i≤3L, M+2L≤23. If 2M+3L=40 every endpoint incidence is selected. In that case u_i≥2 since a maximal selection covers only one actual partner at i and a nonmaximal one at most two, and all seven partners must occur. The number of maximal values counted locally at i is at most

      min(M, 5−u_i + binom(u_i,2) + binom(u_i,3)).

  Indeed an input of size two or three involving a selected maximal value cannot give a maximal pair value, since the other selected atom has a private element. Subtract the sum of these capacities from 4M to bound loss below. The 36 surviving sorted profiles (including M,L) all violate loss≤23−M−2L in [check.py](../experiments/22-search/check.py). Sorting is valid because these inequalities are invariant under relabeling.

## Independent integer search

[bounds.py](../experiments/22-search/bounds.py) instead scans budgets 57–62 (63 is a stopping sentinel), numbers of labels with r=5, 6, ≥7, total maximal selections a and actual maximal value count M. For each high label use seven selections. Values of weight ≥3 have at most m−6 endpoints. To cover high labels we need at least ceil(7 high/(m−6)) such values. For a lower estimate replace any beyond that minimum by weight-two values with capacity m−5, which only helps. Fill residual demand by rounding up. This lower bounds both Z and the number of pair values. M cannot exceed (m−2)N−24m, and increasing M with fixed selection counts only worsens the preliminary cost.

For each five-selection label with j maximal selections, at most min(M−j, binom(5−j,2)+binom(5−j,3)) more maximal values can be counted locally, by the private-element argument above. The recurrence maximizes their sum over all possible j with fixed total a. Other labels get the full allowance M. At m=8 with only five-selection labels, zero slack and capacity exactly 40, the estimated Z must be exact. No extra value or heavier replacement fits. Hence all endpoint incidences are selected and j≤3. [Output](../results/22-search/bounds.txt) gives m, first surviving budget, then the three label counts, a, M, estimated counts at weights two and ≥3, Z, P and loss. A surviving tuple is only a relaxation.

## Exact search and replay

From the repository root with Python 3.12.5, use an isolated environment with python-sat==1.9.dev27 for the first two commands. The other two need only Python. Run one process at a time.

```
python experiments/22-search/test_coatoms.py
python experiments/22-search/search.py > /tmp/22-search-replay.jsonl
python experiments/22-search/check.py
python experiments/22-search/bounds.py
```

[search.py](../experiments/22-search/search.py) enumerates every input as a bit mask. Each row must choose a permitted output, with extra bits fixed both positively and negatively by that choice. Distinct choices disagree on a bit, so exactly one holds. Each chosen mask activates its shared output flag. A cardinality network bounds the flags. Unused flags can be false. Reduced mode also requires a disjunction of actual row choices for each coatom. The [initial encoding](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/54b95c3a7aa0885797205300472f3adf0bdb8a12/experiments/22-search/search.py#L46) only reserved its flag. The [regression test](../experiments/22-search/test_coatoms.py) fixes the rank-three identity on four labels, rejected because no triple occurs, and verifies a table with all four triples. The corrected encoding reproduces the saved runs exactly. Implications along one-element extensions preserve every bit still free, and all other bits of the smaller output are mandatory in the larger. This enforces all inclusions by transitivity, including every simultaneous pair and triple constraint. Conversely a table supplies all choices, bits and its used flags. The only ordinary pruning is the size cap proved above.

At eight labels require the reduced conditions justified at budget 62 by the smaller cases. Split by the largest size p of any pair output. A permutation sends a witnessing pair to bits 0,1 and its remaining output labels to bits 2 through p−1. This preserves everything else. No further simultaneous canonical choices are imposed. The p=2 branch is independently impossible since all 28 pairs are fixed, Z=84 and (m−3)P≥120+84, forcing (m−2)N≥192+84+41. The p=3,4 branches remain open at 62.

[Saved runs](../results/22-search/run.jsonl) use Glucose4 with 10,000 conflicts per instance. All three eight-label SAT calls returned UNKNOWN. Larger direct SAT instances were not run. The integer relaxation covers all eight ground sizes. Six sharp controls returned SAT. Five below-threshold controls returned UNSAT and the six-label rank-five control returned UNKNOWN despite C016. These are solver statuses without proof logs. [check.py](../experiments/22-search/check.py) reads the saved runs, checks every witness against the full domain and every comparable pair, and independently verifies the small exclusions by identity or enumerating all tournaments and counting C016 good sets. A slower descending direct enumeration was interrupted and replaced by the tournament check. The rank-six proof uses no solver status.

The [joint count](../results/22-search/joint/proof.md) continues this work. The initial proposal was to test the budget 58 profiles on 9, 10 and 11 labels. In particular the ten-label relaxation allows ten size-five pair values with five endpoints each. Test joint realizability of these selections and the mandatory local triples. This does not address the general all-rank conjecture.
