# Can one keep a layer unchanged while dropping labels?

14 December 2026 · [A040](../research/approaches/A040.md) · [Issue 174](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · Ordinary proofs and finite controls

Let h be antitone with ∅≠h(S)⊆V∖S whenever |S|<k. Its distinct answers are the omitted sets of the proper values in the extensive formulation. We project to W⊆V with p=|W|=k+s. Use only inputs S⊆W. A layer is specified by |S|.

**One layer suffices when s≤2.** At any layer a between 1 and k−1 keep exactly the traces h(S)∩W. On smaller inputs do the same. On layers above a allow adding labels of W to the traces, using one function of the old answer throughout layers a and above, including the prescribed layer a. If the resulting answers can be made nonempty, antitone and disjoint from the input, then the original h has at least 2^k−1 distinct answers. There is an exact test and a bound on the number of actual labels reaching 2^(k−1) occurrences.

More generally, for any s preserve the traces throughout a band of at least max(1,s−1) consecutive layers starting at a. The resulting rank-k problem on p labels costs at most the original number of answers. This formulation gives necessary conditions on first failures and requires no smaller-rank premise. For larger s, one cut still costs at most a factor two even when the band is too short.

## The test

Take 1≤a≤b≤k−1, preserving traces through layer b. Call inputs from a onward late. Use the old answers there as vertices. For T late and i∈T with |T|>a, draw an arrow from h(T) to h(T−i). Paths may switch between different occurrences of the same answer. Reachability gives an order by inclusion as in the [transition argument](2026-12-14-omission-quotient.md). For a late answer Y put

    G(Y) = W ∩ ⋂ { Z : Z reachable from Y and occurs at a layer from a to b }.

Include paths of length zero. The intersection always has at least one indexing row by going down to layer a. On any band answer Y this is Y∩W. At any occurrence h(S)=Y on a late input, G(Y) avoids S. In fact for each x∈S some a-subset of S contains x, and the answer on this subset is among the rows in the intersection. The values G increase along arrows. They contain Y∩W, and every late assignment of values to these vertices that respects the arrows and agrees on the band is contained in G.

Thus **the test is that G be nonempty at every minimal vertex**. It is necessary and sufficient. This equivalence concerns assignments using one function of the old row throughout the late layers. Allowing separate choices at different occurrences could be more permissive.

A minimal vertex occurs at layer k−1 by extending any witnessing input. Call one with empty W trace a source. Only the sources need testing. Choose one name z_Y in G(Y) for each source Y. Use for a late row Z the union of Z∩W and the chosen names of all sources reaching Z. These answers lie inside G and are nonempty. On earlier inputs take the unchanged traces, nonempty by extension to layer a. This gives the required rule g. In particular no extra names are needed outside the set J of chosen names.

## Counting and actual omissions

The same old row can give two different new rows only by occurring both below a and above b. In that case its early trace is strictly contained in its late value. For a rank-k assignment on W one always has

    k−|S| ≤ |g(S)| ≤ k+s−|S|.

The lower bound holds because S∪g(S) cannot have size below k. Hence the early trace has size at least k−a+1 and the late value at most k+s−b−1. A split requires b−a+1≤s−2. This proves the no-split assertion. Even without it each old answer produces at most two values.

For s≤2 the [loss-two theorem](2026-12-14-omission-tree.md) applies on W. For s<2 use also the corresponding loss-one or identity case. Thus g takes at least 2^k−1 values and at least k names in W occur in at least 2^(k−1) values each. All but at most |J| of these names occur in that many **original answers**, since outside J an occurrence always comes from the old row and no old row splits. This gives the one-label conclusion whenever the sources can all be met by fewer than k names through their allowed sets G. In particular there are at most 2^|V∖W|−1 sources. With singleton answers at layer k−1 there are at most |V∖W|.

For arbitrary s a first failure with the fewest labels at that rank cannot pass the test on any proper W for b−a+1≥s−1. Otherwise the problem on W meets the full count by minimality. This also gives a restriction with no search over W. Write d=|V|−k and suppose d≥3. Fix any x and take W=V−x. In **every band of d−2 consecutive layers** among 1 through k−1, the singleton {x} must reach, for each y≠x, some band answer containing x and missing y. The paths use only inputs avoiding x and only layers starting at the first of the band. Indeed the only possible source is {x}, and the test can fail only if its G is empty. This is stronger in its layer and path requirements than separation just by coatoms. There is no such band if d−2>k−1.

### An asymptotic use

The factor two without a width condition gives a distinct reduction. For the small-excess regime of [C030](../research/claims/C030.md), if one can obtain such a projection even for a single layer with s=o(d), then the old count is at least 2^(k−o(d)). Indeed the projected map has at least 2^(k−1.499s)−1 proper answers by [C031](../research/claims/C031.md), and the factor two costs one bit. If this works uniformly on the restricted assignments along an unbounded sequence it suffices for the entire spectrum question by the linear deficit under failure in C030. Equally, in those putative examples with fewer than 2^(k−cd) answers every such projection at every layer must have 1.499s≥cd−O(1).

## Examples and limitations

**A joint choice works when separate substitutions do not.** Use V consisting of W={1,2,4,8} and the additional bits 16 and 32. Take k=4 and a=b=2. Start with W∖S. If S⊆W add both extra bits through size one. On pairs avoiding 1 add both extra bits. On the pair of mask 3 add only 16, and on the remaining pairs through 1 add only 32. On the triple of mask 14 replace the entire answer by {16,32}. All other inputs keep their initial answer. Here the pair rules are only for S⊆W. The answers are antitone and avoid S. Neither extra bit has a fixed replacement in W present on every pair where that bit occurs. The joint bottom row has G={1} and the projected assignment is exactly W∖S.

**A split at s=3 is possible.** Let W consist of eight labels a,b,c,d,e,f,g,h and put V=W+u for one outside label u. Write T={b,c,d} and D={e,f,g,h}. Take k=5 and use layer two. Start with W∖S.

* If a∈S drop T. Add u when S={a}, or when S avoids a,u and meets D at most once.
* If T⊆S drop a. On T+x with x∈D keep only u.

All changes are antitone, with the addition of u prescribed on a downset. The answers are nonempty and avoid S. At both {a} and T the answer is D+u. On T+x the answer {u} must be assigned the name a, since all x∈D occur and that is the only label left outside their combined inputs in W. It is allowed since the pairs beneath these triples and four-sets contain a in their answers whenever u is required. Thus the late trace D at T must gain a while the early one remains D. The test succeeds, but one old row genuinely splits. This does not disprove the count.

**Every proper W can fail at every layer.** Take t disjoint directed triangles, k=2t. Return in h(S) precisely the vertices for which both the vertex and its victim lie outside S. There is at least one such vertex at every |S|<k. For any proper W of size at least k write R=V∖W. There is a (t+1)-set X containing R with no winner in W. In each triangle meeting R take a pair whose winner is in R and which contains the local part of R, or take the whole triangle if all three lie in R. In every untouched triangle take a singleton. This gives at least t+1 vertices, so shrink to the desired size retaining R. No new winner arises. Put T=V∖X, a (k−1)-subset of W. Every vertex of W is absent from h(T), hence that vertex or its victim belongs to T. For each vertex and each a from 1 through k−1 some a-subset of T still witnesses that absence. The intersection of the W traces over these a-subsets is empty. Even without consistency on repeated answers, no projected rule preserving these traces can work at T.

The full product has 5^t possible rows before the reset and contains 2·5^(t−1) occurrences per label. For the reset at inputs of size at most t, use a singleton in each empty triangle and a pair or full selection in each nonempty one. Every nonempty product row still occurs. This gives the absolute omission target. The example excludes a universal projection argument only.

## Checks

Run `python3 -B results/omission_rank_slice.py` with assertions on under Python 3.11 or later. [Transcript](../results/omission_rank_slice.txt). It tests all 64 four-label tournaments and every 317th five-label triple table in product order starting at index zero, using unions of winners. It considers every proper W of size at least three and all bands for rank three. On four labels it also compares the test with direct enumeration of consistent assignments to late answers, and checks the same comparison for the joint-choice example. The forced split at rank five and the failed sections of one to three cyclic triangles are calculated directly. The general rank and model problems remain open.
