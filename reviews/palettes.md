# A033 · Independent checks and limits

14 December 2026 · [Working record](../research/approaches/A033.md) · [Release and public readback](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/144)

## Research scope

The target of this attempt is a sufficient condition for [A019](../research/approaches/A019.md). The integral cover bound at a fixed rank is equivalent to a question about colours of all subsets. The global equivalence with the fractional cover bound in [C025](../research/claims/C025.pdf) uses powers, which change rank. Neither implies that a small cover itself is a small image. The separate [model criterion](../research/claims/C018.pdf#page=6) concerns actual minimum image sizes.

## Independent explorations

These are internal AI analyses and readings. No external review is claimed.

- [Issue 145](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/145). The first analysis independently recovered the exclusion of the empty colour's support and the restriction above a label. That restriction is an induction on smaller ranks. One cannot then count a second copy of the lower bound by using inputs avoiding the label. The two sets of colours can overlap. For instance, on three bits use the colours 0,1,2,1,3,3,2,4 in mask order. On inputs with bit 1 the colours are 1,3,4 and on those without it they are 0,2,3. The support of colour 3 contains bit 1. An early shorthand conflated the colour of the empty input with its support. The record uses the support in F(S).
- [Issue 146](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/146). The second analysis recovered the seven-position limit at four and the graph using one omitted label per triple. It independently tested the five-label tournament case. The lead verified the implication for any one-loss map by reading [C016](../research/claims/C016.pdf) and the [precise Lean hypotheses](../standalone/Tournament.lean#L11). No count of tournament isomorphism classes is needed. The proposed restriction to a fixed set of five labels could lose the omitted labels. A smaller ground set must preserve a witness for every short input.

## Colour review and response

[Reader 147](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/147) reconstructed the [fixed-rank argument](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/41fd537797389c9469ee090abe46807950837cea/research/approaches/A033.md) independently from the definitions in C025. The reader confirmed the antichain reduction, disjunction on pair colours and predecessor count. For the list proof the witness belongs to the smaller ground set because its row contains the palette of D. The reader also checked the reset at a full new part, the two missing colours, and the exact number of outputs in the product.

The reader objected that a colour would have to name the complement of a point instead of the point. This objection would matter if the support were identified with the name of its colour. It is a union of inputs. The lead retained the mathematical direction and [made the distinction explicit](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/75eb190d8444d2498e6bf7fcb2ad0a4f3e7fd993/research/approaches/A033.md#two-equivalent-tests-at-a-fixed-rank). Name a point Y by an integer a. Each input with that colour avoids Y, so E(a) ⊆ V ∖ Y. Renaming points by their complements leaves all equality classes unchanged. In the reverse construction, S is one of the sets in the union E(g(S)), independently of how colours are named. The reverse map constructs a fresh K. It need not recover H. The finite checks use the point masks as names and test both directions directly.

The reader rechecked the revised passage and accepted both inclusions and the rank equality. The reader also asked for the rank-zero boundary when all labels of the rank budget are already fixed and the explicit inequality q−4≤3 when restricting above a singleton. Both appear in the revision.

## The six-label case

The [initial proof](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/c9ed01fbb43ad37098c59b328999a27254998b45/research/approaches/A033.md#the-first-unresolved-integral-rank) relied on the branch check for assignments lacking a good triple. The [ordinary argument](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/af0ca528975906b802747622b1486b109300d03e/research/approaches/A033.md#why-two-directed-triangles-occur) replaces that dependence. A four-set with two losers forces three pairs with a cycle of beating relations. The first family of three maps numbers the pairs consistently. The second family constrains triples meeting all three pairs. Reversal of two indices would create a good triple. Counting the oriented triangles requires the converse and uniqueness of the split. A pair across groups has two winning extensions, distinguishing it from a pair inside a group.

The independent reader for [147](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/147) then read the hand proof. The reader verified the five-label orientation and common predecessors, both cyclic families of maps, the two-reversal contradiction, the count 10·4·9 and the nineteen product and exceptional intervals. The three extra intervals need both the empty input and the two pure groups.

The lead verified that the ten partitions, four orientations per partition and nine choices of the two pure winners describe exactly the single permutation orbit in the program with no repetitions. The lead also tested the opposite branching order in scratch. Start with all three winners allowed on every triple. For a triple A with no outside label yet excluded from winning in all three relevant triples, choose an outside x. Remove x from each winning list for x with two members of A. Discard any empty list. Choose A with fewest feasible choices of x, breaking ties by increasing binary mask. Enumerate the remaining choices once every A has a losing extension and discard duplicates. This gives the same 360 assignments. The direct program in the repository uses no witness choices of this kind. [Issue 149](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/149) tracks the separate independent computational check and its scope. Its packing check intersects actual intervals. It requires only a lower bound of sixteen and exhibits nineteen.

## Reproduction

In a clean source checkout with Python 3.11 or later, run the following with assertions enabled. The scripts use the standard library and write only to standard output.

```sh
out="$(mktemp -d /tmp/TLCA-22-palettes.XXXXXXXX)"
python3 -B results/palettes_control.py > "$out/colours"
cmp "$out/colours" results/palettes_control.txt
python3 -B results/palettes_six.py > "$out/six"
cmp "$out/six" results/palettes_six.txt
python3 scripts/reproduce.py --output "$out/checks"
```

[Colour tests](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/f1aab8dfb8be095be68bad39db977d6f4d9b9a04/results/palettes_control.py) and [their output](../results/palettes_control.txt) · [Six-label check](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/de1677e7bb4fd689db17766542788b85704eeac2/results/palettes_six.py) and [its output](../results/palettes_six.txt). The first script imports the [coordinate generator](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/af0ca528975906b802747622b1486b109300d03e/results/chain_control.py) from A030. Both scripts were run with Python 3.12.5. There is no solver, seed or timeout in the committed checks. The numerical controls do not exhaust all rank-four instances.

| File | SHA-256 |
| --- | --- |
| `palettes_control.py` | `f93afb396117dbb3f99d8992e2d530ecb4cb1bae4a966a619a0ab66394146917` |
| `palettes_control.txt` | `977d2a49f65436e65b28dfe0cb4f67f015dcf3a3d498983282282075119f1152` |
| `palettes_six.py` | `c981bd375c1463824acce695b7d0359209ee81122876c53240be4e1d98aa383d` |
| `palettes_six.txt` | `b7ab2ed1ae96479647d94c4d22ff9ee6289baebb04ea34ed84030dd847b2327d` |

The infrastructure check is separate from the two direct controls. The Lean tree, both proof replays and all twenty published papers are unchanged from [d862f90](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/141#issuecomment-7686583401). The additional arguments are ordinary mathematics. No new Lean or kernel result is claimed. See [issue 144](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/144) for the integrated revision and evidence.
