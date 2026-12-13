# Verification of rigid extensional separation

13 December 2026 · [C009](../research/claims/C009.md) · [Proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/d978561004ad5c0cc7d5b5e02d28211c6f0c62a4/standalone) · [Transcript](rigid.txt) · [Review](../reviews/rigid.md)

## Reproduce

Use Python 3.11 or later with the Lean 4.36.0 release on PATH. From the repository root run

```sh
python3 standalone/check.py
```

This command copies just the standalone sources and pins to a fresh directory, checks module and import lists, compiles with warnings as errors, audits the declared roots and replays the same export twice. It requires no downloaded Lean packages. The syntax and C006 lemmas precede the full representation proof in build order. The restricted example does not import that proof.

## Read the declarations

- The shared [label relations](../standalone/EtaWeb.lean#L24) specialize to `.fork` for C008 and `.chain` for C009. [The representation criterion](../standalone/EtaGraph.lean#L162) holds for both, as do the [joint continuity](../standalone/EtaGraph.lean#L58), [bounded range](../standalone/EtaModel.lean#L83), [strictness](../standalone/EtaModel.lean#L169) and [minimum](../standalone/EtaExample.lean#L137) results. [Values](../standalone/EtaExample.lean#L99) supplies the three actual outputs. The old involution still checks on the fork. C009 has no import of EtaSwap.
- [Rigidity](../standalone/Rigid.lean#L86) quantifies over every self-map preserving application that is injective and surjective. Nothing requires it to preserve the order, the two relations, tokens, bottom or closed terms. [Pairs](../standalone/RigidPairs.lean#L85) is an equivalence with an explicit realizing point. Only the permutation of three labels is a finite case split. [Token induction](../standalone/Rigid.lean#L63) handles all finite demands and arbitrary points.
- The [comparison](../standalone/RigidClosed.lean#L143) and [separation](../standalone/RigidClosed.lean#L162) use that same carrier and interpretation. [No label](../standalone/RigidClosed.lean#L109) quantifies over every closed term and assignment. [Argument exchange](../standalone/RigidOrder.lean#L8) makes the difference from rigidity of a bare partial order explicit. The theorem assumes application with continuous rows and columns, an interpretation with β and ξ, reflection of pointwise order and two distinct points.

For the C006 hypotheses this pointwise order follows from extensionality and [ordered normalization](../standalone/Core.lean#L56). The [normalization law](../standalone/Core.lean#L54) says N(x) and x have the same row. Extensionality gives N(x) = x, so pointwise comparison implies comparison of the original points. Column monotonicity gives the converse. Thus one cannot require that the bare order have trivial automorphism group under these assumptions.

## Clean proof receipt

PASS. A fresh `git clone --no-local` was clean before and after running `python3.12 standalone/check.py` on `d978561004ad5c0cc7d5b5e02d28211c6f0c62a4`. The standalone Git tree is `524a86dcef0d69b49c034398cf51f377bd9db5b7`. Python 3.12.5, two Lean threads, Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` on macOS arm64.

- The 128 exact checks include 23 new roots. Eleven new roots use propext, Quot.sound and Classical.choice, including rigid, comparison and separation. Eleven use only propext and Quot.sound. The general orderSymmetry theorem uses only propext. See [the exact groups](../standalone/check.py) and [all reports](rigid.txt).
- Both the default Lean kernel and Nanoda accepted the export. Nanoda checked 2,951 declarations. This export had SHA-256 `fb3fc18f59c4ab53befcc95f68755351b495140f41a19a47bf782cb823de6dda`. The ordering of exported declarations may vary.
- Negative controls used separate in-memory copies of the transcript. Calling `audit` after deleting the rigid report, inserting Classical.choice into pairs or removing it from comparison raised the expected named error in all three cases. The old fork and the nonidentity order involution are mathematical controls.

## Independent finite check

The following Python 3 control enumerates partial maps on the three labels, using 0 for an absent output. It records which ordered pairs can go to distinct nonzero outputs. It then tests permutations of the labels against this table. It only checks the finite design. The equivalence with actual rows on pairs and the passage to arbitrary points require the Lean proofs.

```python
from itertools import permutations, product
labels = "abc"
pairs = list(permutations(labels, 2))
def allowed(sets, g):
    return all("0" in (g[x], g[y]) or g[x] == g[y] or
               "".join(sorted((g[x], g[y]))) in edges
               for edges in sets for x, y in edges)

for second in ({"ac"}, {"ab", "bc"}):
    sets = ({"ab"}, second)
    maps = [dict(zip(labels, row)) for row in product("0abc", repeat=3)]
    maps = [g for g in maps if allowed(sets, g)]
    edges = {(x, y, g[x], g[y]) for x, y in pairs for g in maps
             if (g[x], g[y]) in pairs}
    def respects(s):
        d = dict(zip(labels, s))
        return all(tuple(d[i] for i in e) in edges for e in edges)
    print(len(maps), ["".join(s) for s in permutations(labels) if respects(s)])
    assert not allowed(sets, dict(zip(labels, "ac0")))
    assert allowed(sets, dict(zip(labels, "a0c")))
```

The fork gives 37 maps and the permutations abc, acb. The chain gives 43 maps and only abc. For each, ac0 fails and a0c passes. The letters in a string give the images of a, b, c in that order.

## Paper and integration

Run `python3 research/render_paper.py /path/to/dejavu C009` with ReportLab 4.4.9 and DejaVu Sans and Serif regular and bold plus Sans Mono. All four pages were read after rendering with pdftoppm. All 24 distinct embedded targets matched the source. The 21 Lean targets point to declaration lines at the proof commit. The C008, C007 and TLCA22 PDFs reproduced byte for byte. PDF SHA-256 is `ab0b7795bbbedfd7c40909ce8127560348aec35cc3daa62aaa6b5926e24ef3a9`.

[Issue 26](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/26) records the final revision, proof tree comparison, repository checks and remote status. The repository infrastructure check has an empty experiment manifest and an optional separate formal target. Its status is distinct from this standalone proof replay.
