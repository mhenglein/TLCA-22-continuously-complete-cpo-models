# Representation through 53 in Lean and 56 on paper

This receipt describes [the earlier edition at 9db9c37](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/9db9c37a9c06041abf2b911240d86a77b5d52af3). [GitHub readback](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/76#issuecomment-7679105822) confirmed the public release. The [next check](endpoints.md) covers the proof through 56 and its revised paper.

13 December 2026 · [Claim](../research/claims/C017.md) · [Proof](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/eb043d9b0ec18b60e46e90c9df704720463ff8ea/standalone) · [Readings](../reviews/layers.md) · [Integration record](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/76)

## Formal verification

A fresh single-branch clone at `eb043d9b0ec18b60e46e90c9df704720463ff8ea` had standalone tree `12831a4c78fbca6b5f5124838986198f1db30086`. It was clean before and after the check. The local run used Python 3.12.5 and the arm64 macOS release of Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. With Python 3.11 or later and the pinned Lean release on PATH, run

```sh
unset LEAN_PATH
LEAN_NUM_THREADS=2 python3 standalone/check.py
```

- PASS. The [checker](../standalone/check.py) built 106 modules and the audit from source in a fresh directory. All 600 exact axiom sets passed. Lean accepted the export and Nanoda checked 4,991 declarations without errors.
- The [15 added checks](layers.txt#L587-L601) include one declaration with no axioms, three using exactly `propext` and `Quot.sound`, and eleven using those two and `Classical.choice`. The proof does not use bounded searches. See [the preceding replay](tournament.md).
- The export had SHA-256 `f32ff1754667885a3a719390028cc3787d8aa7d034b96a6c1fb5b403c7f1960b`. The [transcript](layers.txt) has SHA-256 `6d2c8ce9bb66f6292aa10ab25834692357e9df50c905fbf9e18168052c25e959`. These identify the local run.

## Controls

```sh
python3 results/layer_control.py | cmp - results/layer_control.txt
```

The [direct checker](layer_control.py) verifies all inclusions for two finite reduced tables. The proper-subset table on six labels has 63 entries. The eight-label example in the paper has 74 entries, including witnesses outside the image. Its sets of values on pairs, pairs or triples, and pairs through quadruples have sizes 22, 42 and 57. One entry is attained at all three arities.

The separate arithmetic check minimizes the inequalities for the two local counts, then enumerates nested count tuples below 63. The outer $2m+1$ entries imply $m\le30$ there. The [output](layer_control.txt) agrees with the formal lower bound and the 8–16 label interval. Feasible numerical tuples give no existence proof. The [extra restrictions on maximal supports](../research/approaches/A022.md) are ordinary arguments outside the Lean claims.

Script SHA-256 `c3f09f2940774d15cc2e487f4ff901700f26a77a512b9ebccac04a4a077dbb5e`. Output SHA-256 `7be75643ed16d68ff0e4d51e234001b23e8434b68f9dce44273b2955572b9f91`.

## Further argument on paper

[Section 5](../research/claims/C017.pdf) excludes 54–56 and restricts the number of labels to 8–15. The extra argument is outside the replay. Run the separate tests with

```sh
python3 results/endpoint_control.py | cmp - results/endpoint_control.txt
```

The [script](endpoint_control.py) checks the rounded weights in the two tables. On six explicit finite examples at ranks five and six, it verifies every inclusion, identifies actual pair endpoints and tests both alternatives of the proof. A four-label support is triggered by any pair of designated endpoints. We vary the number of omitted endpoints from zero to two. The five-label cube tests the lower count of 15 nonempty values through size two. The script also checks the exact local supports in the rank-six examples and minimizes the final inequalities over the number of endpoints in maximal pairs. See [the output](endpoint_control.txt). These tests cannot determine which size first fails in a model.

Script SHA-256 `7b5fd1c3569d86ac6c3fc2c1d995d3d80b0398decb0df3825b50c86c6ab79407`. Output SHA-256 `61a45af2d2a665975382bf71a991079849975616269894fa17c56a42eab5933c`.

## Clean article build and inspection

At [ec3aa6a](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/ec3aa6ab01172f91fde90005885a0510c7706ba7), the [source archive](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/blob/ec3aa6ab01172f91fde90005885a0510c7706ba7/research/claims/TLCA22-sources.zip) and a separate clean clone reproduced every PDF and the archive byte for byte. The previous eleven TeX and PDF pairs are identical to [the preceding edition](tournament.md). After the projection argument was added at [d2cd26d](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/d2cd26d7a64ba65d341b24eadf7652662f24fc64), we checked all other paper files and build inputs against the first run. We rebuilt the revised article from a new clean clone and the full collection from its extracted ZIP. The final article has seven pages. After the final changes we rendered them with Poppler and checked the order of proofs, both tables, references and page transitions. No missing glyphs, overflows, unresolved references, undefined citations or significant warnings appeared.

Reproduce with Python 3.11 or later, Tectonic 0.17.0 and Poppler in a full Git clone. The article builder runs one engine at a time with a 120-second limit. It can use `--cached` when its resources are already installed. The [instructions](../research/claims/BUILD.md) also cover a standalone build.

```sh
python3 research/render_paper.py
python3 results/publication_check.py
```

The [article audit](publication_check.py) with the release README covered all 12 articles, 68 pages, 369 PDF destinations counted per article, 217 retained links, 264 pinned Lean links and all 15 source files in the archive. The command checks the published PDFs, the embedded fonts, the page and text bounds, the Git targets, and the README article links. For the earlier comparisons see the [academic edition](journal.md). The paper trail preserves the bounds at the time each paper was written.

| File | SHA-256 |
| --- | --- |
| C017.tex | `21d1bac9af9c7ce292ee638bc7e93d6fc4064d54fbe37241fab35347b1b95265` |
| C017.pdf | `3fd90238fbea31c6da57a5a607ed25cadef83ac44a9963fd3e4d11bdf25e1464` |
| TLCA22-sources.zip | `3f8fcd92acc293b5fc66c6293c40fa42551e8073a327ff337d01edeaf148c7e1` |

The [release record](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/76) tracks the integrated SHA, CI, public readback and file release. The repository template's clean `scripts/reproduce.py` command checks infrastructure. Its formal and experiment fields do not run either the proof replay or the numerical controls above.
