# Reproducing the finite counts and tree proofs

13 December 2026 · [Article](../research/claims/C019.pdf) · [Scope](../research/claims/C019.md) · [Readings](../reviews/tables.md) · [Handoffs and integration](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/96)

## Formal checks

Clean source at [bf8077863afbd99827973de6e4f56ec46dfa5be5](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/bf8077863afbd99827973de6e4f56ec46dfa5be5), standalone tree `6695ce5969bc9fb73cb916a8ef88adea8851cacf`. Python 3.12.5, Lean 4.36.0 on arm64 macOS, release revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. With that release on PATH run

```sh
unset LEAN_PATH
LEAN_NUM_THREADS=2 python3 standalone/check.py
```

PASS. The [transcript](tables.txt) covers 132 proof modules and the audit. All **797** exact axiom checks passed. The Lean default kernel accepted the export. Nanoda checked 5,572 declarations without errors. Export SHA-256 `9904f5099b873b95bd1e12938a9b49121ccbe1043f68b08ce51cfe89ecfe13d0`. Transcript SHA-256 `cefd9b576ce15486913671b8d46dc1e38bc609cd6ee720c14ad7dda8ade334ee`. The source checkout stayed clean. The first combined run at [805c1b1](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/805c1b1f8c7943a4b8f8d53e6008b7b2a6bff310) had 795 checks and 5,569 declarations, before the reader requested a link between the two tree definitions.

The [eight new axiom sets](tables.txt#L799-L806) are exact. The three bit-mask checks and the cover transfer use propositional extensionality. The list-length tree count adds quotient soundness. The distinct witness count, one-erasure theorem and the resulting list bound also use classical choice. The modules print some reports on their own, before the shared audit. The count of 797 is the number of distinct audited roots. An isolated export of the eight roots also passed both kernels, with 1,894 declarations and SHA-256 `e463035ea03139589692b4c7e1d41d28d965deb3388aedab640d4bf49948a722`.

The [cover controls](../standalone/TraceBoundCover.lean#L36) include a duplicate and an unused entry, and exclude a list missing a required answer. The proof gives the lower bound for any list of representatives covering the answer patterns. Choosing one output per distinct pattern and translating by complements are ordinary arguments in the article. The rank-six Lean implication stops at [56](../standalone/EndpointBound.lean#L68).

## Arithmetic and controls

With Python 3.12.5, assertions enabled, from the repository root run

```sh
python3 experiments/22-search/joint/count.py | cmp - results/22-search/joint/count.txt
python3 experiments/22-search/joint/check.py | cmp - results/22-search/joint/check.txt
python3 experiments/22-search/check.py | cmp - results/22-search/check.txt
python3 experiments/22-search/bounds.py | cmp - results/22-search/bounds.txt
python3 experiments/22-vc/check.py
python3 experiments/22-vc/adaptive.py
```

All six passed. Only the standard library is needed. The [joint proof](22-search/joint/proof.md) uses the first count and a separate relaxation. Both leave the two ten-label contradictions. The [earlier estimate](../notes/22-search.md) includes the check of all 36 eight-label profiles that survived its preliminary cuts. A survivor of a numerical relaxation need not be a table.

The [trace control](22-vc/checks.md) implements the pentagon from its cycle. Independently the lead decoded the 32 literal masks as finite sets. All inclusions hold, 26 inputs are short, 21 values are proper, every three-label trace has at least two witnesses and each four-label set lacks exactly one trace. The [adaptive tests](22-vc/adaptive.md) reproduce depths 4, 5, 6, 7 and 42,550 admissible pair choices at five labels with the boundary layers supplied. The [one-erasure proof](../standalone/TraceBoundAdaptive.lean#L176) does not assume those layers.

## Optional SAT replay

Use an isolated environment with Python 3.12.5 and `python-sat==1.9.dev27` for these two commands.

```sh
python experiments/22-search/test_coatoms.py
python experiments/22-search/search.py | cmp - results/22-search/run.jsonl
```

PASS. Reproduced all 15 lines at the original [handoff](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/54b95c3a7aa0885797205300472f3adf0bdb8a12) and after the [coatom correction](../experiments/22-search/search.py#L45). The old version accepted the forced rank-three identity on four labels in reduced mode. The new version rejects it and accepts the positive control. The [runs](22-search/run.jsonl) used Glucose4 with a 10,000-conflict budget per instance. Six sharp controls returned SAT, five lower controls UNSAT and one lower control UNKNOWN. At rank six with eight labels and 62 outputs all three pair-size cases returned **UNKNOWN**. Larger SAT instances were not run. The [witness checker](../experiments/22-search/check.py) verifies the saved tables directly. No solver conclusion or lack of a witness is used to prove a lower bound.

## Paper and package

With Tectonic 0.17.0 and Poppler run

```sh
python3 research/render_paper.py
python3 results/publication_check.py
```

The [first full build](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/6f5a652bb5132fd9cd33b6bf9b6f54794759643f) reproduced every PDF and the source archive from a clean checkout and the unpacked standalone sources. The [revised article](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/1f4df3404f4420dfaa19e1cafe758de4f2a4a091) reproduced from another clean checkout and its source archive. All 13 preceding papers are byte-identical to the earlier verified build. The revised archive also matches on repacking. We used `--cached` for the local TeX bundle. The log checks passed. All seven new pages were rendered and inspected. All pages changed by either round of reader clarifications were inspected again. Unchanged renders were checked by byte comparison. The [publication check](publication_check.py) covered 84 pages, 441 article link targets, 217 retained historical targets, 316 pinned Lean destinations and 17 archive members. Earlier publication and replay receipts remain tied to their cited revisions.

The [integration record](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/96) holds the final main commit, public readback and workflow status. The original problem, definitions, author credit and existing paper URLs are unchanged. This update extends the paper-level exclusion to 58. The general bound is open.
