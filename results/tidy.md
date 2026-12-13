# Publication and branch audit

13 December 2026 · [A017](../research/approaches/A017.md) · [Issue and main readback](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/46) · [Prior edition](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/92cff1cc885579cdfc8002727f3221e403d8840c)

## Papers

Editable LaTeX is the single source of each paper. The [reading copies](../README.md#papers) stay at the existing PDF URLs. Markdown C003–C006 now point to the seven-page paper. C007–C011 each point to a separate paper. All nine retain their Lean and evidence links. C001 and C002 are separate scope and proof comparison notes for the earlier formalization. Historical review and build records describe their pinned editions.

A clean checkout at the prior edition rebuilt all six papers in sequence. The current change leaves every input to that build untouched. The [build details](publication.md) give the dependencies. With the TeX bundle cached and `FONTDIR` set to the DejaVu directory, use a new empty output directory in `OUT`.

```sh
python3 research/render_paper.py "$FONTDIR" --cached --output "$OUT"
for p in TLCA22 C007 C008 C009 C010 C011; do
  cmp "research/claims/$p.pdf" "$OUT/$p.pdf" || exit 1
  pdfinfo -url "$OUT/$p.pdf"
done
python3 results/publication_check.py
```

Tectonic 0.17.0, Python 3.12 and Poppler. Each engine call had a 120 second bound. All six files matched byte for byte. The last command also checks the earlier five against the pre-LaTeX edition. [C011 has its own receipt](cubes.md). Different tool or font versions may change PDF bytes.

| Paper | Pages | SHA-256 of PDF |
| --- | ---: | --- |
| TLCA22 | 7 | `60f81817c5f3ddd0095b1d720b260c49f5e4b63f08967c4d0618aed523c814a2` |
| C007 | 3 | `2bd3461870ad61dc767119f038627d664165f6eff5036b9896b4816f56a9c49d` |
| C008 | 4 | `765fadb4a9bd797ebcda077fc3e997d84f45675ce43987dc00c77d3034740f19` |
| C009 | 4 | `b1a40f827f9d68f031c729539d6f9a5f24e76942b4e4d6e201c6398840aef21a` |
| C010 | 3 | `8e7b181ea10a9b7837012697db24c0242c0a690b27bfdc63c43c8170e8422817` |
| C011 | 4 | `8ac60d7db873fca685a51d554791ecf7079ec4a07f7e065d1dde0db5885fe4be` |

## Research and cleanup

The first 42 issues had closed with evidence. The abandoned [selector](../research/approaches/A002.md) and [limit](../research/approaches/A003.md) routes remain documented, including the distinction between ordinary and ω₁ completeness. They were superseded for the original question. No impossibility of those methods is inferred. The [finite witness proof](../research/claims/C011.pdf) does not establish that the minimum must be a cube size.

All 20 public task heads listed below were ancestors of `92cff1cc8855`. Each matched its local head. There were no pull requests, outstanding claims for these paths, stashes or dependencies on live branch names. Before removal we checked the remote again, inspected tracked, staged, untracked, ignored and submodule status and verified the attached worktree and its exact tip. Only generated Python bytecode was ignored. Ordinary Git deletion preserved the commit history. Names omit `codex/TLCA-22-`.

- `cliques`, `collapse`, `conversion`, `counter`, `cube-count`, `cube-obstruction`, `cubes`, `eta`, `hom`, `order`
- `rigid`, `scope`, `short`, `six`, `standalone`, `symmetry`, `syntax`, `tex-papers`, `verify`, `weak`

The two local-only branches `limit` and `selector` were still at the initial commit. Their closed issues released ownership. All 22 inactive checkouts and branches were retired. Main and the active seven-output work remained intact. At this checkpoint [#43](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/43), [#44](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/44) and [#45](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/45) were open. The construction in progress was excluded from these six papers. This publication edit changes no Lean source. See the [review](../reviews/tidy.md).
