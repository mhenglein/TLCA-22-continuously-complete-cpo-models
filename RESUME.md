# TLCA 22 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/1bf225a44dc899af6730c42f717b2a26ce91281d) · [Research issue](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · [Previous snapshot](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/32b15ab76b8bd7f0283ec942aea14d8f0b3dd4df)

Main includes the verified work through `de0af4970a4b743b4abc1cafa4feea2f84716d16` and supersedes the earlier draft for those results. This snapshot uses research revision `46bf0244c2f2e26840f77b08fe8c2ffe7447d4ef`. This snapshot includes selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Check the proposed counterexamples for large candidate intervals starting at rank four. Reproduce the counts independently and test which hypotheses suffice beyond upper intervals that are lattices.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B standalone/check.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `notes/2026-12-14-omission-candidates.md`
- `notes/2026-12-14-omission-mesh.md`
- `research/approaches/A040.md`
- `research/registry.json`
- `results/omission_rank_candidates.py`
- `results/omission_rank_candidates.txt`
