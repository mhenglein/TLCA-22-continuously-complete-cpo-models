# TLCA 22 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/554ca873d8ad2e92a4e633ab0937928f2f717fa2) · [Research issue](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · [Previous snapshot](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/ffaa9b0b267fd0236052ef455ed3d222fc62a5de)

Main includes the verified work through `64e3f5440abb714956573d495e3e8401696ae9f5` and supersedes the earlier draft for those results. This snapshot uses research revision `64e3f5440abb714956573d495e3e8401696ae9f5` and selected working files. Cite main for established results. Changes below are provisional.

## Where to resume

Compare the free-witness omission test with the ordered sufficient condition and the arbitrary-loss question in A040. Check the direct counts separately from the argument at every rank. The full spectrum remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B standalone/check.py
```

Only file integrity was checked for the unfinished changes. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

- `notes/2026-12-14-omission-free.md`
- `research/approaches/A040.md`
- `research/registry.json`
- `results/omission_rank_free.py`
- `results/omission_rank_free.txt`
