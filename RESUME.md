# TLCA 22 · Research checkpoint

14 December 2026 · [Current baseline](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/7442cde9607cb93ce860ef79ea91f19eb8eef3bc) · [Research issue](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · [Previous snapshot](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/3348cddc05d363ef819107da5b2158a26c8f0a7a)

Main includes the verified work through `af5360b98d46e7a241cf8cc3c14e337d0e04dd2a` and supersedes the earlier draft for those results. This snapshot uses research revision `af5360b98d46e7a241cf8cc3c14e337d0e04dd2a`. This draft now matches the published research. Earlier work is preserved in the branch history.

## Where to resume

The three-swap and variable stopping tests are on main. Test whether the smaller rows avoiding both bounds can coexist in a single assignment. The full spectrum remains open.

## Verification

Read the latest issue and check ownership before editing. Use the pinned tools from a clean checkout.

```sh
python3 -B standalone/check.py
```

Only file integrity was checked for the unfinished changes. Shared inventories and release notes may still need updating. Confirm the imports, proof assumptions, coverage and review records before integration. Rebuild any manuscripts from source. Carry verified changes onto a fresh branch from main and keep RESUME.md off main.

## Differences from the baseline

The previous draft is superseded by main. Only this resumption note differs.
