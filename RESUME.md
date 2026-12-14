# TLCA 22 · Research checkpoint

14 December 2026 · [Main baseline](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/554ca873d8ad2e92a4e633ab0937928f2f717fa2) · [Coordination issue](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/174) · [Previous snapshot](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/1eeea4ac763823dd70f5a24bcae274abd4d36ab2)

Main now includes work through `64e3f5440abb714956573d495e3e8401696ae9f5` and supersedes the earlier snapshot for that work. This draft uses source revision `64e3f5440abb714956573d495e3e8401696ae9f5` and selected files listed below. Cite the published results on main. Treat later additions as provisional.

## Where to resume

Read the ordered test in research/approaches/A040.md. Seek a sharp omission bound without a fixed order of the essential labels. Neither the two-loss theorem nor the sufficient order condition settles arbitrary loss.

## Verification

Check the latest issue, ownership and main before editing. Start with the pinned tools in a clean checkout.

```sh
python3 -B standalone/check.py
```

The baseline was checked separately. This draft was checked for file integrity only. Check for missing imports, ledger entries and tests. Verify the exact hypotheses and complete the relevant replay or proof review before integration. Carry only reviewed changes to a fresh branch from main and keep RESUME.md off main.

## Differences from main

No additional proof files. Only this resumption note differs from main.
