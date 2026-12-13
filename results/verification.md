# Verification · 13 December 2026

[Verification revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/1e0736d5166759d37d0fc95aa946a249ed42ed59) · [Peng revision](https://github.com/Galuisss/scott-models-and-the-complexity-of-the-omega-rule/commit/f4a96633fa508340a7f4743853e9401095ad109d) · [CI replay](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/actions/runs/49045486444)

The clean run used Python 3.12.5 and Lean 4.36.0 on macOS arm64. The installed Python 3.9.6 failed the template version check. Selecting the existing 3.12 interpreter fixed it. No change to shared runtimes.

```sh
python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-22-reproduction
```

Use a new output directory. The recorded run used a private temporary path. The script cloned committed source and the verifier fetched Peng's pinned upstream and its locked dependencies. Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The 933 cached dependency files were reused. Scott and the local checks were built from source.

| Check | Result |
| --- | --- |
| Repository tests, references and generated index | PASS, 30 tests |
| Named theorem axiom sets | PASS, [19 exact sets](../formal/audit.json) |
| Fresh Lean kernel, exported dependencies | PASS |
| Nanoda, same export | PASS, 6,034 declarations |
| Experiment manifest | NOT_RUN, zero experiments |

The receipt's `formal`, `infrastructure` and `gate` fields were PASS. Its experiment-based status was `INFRASTRUCTURE_ONLY`. Local export SHA-256 was `96a71f98bf81941acd02e4605d13fd712cb3b416aa1612740d7ecf58aea433b9`. The only axioms across the checked roots were `propext`, `Classical.choice` and `Quot.sound`. The two syntax separation results use only the first and last. The free-variable and positive conversion controls use none.

The formal check covers the named results and their dependencies. It does not check the separate omega-rule claims in Peng's paper. The [scope review](../reviews/2026-12-13.md) evaluates whether the definitions match Honsell.
