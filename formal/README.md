# Verify the closed equations

Use Python 3.11+, Git, a network connection and the official Lean 4.36.0 distribution with Lake, leanexport, leanchecker and nanoda_bin. From the repository root run

```sh
python3 scripts/check_formal.py
```

The script checks out [Xuyang Peng's pinned proof](https://github.com/Galuisss/scott-models-and-the-complexity-of-the-omega-rule/tree/f4a96633fa508340a7f4743853e9401095ad109d) in a fresh temporary directory. It fetches the Mathlib imports for Scott, builds only that library, checks package revisions and compiles [the scope checks](TLCA22.lean). It audits [19 declarations](audit.json) separately, then exports those roots with their dependencies for Lean and Nanoda. The printed digest identifies that run's export. Only standard Lean axioms are permitted. The verifier needs no system-wide installation changes.

- `noBeta` and `noBetaEta` use the **given** interpretation under every environment. Both assume just nonempty directed joins in addition to Peng's Full structure.
- `independent` compares η expansions of any two representatives with identical application. It does not equate the representatives.
- `inhabited` checks the singleton extensional model. `openVariable` rejects a free index. `reduction` checks the positive conversion I I = I. Peng supplies the negative conversion tests on U and U I.

This covers TLCA 22 only. See the [fresh-clone protocol](../docs/reproduction.md).
