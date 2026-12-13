# Verification of the context theorem

13 December 2026. [Checked source](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/1038fd6b8954b49bea2ee06ab0ed46c66622b3ec/standalone) · [Transcript](context.txt) · [40 declarations](../standalone/Audit.lean) · [Review](../reviews/context.md)

## Reproduction

From a checkout with Python 3.11+ and the official Lean 4.36.0 release on PATH, run

```sh
python3 standalone/check.py
```

On the Mac used for this run the equivalent command was

```sh
PATH="$HOME/.local/share/lean/4.36.0/bin:$PATH" LEAN_NUM_THREADS=2 python3.12 standalone/check.py
```

The [checker](../standalone/check.py) copies only the named Lean sources, toolchain pin and kernel policy to an empty temporary directory. It checks imports against the build order and uses warnings as errors. The restricted result builds through [Context](../standalone/Context.lean) before Machine, Cone, Tests, Separation, Joins, Maximum or the full Model are available. All direct imports start at Std or earlier local files. No dependency on the separate formal directory, Lake packages or Mathlib is needed.

## Receipt

A clean, nonlocal clone of commit `1038fd6b8954b49bea2ee06ab0ed46c66622b3ec` started and ended clean. The Git object for the standalone source tree is `f191461bd090951d24a33e97d1da09905472494d`. Host Lean 4.36.0 for arm64 macOS was built at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

- PASS. All 40 exact axiom comparisons matched. The [full theorem](../standalone/Model.lean#L89), [restricted theorem](../standalone/Context.lean#L78) and [closed exclusions](../standalone/Result.lean#L19) use propext, Classical.choice and Quot.sound. [Cancellation](../standalone/Head.lean#L229) uses propext and Quot.sound. [Row limits](../standalone/Clock.lean#L35), [term induction](../standalone/Weak.lean#L76) and [the meet shortcut](../standalone/Evaluate.lean#L110) use propext alone. The full list is in the transcript.
- PASS. A fresh Lean kernel accepted the export. Nanoda checked the same export, 2,196 declarations with no errors. This run's export SHA-256 was `dccda9d563767335cef827a6e84ef2dfd9695bea63abb5c2b61823f54f12471e`. Export order can vary. Acceptance is the test.
- PASS. The checker rejected three mutations to copies of the audit text. They removed the context theorem line, added Classical.choice to keepsSyntax and removed Classical.choice from collapseOfMeet, respectively.
- PASS. The audited singleton, variable scope, binder, η and K versus I controls remain in the root list. The [additional examples](context-examples.lean) checked the paper’s two variables, a constant prefix that consumes its argument, a reducible suffix and both exclusions from the restricted assumptions at just one environment. They were elaborated separately with warnings as errors. They are examples, outside the 40 exported roots.

To repeat just the additional examples, run the following from the project root with Lean 4.36.0 on PATH.

```sh
(
  set -eu
  cd standalone
  LEAN_PATH=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-22-examples.XXXXXXXX")
  export LEAN_PATH
  trap 'rm -rf "$LEAN_PATH"' EXIT
  for module in Order Core Clock Syntax Substitution Parallel Diamond Head Witness Weak Evaluate Context
  do
    lean -DwarningAsError=true -o "$LEAN_PATH/$module.olean" "$module.lean"
  done
  lean -DwarningAsError=true --stdin < ../results/context-examples.lean
)
```

## Scope and prior checks

The [original problem](../research/problem.md) and older formal routes are unchanged. [Earlier dependency and provenance notes](standalone.md) describe the strategy used at the earlier revision. The changes here replace the arbitrary infimum construction by one for a sequence, track arbitrary suffixes and isolate the counter from full representation. The restricted theorem does not establish strict inclusion of model classes.

The research infrastructure and proof build have separate gates. Run `python3 scripts/reproduce.py --output /path/to/a/new/TLCA-22-receipt` from a clean checkout for the former. Its experiment list is empty and the optional formal check refers to the earlier proof. Neither counts as a replay of this proof. [Issue 12](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/12) records the final main revision and remote checks.

## Paper

[PDF](../research/claims/TLCA22.pdf) · [Context](../research/claims/C005.md) · [Restricted result](../research/claims/C006.md) · [Syntax](../research/claims/C003.md) · [Order appendix](../research/claims/C004.md)

Use ReportLab 4.4.9 and run `python3 research/render_paper.py /path/to/dejavu` with regular and bold DejaVu Sans and Serif and DejaVuSansMono.ttf. The four core pages are followed by a three-page order appendix. The renderer pins Lean links to the checked revision. Inspect all seven pages with `pdftoppm -png` and compare PDF link targets with the declaration lines. This is independent of the proof check.

The final rendering was checked visually on all seven pages. All 30 link annotations resolved to the intended 29 unique targets. The 27 Lean links point to the checked declaration lines. Both external PDFs returned HTTP 200. PDF SHA-256 is `131d9975dc9bf9307bb86bf4786ec9e1b8502d328959222f6e3745f6958bdb7d`.
