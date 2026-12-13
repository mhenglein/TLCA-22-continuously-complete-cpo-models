# Replay of the two-relation model

13 December 2026 · [C007](../research/claims/C007.md) · [Proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/30318f987ac4f10c5623c4f817dc61a7d9bd6ac6/standalone) · [Full transcript](cliques.txt) · [Review](../reviews/cliques.md)

## Reproduce

From a clean checkout with Python 3.11 or later and Lean 4.36.0 on PATH run

```sh
python3 standalone/check.py
```

The standalone directory suffices. The script copies exactly the listed sources into a fresh directory, treats warnings as errors and audits each named root. It exports the closures of the roots from Result and Example together and gives the same export to Lean and Nanoda. The model imports only the restricted branch through Context and the finite web through Cliques. No full-model result is used to construct it. Lake, Mathlib and the separate formal directory are unnecessary.

## Receipt

A fresh `git clone --no-local` of `30318f987ac4f10c5623c4f817dc61a7d9bd6ac6` was clean before and after the run. The standalone Git tree was `ba38df3f98f2b466d14cf4a7cdafe92e50083697`. Python 3.12.5 and Lean 4.36.0 for macOS arm64 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` ran with two Lean threads.

- PASS. [All 63 axiom sets](cliques.txt) matched, including 23 new roots. In Independent.Web, binary, collapse, both, minimum and separation use propext, Classical.choice and Quot.sound. The other 18 new roots, including the interpretation, criterion, twoValues, missing, automorphism and duplicate, use only propext and Quot.sound.
- PASS. [The checker](../standalone/check.py) rejected three separate edits to the in-memory report. We removed the name of Web.separation, added Classical.choice to Web.criterion and removed Quot.sound from Web.automorphism.
- PASS. The Lean kernel accepted the fresh export. Nanoda checked 2,527 declarations with no errors. This run's export SHA-256 was `657c404aade482a354e3a5487132d19fb894cad5c4a056bd75cdb6948a2341a0`. Export order can vary. The required result is acceptance by both checkers.
- PASS. [The separation theorem](../standalone/Example.lean#L158) combines the inhabited carrier, two distinct singleton labels, the C006 assumptions at every assignment and failure of full representation. [The range bound](../standalone/Example.lean#L136) proves both a list of three possible values and the impossibility of any cover by two. [Explicit evaluations](../standalone/Example.lean#L169) give the three witnesses. [The two selectors](../standalone/Example.lean#L190) differ at every environment. [Joint continuity](../standalone/Example.lean#L200) follows from the paired supremum calculation together with [monotonicity](../standalone/Core.lean#L18). The [equal rows](../standalone/Example.lean#L143) control rules out extensionality. The original [closed exclusions](../standalone/Graph.lean#L120) follow by specializing the restricted theorem.

The repository infrastructure gate is separate. From a clean commit use `python3 scripts/reproduce.py --output /path/to/a/new/TLCA-22-receipt`. Its experiment manifest is empty. Its optional formal step checks an earlier proof. Only the standalone command above checks this example. [Issue 17](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/17) records integration and remote results.

## Paper

Render the [three-page note](../research/claims/C007.pdf) with ReportLab 4.4.9 and DejaVu Sans and Serif in both regular and bold plus DejaVuSansMono.ttf. Run

```sh
python3 research/render_paper.py /path/to/dejavu C007
```

The renderer checks font coverage and page count. We inspected all pages via pdftoppm, verified the 21 Lean targets against their declaration lines at the proof revision, and checked the two local paper links and two external PDFs. Rebuilding the seven-page paper with the default argument gave a byte-identical PDF. SHA-256 of C007.pdf is `3a8003d8fa48a10109e42488cd983cd13fefc39991a7bf435ba924161d736084`.
