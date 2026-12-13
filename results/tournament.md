# Counting outputs by complementary pairs

13 December 2026 · [C016](../research/claims/C016.md) · [Review](../reviews/tournament.md) · [Release log](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/71)

## Formal verification

The clean proof revision [2796b60](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/2796b6064d5a2c5766bdb945ae3014914d5d45b3/standalone) has standalone tree `c9ea74842c6f9ed46f25cbf73897d28d13f09599`. The fresh single-branch clone was clean before and after the run. The check used Python 3.12.5 and Lean 4.36.0 for arm64 macOS at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Use Python 3.11 or later and that Lean version on PATH.

```sh
unset LEAN_PATH
LEAN_NUM_THREADS=2 python3 standalone/check.py
```

- PASS. The checker built 103 proof modules and the audit, checked 585 exact axiom sets and replayed the export. The Lean kernel accepted it. Nanoda checked 4,926 declarations without errors.
- The [eleven new checks](tournament.txt#L576-L586) include three declarations with no axioms. The eight others use exactly `propext`, `Classical.choice` and `Quot.sound`. See the [checker](../standalone/check.py) and [prior run](spectrum.md).
- The export had SHA-256 `42440e014ed59b6d0742f9b6330a2c2f29e360559d6bec683d61c58fc08e3421`. The [transcript](tournament.txt) has SHA-256 `2b397c159418a4a766bdc664349105adac76d9c8347430d82c6ce75831add7fb`. These identify this run.

## Direct controls

```sh
python3 results/tournament_control.py | cmp - results/tournament_control.txt
```

The [script](tournament_control.py) checks all choices of nonempty outputs contained in each pair for one to five labels. This gives 59,049 assignments at five labels. It breaks ties by the smaller index and checks the complement property and disjoint possible outputs of good sets. Each such output contains all the forced winners and can omit at most one element. Checking the two endpoints of that interval therefore suffices. This does not enumerate all monotone maps.

Three explicit maps on five labels check the limits of the triple extension. The first two in the [output](tournament_control.txt) test recovery and the complement property. In the third case removing extra winners increases the image size from 9 to 10. The script checks all inclusions in each example. None of the examples falsifies the proposed bound. The general proof uses no search.

Script SHA-256 `ff6c52319f3ad096683895eb918e501551fd8a4a9bbf4dd84e3172236a5c7a04`. Output SHA-256 `daf6b91a0e065a99fc874acf5d90e935ddde07a87c5b93dc0eab8811e3acb43c`.

## Integration

[Public main at c75b56c](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/c75b56c0861c8a36b809554e6ed56bbcf5f629b9) had the same proof tree. A clean clone and the extracted source ZIP each reproduced all eleven PDFs and the ZIP byte for byte. The ten earlier TeX and PDF pairs were unchanged from the [academic edition](journal.md). The new four pages were rendered and inspected after revision. The [article audit](publication_check.py) checked 61 pages, 348 URL targets counted per article, 217 retained targets, 252 pinned Lean links and 14 package members. The ZIP had SHA-256 `b70dbe77a5895cbbbb282dfee284d42911b30403ff32866c16dbbc527172834f`.

The 31 repository tests passed. The clean `scripts/reproduce.py` run covered infrastructure only. Its template experiment and formal fields were `NOT_RUN`. Both [GitHub research checks](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/actions/runs/49151833238) and [two-kernel CI](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/actions/runs/49151833258) passed. We compared all 285 Git blobs, retrieved 27 publication files byte for byte and checked all 67 relative README links on the public default branch. See the [issue receipt](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/71#issuecomment-7678584287). The [later count](../research/claims/C017.md) uses this bound.
