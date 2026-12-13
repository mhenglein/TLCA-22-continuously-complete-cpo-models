# Adaptive tree checks

13 December 2026 · [Proofs and limits](../../notes/22-adaptive.md) · Follow-up to bba5ec9ed06f6918f596fd4765e6745a25b5a33f.

Use Python 3.12.5 and Lean 4.36.0 with the repository replay binaries on PATH.

```sh
python3.12 experiments/22-vc/adaptive.py
out=$(mktemp -d)
cp standalone/TraceBoundAdaptive.lean standalone/nanoda.json "$out/"
cd "$out"
export LEAN_PATH=.
lean -DwarningAsError=true -o TraceBoundAdaptive.olean TraceBoundAdaptive.lean
leanexport TraceBoundAdaptive -- Adaptive.oneExtra > proof.ndjson
leanchecker --from-export proof.ndjson
nanoda_bin nanoda.json < proof.ndjson
```

PASS. Lean default kernel and Nanoda, 1,816 declarations. Exact dependencies of Adaptive.oneExtra were propext, Classical.choice and Quot.sound. SHA-256 for the [source](../../standalone/TraceBoundAdaptive.lean) was `86e0342cb464ea85ff3cc6b87c30d76939179248c70fad30773b3fa26a559c8d`. Export SHA-256 was `4272266978feb2b1746e4d2530295218384365f57401f11e9589b9c23425f254`.

The module imports only Std. One checks inclusion, contraction on active labels and survival of at least one of any two distinct input labels. Monotonicity for list inclusion in both directions handles permutations and repetitions. Tree.fork records the same query on both branches, with opposite truth values. Each child can choose fresh queries. Tree.lift preserves answers on all active labels, including when fixing a queried input bit. The formal result concerns H. The complement translation, rank-four lemma and bad-root construction are ordinary proofs. This isolated replay does not change the shared audit.

PASS. The [direct checker](../../experiments/22-vc/adaptive.py) tests all comparable inputs of H and C in the two-loss family, compares the images, and maximizes one plus the smaller child depth over all nonconstant queries. Columns below use H including empty.

| m | k | output count | depth | outputs with 0 | depths with / without 0 |
|---|---|---|---|---|---|
| 6 | 4 | 31 | 4 | 10 | 3 / 4 |
| 7 | 5 | 56 | 5 | 15 | 3 / 5 |
| 8 | 6 | 106 | 6 | 25 | 4 / 6 |
| 9 | 7 | 206 | 7 | 45 | 5 / 7 |

At rank four on five labels the script checks all 4^10 pair choices for fixed singletons. Each pair may add at most one label by the loss bound. Exactly 42,550 assignments have a proper union on every triple. The test checks the abstract four-row splits with both boundary layers supplied. It does not assert that arbitrary completions give all boundary rows.

An earlier exploratory random tournament run (seed 1, 500 samples per size 4–13) found no one-loss failure. It is superseded by the universal one-loss proof and is not needed for reproduction.
