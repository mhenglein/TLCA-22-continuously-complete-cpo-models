# Finite jumps and disjoint copies

13 December 2026 · [Proof revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/tree/00880a95ab13716ae40cc8e3a41383d8273574df/standalone) · [Transcript](spectrum.txt) · [Readings](../reviews/spectrum.md) · [Control](spectrum_control.py) · [Output](spectrum_control.txt)

## Formal check

A fresh single-branch clone at `00880a95ab13716ae40cc8e3a41383d8273574df` had a clean status before and after the run. Its standalone Git tree was `6ca4b58ad456eee52d7ad68a2128d510fc0dfe69`. The host used Python 3.12.5 and the arm64 macOS release of Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Use Python 3.11 or later with that Lean release on PATH. The standalone command needs the Lean standard library only.

```sh
unset LEAN_PATH
LEAN_NUM_THREADS=2 python3 standalone/check.py
```

- PASS. The fresh checker built 101 modules, audited 574 exact declaration axiom sets, 106 more than at [the uniform result](uniform.md), exported and replayed the proof. The Lean kernel accepted the export. Nanoda checked 4,879 declarations without errors.
- SHA-256 of the export was `99ec6063b12c26df65a97f2fd4f3834c8f1c1da322ea31415e386510a4796e13`. The captured transcript has SHA-256 `cb954dc24b296ef236a78cc2d31912a2a4177968a10538344f57cfd461220cd2`. These identify this run. The exact audit checks sets per declaration, independently of transcript layout.
- [C014](../research/claims/C014.md) uses `propext`, `Classical.choice` and `Quot.sound`. The generic tagged embedding results in [C015](../research/claims/C015.md) use at most `propext`. Their application to the uniform family uses all three. See the [exact checker](../standalone/check.py). No formal theorem is claimed for the full spectrum.
- The proof of the two exclusions and the rigid examples is independent of the bounded enumeration. [C010](../research/claims/C010.md) and [C013](../research/claims/C013.md) supply the earlier jump and all example sizes. The statement collecting the possible first failures through 31 is a paper corollary of the linked declarations.

## Direct finite checks

Run `python3 results/spectrum_control.py` and compare stdout with [the recorded output](spectrum_control.txt). The [control revision](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/07617347daacfa2db71417759a6a6579ab6ae550) has the same proof tree. Script SHA-256 is `1be95805ca589a95f763cf16ece8fbfd31f79fd8fbbb727fa20768da604b866d` and output SHA-256 is `7d40df65dfb80178239f4de4e540cc15cd3a51447a29b388cf0323be5121a551`.

At rank four on five labels, 42,550 of 1,048,576 pair assignments admit an extension. Requiring the empty set and singleton values to be fixed and all five four-element outputs to occur gives 443,512 tables and minimum image size 19. This last requirement goes beyond the formal theorem. A separate check counts pairs covering three actual endpoints on six labels. Eight disjoint classes would need at least sixteen of the fifteen pairs. Other controls cover a fixed common subset, tournaments and a restriction error discussed in the review.

These are finite controls. They do not decide [the open count](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/issues/58) or exhibit a model outside the proposed spectrum. See the [study of previous results](../sources/spectrum.md) and the [publication record](journal.md).
