# A040 article check, 15 December 2026

The [companion](../research/claims/A040.pdf) explains the [rank-seven proof](../notes/2026-12-15-a040-donor125.md) and its dependence on the earlier local comparisons. It keeps their derivations in the linked notes. The mathematical source revision is [f655246](https://github.com/mhenglein/TLCA-22-continuously-complete-cpo-models/commit/f65524628df93d96c7feef59d1416605d3cd67a7).

The editorial review corrected the distinction between total charges and average scores, the 56 entries of a six-mark list, the graph adjustment at each ground size and the assumptions of the deficit bounds. A separate Codex reader checked the revised paper first, then compared the tables, the 17-label transfer, the 18-label deficit, the domain assumptions and the remaining cases with the source records. No material mismatch remained. This was an internal review.

Five Python checks with assertions enabled reproduced their saved transcripts. The [final comparison](../results/a040_overnight_donor125.txt) gives positive margins of 437571/91000000 and 133583/22750000 above the average bound. The commands are in Section 6 of the article. These comparisons depend on the written structural lemmas. They do not give an end-to-end Lean proof.

Under the [C017 assumptions](../research/claims/C017.md), representation through 63 implies representation through 124. Counts 125 and 126 remain open. This result concerns the first missing finite range. It leaves the original question about closed equations separate.

The archive rebuilt all 27 PDFs and the ZIP byte for byte with Tectonic 0.17.0. Earlier paper pages rendered identically after the links were pinned. The internal GitHub targets were checked against their revisions.
