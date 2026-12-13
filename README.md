# TLCA 22 · Continuous completeness and closed equations

**[Honsell’s question](https://tlca.di.unito.it/opltlca/problem22.pdf)** asks whether a CPO λ-model representing every Scott-continuous self-map can have exactly λβ or exactly λβη as its theory on closed terms.

**Both answers are no.** [Xuyang Peng, Theorem 1.3 and Proposition 5.3](https://hexagonmath.org/pdf/2612.01328v1) settled the question. See the [scope check](research/claims/C001.md) and [prior sources](sources/README.md).

[Read the seven-page paper](research/claims/TLCA22.pdf) · [Edit the LaTeX](research/claims/TLCA22.tex) · [Lean theorem](standalone/Model.lean#L89) · [Both exclusions](standalone/Result.lean#L19)

**What this proof adds.** One prefix sends every term in a fixed finite context to the same value and still distinguishes all βη classes syntactically. In particular T K and T I always agree, though they differ even modulo βη. The [standalone proof](standalone) uses Lean’s standard library. It derives bottom, allows nonunique representatives and assumes no extensionality. See the [exact conventions](research/problem.md), [independent AI reviews](reviews/context.md) and [earlier proof paths](formal/README.md).

**Sharp bound.** [For every n ≥ 2](research/claims/C013.pdf) there is a rigid extensional model on an n-coherent Scott domain whose smallest missing range has size 2^n − 1. Every bounded continuous map has a code. A missing map agrees on every closed input with a represented map of the same range. [Uniform theorem](standalone/Uniform.lean#L46) · [Worked case of seven](research/claims/C012.pdf)

**Open follow-up.** Can a different model have a smallest missing size outside 3, 7, 15, … under the same domain and representation assumptions? Finding some missing map of a cube size does not settle the minimum.

## Papers

| Checked result | Reading copy | Source | Proof guide |
| --- | --- | --- | --- |
| One value for all conversion classes | [PDF](research/claims/TLCA22.pdf) | [LaTeX](research/claims/TLCA22.tex) | [Context theorem](research/claims/C005.md) |
| A model with all two-valued tests | [PDF](research/claims/C007.pdf) | [LaTeX](research/claims/C007.tex) | [C007](research/claims/C007.md) |
| An extensional model missing a symmetry | [PDF](research/claims/C008.pdf) | [LaTeX](research/claims/C008.tex) | [C008](research/claims/C008.md) |
| A rigid extensional model missing a three-valued map | [PDF](research/claims/C009.pdf) | [LaTeX](research/claims/C009.tex) | [C009](research/claims/C009.md) |
| Representation through three implies representation through six | [PDF](research/claims/C010.pdf) | [LaTeX](research/claims/C010.tex) | [C010](research/claims/C010.md) |
| Testing full representation with finite cubes | [PDF](research/claims/C011.pdf) | [LaTeX](research/claims/C011.tex) | [C011](research/claims/C011.md) |
| A rigid model with first failure at seven | [PDF](research/claims/C012.pdf) | [LaTeX](research/claims/C012.tex) | [C012](research/claims/C012.md) |
| Sharp finite tests for every arity | [PDF](research/claims/C013.pdf) | [LaTeX](research/claims/C013.tex) | [C013](research/claims/C013.md) |

## Reproduce

Use Python 3.11+ and Lean 4.36.0. The checker builds in a fresh directory, audits 468 exact axiom sets and replays the export in Lean and Nanoda. [Transcript](results/uniform.txt) · [Verification](results/uniform.md)

```sh
python3 standalone/check.py
```

For the papers use Tectonic 0.17.0, Poppler and DejaVu 2.37. Supply the directory with the font files. The command below uses Debian’s path. The [shared style](research/claims/tlca22.sty) and references are local. [Build details](results/publication.md) · [First six](results/tidy.md) · [Latest checks](results/uniform.md)

```sh
python3 research/render_paper.py /usr/share/fonts/truetype/dejavu
```

[Current state](STATE.md) · [Plan](research/PLAN.md) · [Claims and evidence](research/INDEX.md) · [Earlier order proof](research/claims/C002.md) · [Contributing](CONTRIBUTING.md)
