# Sixteen times suffice for uniform average mixing on the eight-vertex path

## Abstract

A positive probability law on at most sixteen distinct positive times gives uniform average mixing on the eight-vertex path.

**Theorem 1.1 (A positive law with at most sixteen support times).**

$$\exists (S: \operatorname{Finset}\left(\mathbb{R}\right)), (\exists (w: \mathbb{R}\to\mathbb{R}), (\operatorname{Nonempty}\left(S\right) \land \operatorname{card}\left(S\right) \le 16 \land (\forall t \in S, (0 < t \land 0 < \operatorname{w}\left(t\right))) \land \sum_{t \in S} \operatorname{w}\left(t\right) = 1 \land \forall (u: \operatorname{Fin}\left(8\right)), (\forall (v: \operatorname{Fin}\left(8\right)), (\sum_{t \in S} \operatorname{w}\left(t\right) \cdot \operatorname{normSq}\left(\operatorname{exp}\left(t \cdot i \cdot A\right)\left(u, v\right)\right) = \frac{1}{8}))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/VirenP8/Support.result` (`✓ std3`). ∎

*Resolves.* `Problems/viren-2026-p8-fewer-than-seventeen-times` (proved) by `D5/S3/Quantum/Walks/VirenP8/Support.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"viren-2026-p8-fewer-than-seventeen-times","declaration_gid":"D5/S3/Quantum/Walks/VirenP8/Support.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Shourya Viren (2026). *Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices*. DOI: [10.48550/arXiv.2612.12347](https://doi.org/10.48550/arXiv.2612.12347). URL: <https://arxiv.org/html/2612.12347v1#S7.p3.1>.

*Commentary.*

The vertices are numbered zero through seven, with an edge between consecutive vertices. The entries being averaged are the squared complex moduli of the exponential of time times the imaginary unit times the adjacency matrix. The law has a nonempty set of distinct positive real times and positive weights summing to one. Every entry of the averaged matrix equals one eighth.

A diagonal change of phase relates the complex walk to the exponential of a real skew-symmetric path generator. Transposition and path reversal give sixteen off-diagonal representatives. The row sums then determine the diagonal. The sample matrix has these sixteen coordinates and a constant normalization row.

The Appendix A times supply the columns of the exact sample matrix. Integer checks bound the error of a degree-twelve Taylor sum followed by eight rounded squarings. A preconditioned residual below one fortieth proves invertibility. The solution differs from the approximate weights by less than one two-hundred-fiftieth in the supremum norm, which proves positivity.

Move the first sample through the interval from 0.77 to 2.14 and express the moving column in the original sample basis. The minimum of the continuous boundary functions is positive at one end and negative at the other. At a zero of this minimum, the moving column and the retained columns still give the same weighted coordinates, with one weight zero. Discard zero weights and sum the weights of indices with equal times. The minimum support size remains open.

## References

- Truth anchor: `D5/S3/Quantum/Walks/VirenP8/Support.result`
