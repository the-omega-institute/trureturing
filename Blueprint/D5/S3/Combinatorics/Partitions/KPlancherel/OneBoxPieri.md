# OneBoxPieri

## Abstract

The one-box identity ranges over all raw weak-cover targets of the lifted reduced shape. The projected-cover equivalence retains its column and the cyclic predecessor label.

The one-box identity ranges over all raw weak-cover targets of the lifted reduced shape. The projected-cover equivalence retains its column and the cyclic predecessor label.

**Theorem 1.1 (sourcePolynomial_oneBoxPieri).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/OneBoxPieri.sourcePolynomial_oneBoxPieri`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/OneBoxPieri.sourcePolynomial_oneBoxPieri` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sourcePolynomial_oneBoxPieri {k : ℕ} (hk : 0 < k) (r : Reduced k) : let m := liftReduced r let σ := Fin (degree m + 1) MvPolynomial.hsymm σ ℚ 1 * sourcePolynomial σ m = ∑ n ∈ weakCoverTargets m, sourcePolynomial σ n

**Theorem 1.2 (projectedColumns_iff_labelledMove).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/OneBoxPieri.projectedColumns_iff_labelledMove`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/OneBoxPieri.projectedColumns_iff_labelledMove` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem projectedColumns_iff_labelledMove (m μ : Reduced k) (i : Fin k) : i ∈ projectedColumns m μ ↔ LabelledMove (reducedCycle m) (reducedCycle μ) i.castSucc ((reducedCycle m).symm i.castSucc)

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/OneBoxPieri.projectedColumns_iff_labelledMove`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/OneBoxPieri.sourcePolynomial_oneBoxPieri`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/CoreRealization](CoreRealization.md)
