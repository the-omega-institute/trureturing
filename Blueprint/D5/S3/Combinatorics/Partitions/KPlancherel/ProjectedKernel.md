# ProjectedKernel

## Abstract

The projected source probability sums each raw cover separately. The weighted labelled kernel supplies the reversal, harmonic identity and connectivity required for the stationary law.

The projected source probability sums each raw cover separately. The weighted labelled kernel supplies the reversal, harmonic identity and connectivity required for the stationary law.

**Definition 1.1 (sourceTransition).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.sourceTransition`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.sourceTransition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def sourceTransition (m μ : Reduced k) : ℚ

**Definition 1.2 (columnWeight).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.columnWeight`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.columnWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

def columnWeight (m : Reduced k) (i : Fin k) : ℚ

**Definition 1.3 (columnKernel).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.columnKernel`

*Formalization.* `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.columnKernel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

noncomputable def columnKernel (m μ : Reduced k) : ℚ

**Theorem 1.4 (sourceTransition_eq_doob).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.sourceTransition_eq_doob`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.sourceTransition_eq_doob` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sourceTransition_eq_doob (m μ : Reduced k) (rectangleProduct : ∀ (n : Reduced k) (i : Fin k), sourceCoefficient (fun j => liftReduced n j + rectangle i j) = sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i)) : sourceTransition m μ = doob columnKernel (sourceCoefficient ∘ liftReduced) m μ

**Theorem 1.5 (columnKernel_harmonic).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.columnKernel_harmonic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.columnKernel_harmonic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem columnKernel_harmonic (m : Reduced k) (rectangleProduct : ∀ (n : Reduced k) (i : Fin k), sourceCoefficient (fun j => liftReduced n j + rectangle i j) = sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i)) (pieri : ∑ i ∈ weakCoverColumns (liftReduced m), sourceCoefficient (rawColumnTarget (liftReduced m) i) = sourceCoefficient (liftReduced m)) : (∑ μ, columnKernel m μ * sourceCoefficient (liftReduced μ)) = sourceCoefficient (liftReduced m)

**Theorem 1.6 (columnKernel_eq_labelledKernel).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.columnKernel_eq_labelledKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.columnKernel_eq_labelledKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem columnKernel_eq_labelledKernel (m μ : Reduced k) : columnKernel m μ = labelledKernel rectangleLabelWeight (reducedCycle m) (reducedCycle μ)

**Theorem 1.7 (sourceTransition_connected).**

Lean statement: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.sourceTransition_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.sourceTransition_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Svante Linusson, Alperen Özdemir (2025). *The k-Plancherel Measure and a Finite Markov Chain*. DOI: [10.48550/arXiv.2512.24346](https://doi.org/10.48550/arXiv.2512.24346). URL: <https://arxiv.org/abs/2512.24346v1>.

*Commentary.*

theorem sourceTransition_connected (rectangleProduct : ∀ (n : Reduced k) (i : Fin k), sourceCoefficient (fun j => liftReduced n j + rectangle i j) = sourceCoefficient (liftReduced n) * sourceCoefficient (rectangle i)) (positive : ∀ m : Reduced k, 0 < sourceCoefficient (liftReduced m)) (rectanglePositive : ∀ i : Fin k, 0 < sourceCoefficient (rectangle i)) (m μ : Reduced k) : Relation.ReflTransGen (fun a b => 0 < sourceTransition a b) m μ

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.columnKernel`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.columnKernel_eq_labelledKernel`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.columnKernel_harmonic`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.columnWeight`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.sourceTransition`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.sourceTransition_connected`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KPlancherel/ProjectedKernel.sourceTransition_eq_doob`
- Dependency: [D5/S3/Combinatorics/Partitions/KPlancherel/OneBoxPieri](OneBoxPieri.md)
- Dependency: [D5/S3/Combinatorics/Probability/FiniteKernel](../../Probability/FiniteKernel.md)
