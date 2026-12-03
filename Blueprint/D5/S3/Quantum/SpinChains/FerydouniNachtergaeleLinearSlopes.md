# Linear growth of both signed slopes

## Abstract

Linear growth of both signed slopes

**Definition 1.1 (The source slope claim).**

$$claim \Leftrightarrow ((\forall L \in Nat,\; 2 \le L \Rightarrow \left(0 < \mathrm{groundDimension}\left(L\right) \land \left(\mathrm{groundDimension}\left(L\right) < 3^{L} \land \mathrm{hasSourceSlopes}\left(L\right)\right)\right)) \land \left(\exists a \in Real,\; 1/2 \le a \land \left(a \le 1 \land \left(\mathrm{Tendsto}\left((fun L \mapsto \mathrm{muPlus}\left(L\right) / L), atTop, \mathrm{nhds}\left(-a\right)\right) \land \mathrm{Tendsto}\left((fun L \mapsto \mathrm{muMinus}\left(L\right) / L), atTop, \mathrm{nhds}\left(a\right)\right)\right)\right)\right))$$

*Formalization.* `D5/S3/Quantum/SpinChains/FerydouniNachtergaeleLinearSlopes.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Robert Ferydouni and Bruno Nachtergaele (2026). *On the Spectrum of Some Temperley-Lieb Spin Chains*. DOI: [10.48550/arXiv.2609.38074](https://doi.org/10.48550/arXiv.2609.38074). URL: <https://arxiv.org/abs/2609.38074v1>.

*Commentary.*

For each open chain of length L ≥ 2, base-three indices encode magnetic words in the order −1, 0, 1. The local term is the singlet projection minus the real perturbation parameter times the total-spin-one projection. Let D be the kernel dimension at parameter zero. The tracked spacing uses increasing eigenvalues counted with multiplicity at zero-based indices D−1 and D. The predicates and slopes below are defined by the two one-sided limits of the difference quotient in Eq. (6.10). The ratios coerce L to a real number.

**Theorem 1.2 (The common slope density).**

$$(\forall L \in Nat,\; 2 \le L \Rightarrow \left(0 < \mathrm{groundDimension}\left(L\right) \land \left(\mathrm{groundDimension}\left(L\right) < 3^{L} \land \mathrm{hasSourceSlopes}\left(L\right)\right)\right)) \land \left(\exists a \in Real,\; 1/2 \le a \land \left(a \le 1 \land \left(\mathrm{Tendsto}\left((fun L \mapsto \mathrm{muPlus}\left(L\right) / L), atTop, \mathrm{nhds}\left(-a\right)\right) \land \mathrm{Tendsto}\left((fun L \mapsto \mathrm{muMinus}\left(L\right) / L), atTop, \mathrm{nhds}\left(a\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/SpinChains/FerydouniNachtergaeleLinearSlopes.result` (`✓ std3`). ∎

*Resolves.* `Problems/ferydouni-nachtergaele-2026-open-spin-one-linear-slopes` (proved) by `D5/S3/Quantum/SpinChains/FerydouniNachtergaeleLinearSlopes.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ferydouni-nachtergaele-2026-open-spin-one-linear-slopes","declaration_gid":"D5/S3/Quantum/SpinChains/FerydouniNachtergaeleLinearSlopes.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Robert Ferydouni and Bruno Nachtergaele (2026). *On the Spectrum of Some Temperley-Lieb Spin Chains*. DOI: [10.48550/arXiv.2609.38074](https://doi.org/10.48550/arXiv.2609.38074). URL: <https://arxiv.org/abs/2609.38074v1>.

*Commentary.*

Termwise reindexing of bond matrix columns gives conjugate linear operators. The conjugacy preserves the kernel dimension and characteristic polynomial. Sorting the roots with multiplicity and reversing the order gives the same increasing eigenvalue list.

Joining ground states yields a triplet density by subadditivity. The bilinear insertion defect gives a lower comparison for the maximal first-excited compression. The fixed-block upper comparison then gives the same limiting density. A polarized insertion bounds the minimum excited compression uniformly. These estimates give the common signed limits and prove the conjecture following Eq. (6.10).

## References

- Truth anchor: `D5/S3/Quantum/SpinChains/FerydouniNachtergaeleLinearSlopes.claim`
- Truth anchor: `D5/S3/Quantum/SpinChains/FerydouniNachtergaeleLinearSlopes.result`
- Dependency: [D5/S3/Quantum/SpinChains/FerydouniNachtergaele/DensityBounds](FerydouniNachtergaele/DensityBounds.md)
- Dependency: [D5/S3/Quantum/SpinChains/QuantumGroupChainRealSpectrumRefutation](QuantumGroupChainRealSpectrumRefutation.md)
