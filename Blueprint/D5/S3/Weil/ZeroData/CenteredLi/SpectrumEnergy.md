# Finite and infinite squared-multiplicity energies

## Abstract

Conjugate-paired Cayley packets have exact diagonal square energy.

**Definition 1.1 (EnergyTerm).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.energyTerm`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.energyTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a positive-ordinate spectrum S and index j, e(S,j) is twice m(j) squared divided by D(gamma(j)). The factor two retains both conjugate ordinate signs.

**Definition 1.2 (BandEnergy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.bandEnergy`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.bandEnergy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a spectrum S and real T,V, the band energy is the finite sum of e(S,j) over the cutoff at V with the cutoff at T removed. When T<=V this is the height band T<gamma(j)<=V.

**Definition 1.3 (TailEnergy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.tailEnergy`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.tailEnergy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a spectrum S and real T, the tail energy is the real series whose jth term is e(S,j) if T<gamma(j), and zero otherwise. Its definition is unconditional; limit identifications below assume summability.

**Definition 1.4 (SignedFrequency).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signedFrequency`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signedFrequency` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, index j and Boolean sign b, the signed frequency is q(gamma(j)) when b is true, and its complex conjugate when b is false.

**Definition 1.5 (SignedCoefficient).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signedCoefficient`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signedCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, index j and Boolean sign b, the signed coefficient is m(j)a(gamma(j)) when b is true, and its complex conjugate when b is false.

**Theorem 1.6 (EnergyTerm nonneg).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.energyTerm_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.energyTerm_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every diagonal energy term e(S,j) is nonnegative for every positive-ordinate spectrum and index.

**Theorem 1.7 (TailEnergy nonneg).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.tailEnergy_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.tailEnergy_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real tail-energy series is nonnegative for every spectrum and real cutoff.

**Theorem 1.8 (Q injective).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.q_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.q_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complex Cayley frequency is injective as a function of the real height.

**Theorem 1.9 (Q im pos).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.q_im_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.q_im_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive real height t, the imaginary part of q(t) is strictly positive.

**Theorem 1.10 (Norm signedFrequency).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.norm_signedFrequency`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.norm_signedFrequency` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive-ordinate spectrum, index and Boolean sign, the signed Cayley frequency has unit norm.

**Theorem 1.11 (SignedFrequency injective).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signedFrequency_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signedFrequency_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive-ordinate spectrum S, its signed Cayley frequency is injective on pairs of an index and a Boolean sign. Positive ordinates place the two signs in disjoint open semicircles.

**Theorem 1.12 (Signed packet pair).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signed_packet_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signed_packet_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S, index j and natural n, summing the two signed coefficient-frequency terms gives the complex embedding of m(j)K(n,gamma(j)).

**Theorem 1.13 (Signed packet sum).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signed_packet_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signed_packet_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S, finite index set s and natural n, the signed exponential packet summed over s and both signs equals the complex embedding of the real paired kernel packet over s.

**Theorem 1.14 (Signed coefficient pair energy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signed_coefficient_pair_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signed_coefficient_pair_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and index j, the sum of the squared coefficient norms for both Boolean signs equals e(S,j).

**Theorem 1.15 (Signed coefficient energy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signed_coefficient_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signed_coefficient_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and finite index set s, the total squared norm of the two signed coefficients per index equals the sum of e(S,j) over s.

**Theorem 1.16 (Spectrum cut mono).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.spectrum_cut_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.spectrum_cut_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and real T<=V, its cutoff at T is contained in its cutoff at V.

**Theorem 1.17 (Packet sub eq band).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.packet_sub_eq_band`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.packet_sub_eq_band` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S, natural n and real T<=V, the difference p(V,n)-p(T,n) is the kernel packet on the height band T<gamma(j)<=V.

**Theorem 1.18 (Finite packet difference meanSquare tendsto).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.finite_packet_difference_meanSquare_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.finite_packet_difference_meanSquare_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and real T<=V, the discrete square mean of p(V)-p(T) tends to the finite band energy as the natural sample size tends to infinity.

**Theorem 1.19 (Finite packet difference meanNorm tendsto).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.finite_packet_difference_meanNorm_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.finite_packet_difference_meanNorm_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and real T<=V, the root mean square of p(V)-p(T) tends to the square root of its finite band energy.

**Theorem 1.20 (BandEnergy eq sum tail).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.bandEnergy_eq_sum_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.bandEnergy_eq_sum_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and real T,V, the band energy equals the sum over the cutoff at V of e(S,j) when gamma(j)>T, and zero otherwise.

**Theorem 1.21 (Spectrum cut tendsto).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.spectrum_cut_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.spectrum_cut_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S, its finite inclusive cutoff sets tend to the complete index set as the real cutoff tends to infinity.

**Theorem 1.22 (BandEnergy tendsto tailEnergy).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.bandEnergy_tendsto_tailEnergy`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.bandEnergy_tendsto_tailEnergy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S whose energy terms are summable and every fixed real T, the finite band energy between T and V tends to the strict-tail energy above T as V tends to infinity.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.bandEnergy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.bandEnergy_eq_sum_tail`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.bandEnergy_tendsto_tailEnergy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.energyTerm`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.energyTerm_nonneg`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.finite_packet_difference_meanNorm_tendsto`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.finite_packet_difference_meanSquare_tendsto`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.norm_signedFrequency`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.packet_sub_eq_band`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.q_im_pos`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.q_injective`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signedCoefficient`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signedFrequency`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signedFrequency_injective`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signed_coefficient_energy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signed_coefficient_pair_energy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signed_packet_pair`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.signed_packet_sum`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.spectrum_cut_mono`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.spectrum_cut_tendsto`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.tailEnergy`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.tailEnergy_nonneg`
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Orthogonality](Orthogonality.md)
