# Analytic analytic source: Schoenfeld

## Abstract

Analytic analytic source: Schoenfeld

Faithful source transplant from google-deepmind/cryptids at immutable revision e5f59ed70d1549a61ef8873a6fbae9268fdbd557, Cryptids/Semantics/Riemann/Analytic.lean. Copyright 2026 Google LLC, Apache-2.0; the full license is docs/reports/licenses/cryptids-LICENSE.txt. Only routing and current-pin API adaptations are local. The original declaration namespace and proof ownership are preserved. This is reuse of the upstream proof, not a claim of new mathematical content. Retire this transplant when an equivalent RH-only real-variable psi estimate above 5000 is present at this repository own Mathlib revision in lake-manifest.json; directly reference that supplier and remove its unused transplanted closure. The bound concerns literal Mathlib RiemannHypothesis and Chebyshev.psi for every real x at least 5000. The coefficient is seven eighths. This supplies an analytic estimate for the continuing actual-integer Robin argument; the Robin inequality and the 5040 endpoint are not conclusions here.

**Theorem 1.1 (abs psi sub self le seven eighths of five thousand le).**

Lean statement: `D5/S3/Weil/Mertens/Cryptids/Schoenfeld.abs_psi_sub_self_le_seven_eighths_of_five_thousand_le`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/Cryptids/Schoenfeld.abs_psi_sub_self_le_seven_eighths_of_five_thousand_le` (`✓ std3`). ∎

*Citation.* Google LLC (Google DeepMind) (2026). *Cryptids — formal RH Chebyshev psi estimate and analytic source closure*. URL: <https://github.com/google-deepmind/cryptids/blob/e5f59ed70d1549a61ef8873a6fbae9268fdbd557/Cryptids/Semantics/Riemann/Analytic.lean>.

*Commentary.*

Applying this bound with the frozen theorem D5/S3/Zeros/GRH.riemannHypothesis gives |ψ(x)−x| ≤ (7/8)√x (log x)² for every real x ≥ 5000.

## References

- Truth anchor: `D5/S3/Weil/Mertens/Cryptids/Schoenfeld.abs_psi_sub_self_le_seven_eighths_of_five_thousand_le`
- Dependency: [D5/S3/Weil/Mertens/Cryptids/DigammaBinet](DigammaBinet.md)
- Dependency: [D5/S3/Weil/Mertens/Cryptids/ExplicitLarge](ExplicitLarge.md)
- Dependency: [D5/S3/Weil/Mertens/Cryptids/HorizontalBounds](HorizontalBounds.md)
- Dependency: [D5/S3/Weil/Mertens/Cryptids/VonMangoldtCount](VonMangoldtCount.md)
- Dependency: [D5/S3/Weil/Mertens/Cryptids/WeightedStieltjes](WeightedStieltjes.md)
