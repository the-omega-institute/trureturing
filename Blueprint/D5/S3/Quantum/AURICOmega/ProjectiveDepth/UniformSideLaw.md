# Residues of independent uniform Hurwitz gates

## Abstract

Residues of independent uniform Hurwitz gates.

**Theorem 1.1 (The zero-residue recurrence).**

Lean statement: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformSideLaw.zeroResidueMass_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformSideLaw.zeroResidueMass_formula` (`✓ std3`). ∎

*Citation.* loning (2026). *Endpoint depth from projective readouts*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/projective-depth.md>.

*Commentary.*

In loning’s derivation, the zero-residue mass starts at one and is replaced by half of its complementary mass at each step. Its value at depth d is (1 + 2(-1/2)^d)/3.

**Theorem 1.2 (The probability of each endpoint class).**

Lean statement: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformSideLaw.sideLawAfterMore_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformSideLaw.sideLawAfterMore_formula` (`✓ std3`). ∎

*Citation.* loning (2026). *Endpoint depth from projective readouts*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/448cc098bee4cd2d0d6b2b617d548f8f70d6e5c1/experiments/ch39-omega-research/replay/route-readout-certificates/query-notes/projective-depth.md>.

*Commentary.*

In the class law derived by loning, the four axial classes share the zero-residue mass equally. The eight trigram classes share the complementary mass equally.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformSideLaw.sideLawAfterMore_formula`
- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformSideLaw.zeroResidueMass_formula`
- Dependency: [D5/S3/Quantum/AURICOmega/HurwitzChiralParity](../HurwitzChiralParity.md)
- Dependency: [D5/S3/Quantum/AURICOmega/NativeCyclicSpinObstruction](../NativeCyclicSpinObstruction.md)
