# Input-ray detection in the Bloch sphere

## Abstract

Input-ray detection in the Bloch sphere

**Theorem 1.1 (The exact input-ray detection probability).**

Lean statement: `D5/S3/Quantum/PureState/CubeAntipodeFidelityReadout.fiveKraus_spinorChart_loss`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/CubeAntipodeFidelityReadout.fiveKraus_spinorChart_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Preparation error for the five-copy cube antipode*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7428705188>.

*Commentary.*

Use the trace of the normalized pure input projector against the output of the normalized five-copy Dicke density. The four overlap polynomials give the loss in the three squared face-normal coordinates.

**Theorem 1.2 (The chart pole gives the face-normal loss).**

Lean statement: `D5/S3/Quantum/PureState/CubeAntipodeFidelityReadout.fiveKraus_pole_loss`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/CubeAntipodeFidelityReadout.fiveKraus_pole_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Preparation error for the five-copy cube antipode*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7428705188>.

*Commentary.*

The pure pole uses the last Dicke coordinate. The same channel gives the loss polynomial evaluated at squared coordinates zero, zero, and one.

**Theorem 1.3 (Coverage of the Bloch sphere).**

Lean statement: `D5/S3/Quantum/PureState/CubeAntipodeFidelityReadout.bloch_faceSquares_covered`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/CubeAntipodeFidelityReadout.bloch_faceSquares_covered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Preparation error for the five-copy cube antipode*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7428705188>.

*Commentary.*

Each unit face-normal vector belongs to the chart or is its south pole. The inverse chart recovers the squared coordinates used in the probability formula.

## References

- Truth anchor: `D5/S3/Quantum/PureState/CubeAntipodeFidelityReadout.bloch_faceSquares_covered`
- Truth anchor: `D5/S3/Quantum/PureState/CubeAntipodeFidelityReadout.fiveKraus_pole_loss`
- Truth anchor: `D5/S3/Quantum/PureState/CubeAntipodeFidelityReadout.fiveKraus_spinorChart_loss`
- Dependency: [D5/S3/Quantum/PureState/CubeAntipodeFidelityPolynomial](CubeAntipodeFidelityPolynomial.md)
- Dependency: [D5/S3/Quantum/PureState/CubeAntipodeOptimality](CubeAntipodeOptimality.md)
