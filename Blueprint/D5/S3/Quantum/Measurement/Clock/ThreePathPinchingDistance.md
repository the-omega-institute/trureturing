# Trace distance from the rephased scalar pinching family

## Abstract

Can any choice of path phases and scalar rate reproduce a three-path quantum state?

**Definition 1.1 (State in its ordered eigenbasis).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance.target`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance.target` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coordinates are those of an orthonormal eigenbasis. The diagonal entries p≥q≥r≥0 sum to one. U takes these coordinates to the physical path basis.

**Definition 1.2 (Complete matrix of a rephased model).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance.model`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance.model` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A normalized column x gives the model bI+(1−3b)xx†. The scalar dephasing rate is η=3b. The two lower eigenvalues both equal b for 0≤b≤1/3.

**Definition 1.3 (Path amplitudes under free phase shifts).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance.Rephased`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance.Rephased` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Require x to be normalized and explicitly choose three unit complex phases. Each path component of Ux equals its phase times the corresponding entry of the first column of U. At a nonzero site, division of the two components gives a unit phase. At a zero site both components vanish. When the first column is a flat Fourier vector the condition describes all independent rephasings of an equal-amplitude source.

**Theorem 1.4 (Attained minimum, equality of models and a rate estimate).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance.sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance.sharp` (`✓ std3`). ∎

*Citation.* Chi-Kwong Li and Roy Mathias (1999). *The Lidskii–Mirsky–Wielandt theorem – additive and multiplicative versions*. DOI: [10.1007/s002110050397](https://doi.org/10.1007/s002110050397). URL: <https://cklixx.people.wm.edu/lmw.pdf>.

*Commentary.*

Half the trace norm of the full difference attains its minimum (q−r)/2. Testing the lowest eigenvector against the model gives a difference at least b−r. A second test lies in the top two-dimensional eigenspace and is orthogonal to the model column. Its probability difference is at least q−b. Both tests are genuine rank-one effects whose complements are positive.

The larger lower bound is (q−r)/2+|b−(q+r)/2|. This identifies the unique optimum b and gives a rate-error budget for a nearly optimal fit. Choose x as the first coordinate and b=(q+r)/2. The difference then has diagonal entries 0,(q−r)/2,−(q−r)/2. The two matrices can be equal exactly when q=r, including the maximally mixed and pure endpoints.

The Lidskii–Mirsky–Wielandt eigenvalue inequality supplies classical spectral background. The direct proof here uses the repository's binary-effect bound and positive-majorant bound for trace norm. Applying it to a physical three-way clock assumes the prescribed path phases can be varied and the chosen largest eigenvector has the given path moduli. The formal theorem takes the ordered eigenvalues as input.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance.Rephased`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance.model`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance.sharp`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/ThreePathPinchingDistance.target`
