# Equal-mass phase of the Cauchy cell

## Abstract

Equal-mass phase of the Cauchy cell

**Theorem 1.1 (The normalized alias mass is geometric on the half-open phase arc).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.aliasMass_eq_geometric`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.aliasMass_eq_geometric` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* S. Rao Jammalamadaka and Tomasz J. Kozubowski (2001). *A Wrapped Exponential Circular Model*. URL: <https://jammalam.faculty.pstat.ucsb.edu/html/Some%20Publications/2001_WrappedExponential_AP%20AcadSci.pdf>.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

For a phase in (0,P], the nonnegative integer aliases form a geometric series and all negative integer aliases vanish. At the upper endpoint, the alias of frequency zero has weight zero by the Cauchy cell support convention. At P = 2π the interior formula agrees with the wrapped exponential density after scaling by 2π for probability Haar measure.

**Theorem 1.2 (Unit mass on the half-open arc characterizes an explicit phase).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.aliasMass_eq_one_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.aliasMass_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The geometric mass equation determines the phase by a logarithm. The unique solution lies in the open arc, so the seam representative at P also has mass different from one.

**Theorem 1.3 (The open phase arc contains exactly one phase of unit mass).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.exists_unique_aliasMass_eq_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.exists_unique_aliasMass_eq_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

Solve the geometric mass formula for the phase using the logarithm. The strict exponential tangent inequalities place this solution between the endpoints. Exponential injectivity gives uniqueness.

**Theorem 1.4 (The exponential mixture gives the scalar Cauchy kernel).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.integral_density_exp_I`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.integral_density_exp_I` (`✓ std3`). ∎

*Citation.* S. Rao Jammalamadaka and Tomasz J. Kozubowski (2001). *A Wrapped Exponential Circular Model*. URL: <https://jammalam.faculty.pstat.ucsb.edu/html/Some%20Publications/2001_WrappedExponential_AP%20AcadSci.pdf>.

*Commentary.*

For λ > 0, equation (5) gives the density λ exp(−λu) for u > 0, and equation (6) gives the characteristic function φ(t) = (1 − it/λ)⁻¹ for all real t. Here λ = 1/b and t = x. Support reduces the full-line integral to the positive half-line, and the value at u = 0 is immaterial for Lebesgue integration. Apply `D5/S3/Analytic/Fourier/ExponentialWindowComparison.kernel_eq_exponential` at width A = 2b with coordinates (x,0), so 2/A = 1/b.

**Theorem 1.5 (At unit lag the alias kernel has larger norm when its mass is at least one).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.equalMass_kernel_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.equalMass_kernel_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

At unit lag every alias phase agrees by periodicity, so the alias kernel has modulus equal to its mass when the mass is at least one. The continuous mixture has modulus strictly below one for positive width.

In the written proof at P = 2π, the normalized alias mass is the trace of the unit-cell alias symbol. The unit-mass crossing gives trace zero after subtracting the continuous mixture. The proof uses continuous kernel extensions to turn the scalar discrepancy at (1,0) into operator nonzeroness before proving strictness of phase averaging.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/ExponentialWindowComparison.kernel_eq_exponential`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.aliasMass_eq_geometric`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.aliasMass_eq_one_iff`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.equalMass_kernel_separation`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.exists_unique_aliasMass_eq_one`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellMass.integral_density_exp_I`
- Dependency: [D5/S3/Analytic/Fourier/ExponentialWindowComparison](../../../Analytic/Fourier/ExponentialWindowComparison.md)
