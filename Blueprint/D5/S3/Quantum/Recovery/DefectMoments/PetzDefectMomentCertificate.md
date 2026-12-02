# Petz defect moment certificate

## Abstract

Affine trials give an attained scalar lower bound for the inverse spectral moment. The forward skew kernel bounds the inverse-moment tail.

The positive measure and its finite inverse moment are hypotheses. In the manuscript's normalization ν = J μ, where μ has mass one and J is the total mass of ν. The finite partial-trace extension requires the exact conditional resolvent remainder for the mixed left and right multiplication pencil on matrices right-supported on the reference state. Constructing the integrated vector spectral measure, identifying its endpoint inverse moment with entropy loss, and deriving the forward skew inequality are separate steps in that extension.

**Theorem 1.1 (The integrated affine gap).**

$$\begin{aligned}&\forall \nu\in \mathcal{M}(\mathbb{R}), a,b,B\in \mathbb{R}\\&m_{0}=\nu(\mathbb{R}),\quad m_{j}=\int u^{j}\,\mathrm{d}\nu(u),\quad j=1,2,3\\&Q(a,b)=2(m_{0}a+m_{1}b)-(m_{1}a^{2}+2m_{2}ab+m_{3}b^{2}),\quad \Delta=\int \frac{1}{u}\,\mathrm{d}\nu(u)\\&\operatorname{Finite}(\nu)\land \operatorname{ae}_{\nu}(0<u\le B)\land \frac{1}{u}\in L^{1}(\nu)\Rightarrow \\&Q(a,b)=\int (2(a+bu)-u(a+bu)^{2})\,\mathrm{d}\nu(u)\land\\&\Delta-Q(a,b)=\int \frac{(1-u(a+bu))^{2}}{u}\,\mathrm{d}\nu(u)\land\\&Q(a,b)\le \Delta\land (\Delta=Q(a,b)\iff \operatorname{ae}_{\nu}(u(a+bu)=1))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate.affine_variational_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ν be a finite positive measure on the real line. Write ae with subscript ν for a statement holding ν-almost everywhere. The measure lies in (0,B] almost everywhere, and the reciprocal is integrable. These conditions allow zero in the closed support.

Expand the affine trial in the first four moments, then subtract the trial integrand from the reciprocal. The difference is the squared residual divided by the spectral variable. It is integrable by the identity and nonnegative by positivity of the variable. Its integral vanishes exactly when the affine trial interpolates the reciprocal almost everywhere.

**Theorem 1.2 (The attained degree-one certificate).**

$$\begin{aligned}&\forall \nu\in \mathcal{M}(\mathbb{R}), B\in \mathbb{R}\\&m_{0}=\nu(\mathbb{R}),\quad m_{j}=\int u^{j}\,\mathrm{d}\nu(u),\quad j=1,2,3\\&Q(a,b)=2(m_{0}a+m_{1}b)-(m_{1}a^{2}+2m_{2}ab+m_{3}b^{2}),\quad \Delta=\int \frac{1}{u}\,\mathrm{d}\nu(u)\\&D=m_{1}m_{3}-\left(m_{2}\right)^{2},\quad L=\begin{cases}\frac{\left(m_{0}\right)^{2}}{m_{1}}&D=0\\\frac{\left(m_{0}\right)^{2}}{m_{1}}+\frac{(m_{1}-m_{0}\frac{m_{2}}{m_{1}})^{2}}{\frac{D}{m_{1}}}&D\neq 0\end{cases}\\&\operatorname{Finite}(\nu)\land \nu\neq 0\land \operatorname{ae}_{\nu}(0<u\le B)\land \frac{1}{u}\in L^{1}(\nu)\Rightarrow \\&0<m_{1}\land 0\le D\land (D=0\iff \operatorname{ae}_{\nu}(u=\frac{m_{1}}{m_{0}}))\land\\&L=\max_{(a,b)\in \mathbb{R}^{2}} Q(a,b)\land L\le \Delta\land\\&(D=0\Rightarrow L=\Delta)\land (0<D\Rightarrow \frac{\left(m_{0}\right)^{2}}{m_{1}}<L)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate.degree_one_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive measure is now nonzero. The Gram determinant divided by the first moment is the integral of the squared centered variable against u dν, with center m₂/m₁. Vanishing of this integral forces a constant spectrum almost everywhere. In that case the constant trial m₀/m₁ attains the inverse moment.

For a positive determinant, completing the square in the centered basis gives the attained affine value. Its correction vanishes only if the ordinary variance under ν is zero. Thus the affine value strictly exceeds the constant-trial value for every nonconstant spectrum.

The attained maximum and the integrated gap give a support criterion. The continuous residual polynomial 1 − u(a + bu) vanishes throughout the closed support if it vanishes almost everywhere. Its value at zero is one, and its degree is at most two, so equality requires at most two positive support points. Conversely, interpolating the reciprocal at one or two positive support points gives equality. In particular, zero in the closed support gives strict inequality.

**Theorem 1.3 (A three-scale rational separation).**

$$\begin{aligned}&M_{j}=\sum_{k=0}^{j} \frac{\operatorname{choose}(j,k)(\frac{1}{1000}49^{k+2}+\frac{131}{250}(-1)^{k+2}+\frac{19}{40})}{(k+1)(k+2)},\quad j\in \mathbb{N}\\&D=M_{1}M_{3}-\left(M_{2}\right)^{2},\quad N=(2\frac{131}{250})^{2},\quad L_{0}=\frac{\left(M_{0}\right)^{2}}{M_{1}},\quad L_{1}=L_{0}+\frac{(M_{1}-M_{0}\frac{M_{2}}{M_{1}})^{2}}{\frac{D}{M_{1}}}\\&M_{0}=\frac{17}{10}\land M_{1}=\frac{213}{10}\land M_{2}=\frac{31283}{60}\land M_{3}=\frac{1562571}{100}\land\\&0<D\land 6L_{0}=\frac{289}{355}\land N=\frac{17161}{15625}\land 6L_{1}=\frac{9214191666}{5488833845}\land\\&6L_{0}<N<6L_{1}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate.diagonal_rational_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The diagonal moment formula uses reference weights 1/1000, 131/250 and 19/40, with likelihoods 50, 0 and 2. In the displayed sum, choose denotes the binomial coefficient. The signed likelihood directions are 49, −1 and 1. The denominator comes from integrating the monomial of degree k against the weight 1 − w on the unit interval.

The scalar calculation uses the diagonal moment formula and the squared residual formula N for the equal-marginal product example. Exact evaluation places N strictly between six times the constant-trial value and six times the affine value.

**Theorem 1.4 (The cutoff tail from the forward skew kernel).**

$$\begin{aligned}&\forall \nu\in \mathcal{M}(\mathbb{R}), \delta\in \mathbb{R}\\&0<\delta\land \operatorname{ae}_{\nu}(0<u)\land \frac{1}{u}\in L^{1}(\nu)\land \int \frac{\delta^{2}}{u(u+\delta)^{2}}\,\mathrm{d}\nu(u)\le \log (1+\delta)\Rightarrow \\&\int_{0<u\le \delta} \frac{1}{u}\,\mathrm{d}\nu(u)\le 4\log (1+\delta)\le 4\delta\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate.cutoff_tail_le_of_forward_skew` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the positive measure ν, assume the forward skew integral at shift δ is at most log(1 + δ). The kernel is bounded above by the reciprocal on the positive half-line, so the finite inverse moment makes it integrable. On (0,δ], the factor δ²/(u + δ)² is at least one quarter. The cutoff indicator therefore gives the logarithmic estimate by integral comparison. The scalar bound log(1 + δ) ≤ δ gives the linear estimate.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate.affine_variational_gap`
- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate.cutoff_tail_le_of_forward_skew`
- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate.degree_one_certificate`
- Truth anchor: `D5/S3/Quantum/Recovery/DefectMoments/PetzDefectMomentCertificate.diagonal_rational_separation`
