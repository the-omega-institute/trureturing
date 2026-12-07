# Strict order of the third lag for nested calibrations

## Abstract

When two retention models fit the same normalized first and second lag, which observation distinguishes their calibrations?

A calibration assigns mass a to an upper node r and mass m−a to a lower node s, where r≥s≥0. Write Mₖ=arᵏ+(m−a)sᵏ. A normalized fit at J has M₁=1 and M₂=J. Given a,m,J, put z=√((mJ−1)/(a(m−a))) and choose r=(1+(m−a)z)/m and s=(1−az)/m. For a covariance Cₖ=aρᵏ+(m−a)(ρη)ᵏ with C₁>0, the normalized nodes are r=ρ/C₁ and s=ρη/C₁. Thus J=C₂/C₁² and M₃=C₃/C₁³. For a physical retention model assume 0<ρ≤1 and 0≤η≤1. Conversely, the normalized fit gives ρ=C₁r and η=s/r, with r>0. At fixed C₁>0 check C₁r≤1 for both fits before comparing their raw covariances. For equal C₁ and C₂ their positive raw third-lag difference is C₁³ times the normalized difference. It tends to zero as C₁ tends to zero at fixed masses and J.

**Theorem 1.1 (Strict separation on the closed second-moment interval).**

$$\begin{aligned}&0<a_1<a_2<m_2<m_1,\\&\frac{1}{m_2}\le J\le\frac{1}{a_2}\\&\Rightarrow M_{3,2}<M_{3,1}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/NestedThirdLag.nested_third_lag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Index 1 denotes the outer calibration and 2 the inner calibration. The displayed range gives a normalized fit for each using the explicit nodes above. The strict inequality holds both for these selected fits and for every pair of nonnegative, ordered node pairs having the prescribed first and second moments. At the lower endpoint the inner nodes coincide. At the upper endpoint the lower inner node is zero.

Let r,s be the outer nodes and R,S the inner nodes. Weighted means give s≤1/m₁<1/m₂≤R. Expanding the second moments about s gives a₁(r−s)²=a₂(R−s)²+(m₂−a₂)(S−s)²+(m₁−m₂)s². Since a₁<a₂ and R>s, this forces r>R.

The cubic P(x)=(x−s)²(x−R) vanishes at the outer lower node and the inner upper node. It is positive at r and nonpositive at S. Its quadratic and linear terms cancel between the two fits. Recovering the third moments adds (m₁−m₂)s²R, which is nonnegative. The same argument applies at both endpoints.

The six-prime route experiment compares four calibrations using these normalized lagged covariances. The measured interval nesting, numerical margins and sample requirements are recorded in the book experiment. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7337491192

## References

- Truth anchor: `D5/S3/Observer/Conditioning/NestedThirdLag.nested_third_lag`
