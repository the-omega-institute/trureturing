# A single profile across the contact threshold

## Abstract

Uniform signed angular disagreement across moving contact

**Theorem 1.1 (Uniform weighted approximation of the disagreement volume).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchUniformProfile.uniform_contact_branch_profile`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchUniformProfile.uniform_contact_branch_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a radial root there is a contact curve W* with W*(0)=k that is C² at zero. For (t,w) near (0,k) with t>0, the Hessian infimum is attained. All attaining references share the same restored depth pair, and its upper depth equals 1 exactly when w≤W*(t). Let E be the signed disagreement event at the Hessian infimum plus s²t². Write κ=(w−W*(t))/s and a=HD/(H+D). The profile Φ(L) is 8Dk/G₀ times the integral of |v| over u−v≤max(0,L) and Hu²+Dv²+2a max(0,−L)(v−u)<1.

For every ε>0 there is δ>0 such that (1+max(0,−κ))|vol(E)/(ts³)−Φ(κ)|<ε whenever 0<t,s<δ and |w−k|<δ, for every attaining reference. The same δ works along paths whose relative offsets oscillate.

The two boundary sets of the integral have area zero. A fixed majorant gives continuity at finite offsets. The positive tail includes the entire ellipse. In the negative tail, the substitution v=u+z/ℓ gives ℓΦ(−ℓ)→2k/(G₀H). A contradicting sequence has an injective subsequence of scales and a subsequence of offsets converging in the extended real line. The optimizer boundary matches the contact curves of the three path limits. Extending the sampled scales to a path with that offset limit gives a contradiction in each of the three cases.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchUniformProfile.uniform_contact_branch_profile`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveLimit](ContactBranchActiveLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchFiniteLimit](ContactBranchFiniteLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchInactiveLimit](ContactBranchInactiveLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchJointLimit](ContactBranchJointLimit.md)
