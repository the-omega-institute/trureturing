# Physical wall reflection and endpoint asymptotics

## Abstract

Unique original-time reflection at the lower zero-eigenvalue wall and the endpoint limits of both germs.

**Definition 1.1 (Normalization by auxiliary speed).**

Lean statement: `D5/S3/Geometry/Nijenhuis/WallReflection.unitVelocity`

*Formalization.* `D5/S3/Geometry/Nijenhuis/WallReflection.unitVelocity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every speed function N on configuration–velocity pairs and vectors x and v in the real plane, unitVelocity(N,x,v) is v scaled by the real reciprocal of N(x,v). The definition uses total inversion.

**Definition 1.2 (Physical momentum, cusp and ray limits).**

Lean statement: `D5/S3/Geometry/Nijenhuis/WallReflection.WallProfile`

*Formalization.* `D5/S3/Geometry/Nijenhuis/WallReflection.WallProfile` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real polynomial c, real a,σ and phase curve η, all three conditions use the right-hand neighborhood filter of q = 0. Write η(q) = ((w(q),z(q)),(πw(q),πz(q))) and let y(q) be its lower ordered root.

The magnitude |πz(q)| tends to positive infinity, and (−y(q))³/q² tends to 9c(0)/(2a²).

For every N from pairs of real two-vectors to the reals, assume N(x,rv) = |r|N(x,v) for all real r and all x,v, N((−a,0),(1,−a)) > 0, and continuity of N at ((−a,0),σ(1,−a)). Then the unitVelocity of the configuration part of the original Hamiltonian field at η(q), using base (w(q),z(q)), tends to σ times unitVelocity(N,(−a,0),(1,−a)). The field is taken in increasing original Hamiltonian time.

**Theorem 1.3 (The two physical germs at an admissible simple wall state).**

Lean statement: `D5/S3/Geometry/Nijenhuis/WallReflection.simpleWallReflection`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/WallReflection.simpleWallReflection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real polynomial c and real E,J,a,p,P, suppose a > 0, c(0) > 0, P² = 8c(0) and p²/2+c(a)/a = aE−J. There exist a lifted phase curve γ, a radius b and an inverse S with PhysicalLift(c,E,J,a,p,P,γ,b,S). Use its normal coordinate u, clock T and open domains L = (−b,b), B = (T(−b),T(b)).

Eventually as nonzero physical t tends to zero, t ∈ B, S(t) ∈ L, S(t) > 0 iff t > 0, S(t) < 0 iff t < 0, u(S(t)) ≠ 0, and S′(t) = 1/u(S(t))². As nonzero lifted time τ tends to zero, T(τ)/τ³ tends to c(0)/(6a²).

For every real σ ∈ {1,−1}, the phase curve η(q) = Φ(γ(S(σq))) satisfies both OriginalSide(c,E,J,a,p,σ,η) and WallProfile(c,a,σ,η). Every phase curve ζ satisfying OriginalSide at the same parameters eventually equals η as q tends to zero from above and itself satisfies WallProfile(c,a,σ,ζ).

**Theorem 1.4 (Reflection at any ordered wall approach).**

Lean statement: `D5/S3/Geometry/Nijenhuis/WallReflection.originalWallReflection`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/WallReflection.originalWallReflection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev (2026). *Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry*. DOI: [10.48550/arXiv.2611.39065](https://doi.org/10.48550/arXiv.2611.39065). URL: <https://arxiv.org/abs/2611.39065v1>.

*Commentary.*

Take any real polynomial c with c(0) > 0, natural degree greater than two and positive leading coefficient, any real levels E,J, open convex set I of real times, phase curve η and σ ∈ {1,−1}. For every t ∈ I, assume z ≠ 0 and w²−4z > 0 at η(t), η′(t) is σ times the original Hamiltonian field at η(t), and H(η(t)) = E, F(η(t)) = J. The lower root y(t) of orderedRoots(η(t)) satisfies ApproachesZero(I,y).

There exist real T,a,p such that T is the least upper bound of I, a > 0 and p²/2+c(a)/a = aE−J. In the left-hand neighborhood filter of T, the upper root tends to a, the lower root tends to zero and the upper separated momentum tends to p. The incoming curve q ↦ η(T−q) satisfies OriginalSide and WallProfile at side −σ.

There exists an outgoing phase curve satisfying OriginalSide at the same c,E,J,a,p and at side σ, and satisfying WallProfile(c,a,σ,·). Every phase curve satisfying OriginalSide at those outgoing parameters eventually equals the outgoing curve as q tends to zero from above.

For every real P with P² = 8c(0), there exist γ,b,S with PhysicalLift(c,E,J,a,p,P,γ,b,S). Its clock, denoted C(τ) here, satisfies C(τ)/τ³ → c(0)/(6a²) as nonzero τ tends to zero. Eventually as q tends to zero from above, at t = −σq we have t ∈ (C(−b),C(b)), S(t) ∈ (−b,b), −σS(t) > 0, u(S(t)) ≠ 0, S′(t) = 1/u(S(t))² and incoming(q) = Φ(γ(S(t))). Eventually in the same right-hand filter, outgoing(q) = Φ(γ(S(σq))).

For the monic quintic in Problem 16, the degree and leading-coefficient conditions hold. The wall profile gives antipodal velocity limits for any smooth positive-definite auxiliary metric and excludes a continuous finite original phase limit. The matched tangential covector is −p dw, including p = 0 and multiple separation roots. The line of the ray is the image of the separated transverse axis and is normal for the Hamiltonian kinetic metric. The local result concerns the strictly ordered invertible approach to the lower root.

**Definition 1.5 (Change of signed square-root sheet).**

Lean statement: `D5/S3/Geometry/Nijenhuis/WallReflection.flipSheet`

*Formalization.* `D5/S3/Geometry/Nijenhuis/WallReflection.flipSheet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The real continuous linear map on phase space sends ((x,u),(p,P)) to ((x,−u),(p,−P)).

**Theorem 1.6 (Compatibility of opposite signed lifts).**

Lean statement: `D5/S3/Geometry/Nijenhuis/WallReflection.signed_lifts_compatible`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/WallReflection.signed_lifts_compatible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every c,E,J,a,p,P,b₁,b₂, lifted curves γ₁,γ₂ and inverse clocks S₁,S₂, assume a > 0 and PhysicalLift for (P,γ₁,b₁,S₁) and (−P,γ₂,b₂,S₂) at the common c,E,J,a,p. Then γ₂ = flipSheet ∘ γ₁ eventually in the two-sided neighborhood of zero. The integral clocks of γ₂ and γ₁, their inverses S₂ and S₁, and the original phase curves Φ ∘ γ₂ ∘ S₂ and Φ ∘ γ₁ ∘ S₁ agree eventually in their respective two-sided neighborhoods of zero. These are ordinary neighborhoods, which include zero.

## References

- Truth anchor: `D5/S3/Geometry/Nijenhuis/WallReflection.WallProfile`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/WallReflection.flipSheet`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/WallReflection.originalWallReflection`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/WallReflection.signed_lifts_compatible`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/WallReflection.simpleWallReflection`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/WallReflection.unitVelocity`
- Dependency: [D5/S3/Geometry/Nijenhuis/OrderedEndpoint](OrderedEndpoint.md)
