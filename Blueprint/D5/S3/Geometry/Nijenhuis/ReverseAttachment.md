# Reverse attachment at a simple zero-eigenvalue wall

## Abstract

The companion chart, signed lift and uniqueness of the original germs in physical time.

**Definition 1.1 (Projection to companion phase space).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.Φ`

*Formalization.* `D5/S3/Geometry/Nijenhuis/ReverseAttachment.Φ` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The defining equation is Φ = companionPhase ∘ foldPhase. The map takes a lifted phase ((x,u),(p,P)) to the original phase. First set y = −u² and r = P/(−2u). Then set (w,z) = (−x−y,xy) and (πw,πz) = ((yr−xp)/(x−y),(r−p)/(x−y)). The defining map is total in Lean, with the real field's total division.

**Definition 1.2 (Ordered root and covector coordinates).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.orderedRoots`

*Formalization.* `D5/S3/Geometry/Nijenhuis/ReverseAttachment.orderedRoots` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every original phase s = ((w,z),(πw,πz)), put d = √(w²−4z), x = (−w+d)/2 and y = (−w−d)/2. The map returns ((x,y),(−πw+yπz,−πw+xπz)). It is defined on the whole phase space.

**Definition 1.3 (Canonical lifted vector field).**

$$liftedField c E = hamiltonianField (liftedHamiltonian c E)$$

*Formalization.* `D5/S3/Geometry/Nijenhuis/ReverseAttachment.liftedField` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every real polynomial c and real level E, this is a map from lifted phase space to itself.

**Theorem 1.4 (Recovery of the original phase from the ordered chart).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.roots_chart`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.roots_chart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every phase s = ((w,z),(πw,πz)) with w²−4z > 0, write ((x,y),(p,r)) = orderedRoots(s). Then y < x, −x−y = w, xy = z, and companionPhase(orderedRoots(s)) = s as a full cotangent phase.

**Theorem 1.5 (Recovery of the separated phase).**

$$y < x \longrightarrow orderedRoots(companionPhase(s)) = s$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.roots_companion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every separated phase s = ((x,y),(p,r)) with y < x this equality holds, including both covector coordinates.

**Theorem 1.6 (Continuous differentiability of the lifted field).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.liftedField_smooth`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.liftedField_smooth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real polynomial c, real E and lifted phase s = ((x,u),(p,P)) with x > 0, the full field liftedField(c,E) is C¹ at s.

**Definition 1.7 (Original one-sided Hamiltonian germ).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.OriginalSide`

*Formalization.* `D5/S3/Geometry/Nijenhuis/ReverseAttachment.OriginalSide` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For c a real polynomial, E,J,a,p,σ real and η a real-time phase curve, write η(q) = ((w(q),z(q)),(πw(q),πz(q))). OriginalSide(c,E,J,a,p,σ,η) means that eventually as q → 0 from above, z(q) ≠ 0, η has derivative σ times the original Hamiltonian field at η(q), and H(η(q)) = E and F(η(q)) = J. In the same right-hand filter, ((w(q),z(q)),πw(q)) tends to ((−a,0),−p).

**Theorem 1.8 (Uniqueness in original physical time).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.originalSide_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.originalSide_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every c,E,J,a,p,σ and phase curves η₁,η₂, assume a > 0, c(0) > 0, σ² = 1 and OriginalSide(c,E,J,a,p,σ,ηᵢ) for i = 1,2. Then η₁(q) = η₂(q) eventually as q → 0 from above. The regular equation in the signed-root coordinate includes the outward time as a dependent variable.

**Theorem 1.9 (The outward parameter and punctured physical time).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.outward_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.outward_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real σ ≠ 0, the map q ↦ σq sends the right-hand neighborhood filter of 0 to the punctured neighborhood filter of 0 in the sense of Tendsto.

**Definition 1.10 (Signed lifted solution and inverse physical clock).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.PhysicalLift`

*Formalization.* `D5/S3/Geometry/Nijenhuis/ReverseAttachment.PhysicalLift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real polynomial c, real E,J,a,p,P,b, lifted phase curve γ and real map S, write γ(τ) = ((x(τ),u(τ)),(p(τ),P(τ))). Let T(τ) = ∫₀^τ u(v)² dv, L = (−b,b), B = (T(−b),T(b)) and η = Φ ∘ γ ∘ S.

The wall fields require γ(0) = ((a,0),(p,P)), u′(0) = −P/(4a), −P/(4a) ≠ 0, b > 0 and T(−b) < 0 < T(b). The clock is strictly increasing on [−b,b]. At every τ ∈ L, T′(τ) = u(τ)², γ′(τ) = liftedField(c,E)(γ(τ)), x(τ) > 0, the lifted Hamiltonian is zero, and the lifted integral at (x(τ),p(τ)) is J.

The inverse satisfies S(0) = 0, is continuous on B and maps B into L. For every t ∈ B, T(S(t)) = t, and for every τ ∈ L, S(T(τ)) = τ. For every nonzero t ∈ B the phase η has derivative equal to the original Hamiltonian field at η(t) and satisfies H(η(t)) = E and F(η(t)) = J.

As t → 0 in the punctured two-sided filter, the original base and tangential momentum tend jointly to ((−a,0),−p), and u(S(t))πz(η(t)) tends to −P/(2a).

**Theorem 1.11 (Both original germs through one signed lift).**

Lean statement: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.reverse_attachment`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.reverse_attachment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every c,E,J,a,p,P with a > 0, c(0) > 0, P² = 8c(0) and p²/2+c(a)/a = aE−J, there exist γ,b,S satisfying PhysicalLift(c,E,J,a,p,P,γ,b,S). Use the associated u,T,L,B of that predicate.

Eventually as nonzero t tends to zero, t ∈ B, S(t) ∈ L, S(t) > 0 iff t > 0, S(t) < 0 iff t < 0, u(S(t)) ≠ 0, and S′(t) = 1/u(S(t))².

For every real σ with σ² = 1, the curve η(q) = Φ(γ(S(σq))) satisfies OriginalSide(c,E,J,a,p,σ,η). For every phase curve ζ satisfying OriginalSide with those same parameters, ζ(q) = η(q) eventually as q → 0 from above.

**Theorem 1.12 (Necessity of the wall energy equation).**

$$\frac{p^{2}}{2} + \frac{c(a)}{a} = a E - J$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/ReverseAttachment.originalSide_wall_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every c,E,J,a,p,σ and phase curve η, the displayed equality holds under a > 0, c(0) > 0 and OriginalSide(c,E,J,a,p,σ,η). This implication allows p = 0 and does not impose σ² = 1.

## References

- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.OriginalSide`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.PhysicalLift`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.liftedField`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.liftedField_smooth`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.orderedRoots`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.originalSide_unique`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.originalSide_wall_energy`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.outward_tendsto`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.reverse_attachment`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.roots_chart`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.roots_companion`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/ReverseAttachment.Φ`
- Dependency: [D5/S3/Geometry/Nijenhuis/SimpleWallRegularization](SimpleWallRegularization.md)
