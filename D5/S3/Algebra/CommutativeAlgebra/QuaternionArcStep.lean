/- GID: D5/S3/Algebra/CommutativeAlgebra/QuaternionArcStep
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/QuaternionArcStep
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Modulo the cube of the increment, the second-order arc step of a quaternion along a pure direction has norm one exactly when its start has norm one, and it is the only solution of the Cayley equation with half the direction. -/

module
prelude
public import OmegaMath.Calculus.ArcMicrostep

/-! The arc step `x₀ (1 + ηv - ½η²|v|²)` of quaternions with second-order jets as coordinates.

A commutative ring is given by its operations `r` and a congruence relation `r.eqv` that plays the
part of equality and up to which the laws hold. A `JetQuaternion` has four coordinates of the form
`a₀ + a₁η + a₂η²` with `η³ = 0`, so all equations below hold modulo `η³`. `arc r half v` is
`1 + ηv - ½η²|v|²`, `line r k v` is `1 + kηv`, and `lift r x₀` is `x₀` without higher coefficients.
The ring must contain one half, and the rational numbers are an example.

The theorems apply proofs from `Omega.Calculus.ArcMicrostep` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.CommutativeAlgebra.QuaternionArcStep

open Omega Omega.Calculus.ArcMicrostep

variable {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation}

/-- For a pure direction `v`, the point `x = x₀ (1 + ηv - ½η²|v|²)` satisfies `x x̄ = 1` modulo `η³`
exactly when `x₀` has norm one. -/
theorem arc_step_norm_one_iff (law : r.Laws) {half : A}
    (one_half : r.eqv (r.add half half) r.one) (x₀ : RingQuaternion A) {v : RingQuaternion A}
    (pure : RingQuaternion.Pure r v) :
    Omega.Iff
      (Equivalent r
        (mul r (mul r (lift r x₀) (arc r half v))
          (RingQuaternion.conj (RingJet2.ring r) (mul r (lift r x₀) (arc r half v))))
        (one r))
      (r.eqv (RingQuaternion.normSq r x₀) r.one) :=
  arc_step_unit_iff law one_half x₀ pure

/-- For a pure direction `v`, a jet quaternion `q` solves `q (1 - ½ηv) = 1 + ½ηv` modulo `η³`
exactly when `q = 1 + ηv - ½η²|v|²`. This `q` also solves `(1 - ½ηv) q = 1 + ½ηv`, and `1 - ½ηv` has
a two-sided inverse. -/
theorem arc_step_cayley_iff (law : r.Laws) {half : A}
    (one_half : r.eqv (r.add half half) r.one) {v : RingQuaternion A}
    (pure : RingQuaternion.Pure r v) :
    Omega.And
      (∀ q : JetQuaternion A,
        Omega.Iff (Equivalent r (mul r q (line r (r.neg half) v)) (line r half v))
          (Equivalent r q (arc r half v)))
      (Omega.And
        (Equivalent r (mul r (line r (r.neg half) v) (arc r half v)) (line r half v))
        (Omega.Exists (fun s : JetQuaternion A =>
          Omega.And (Equivalent r (mul r (line r (r.neg half) v) s) (one r))
            (Equivalent r (mul r s (line r (r.neg half) v)) (one r))))) :=
  Omega.And.intro (arc_unique law one_half pure)
    (Omega.And.intro (arc_cayley law one_half pure).right (line_inverse law half v))

end D5.S3.Algebra.CommutativeAlgebra.QuaternionArcStep
