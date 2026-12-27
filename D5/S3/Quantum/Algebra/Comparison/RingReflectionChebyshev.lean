/- GID: D5/S3/Quantum/Algebra/Comparison/RingReflectionChebyshev
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/Comparison/RingReflectionChebyshev
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Over any commutative ring, the ternary reflection recurrence of quaternions from two terms of norm one is equivalent to unit norms with the Chebyshev closed form and Chebyshev inner products. -/

module
prelude
public import OmegaMath.Harmonic.ChebyshevHecke.QuaternionReflection

/-! The recurrence `xₙ₊₂ = xₙ₊₁ x̄ₙ xₙ₊₁` for quaternions over an arbitrary commutative ring.

A commutative ring is given by its operations `r` and a congruence relation `r.eqv` that plays the
part of equality and up to which the laws hold. The rational numbers and the integers are examples.
The ring need not be ordered, and two need not be invertible. `T r c n` and `U r c n` are the values
at `c` of the Chebyshev polynomials of the first and of the second kind, and `V r c n` is `Uₙ₋₁(c)`,
with `U₋₁ = 0`. The term `combine r a x b y` is `a x - b y`.

The theorem applies a proof from `Omega.Chebyshev` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.Algebra.Comparison.RingReflectionChebyshev

open Omega Omega.Chebyshev

variable {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation}

/-- Let `x` be a sequence of quaternions and let `c = ⟨x₀, x₁⟩`. The first two terms have norm one
and `xₙ₊₂ = xₙ₊₁ x̄ₙ xₙ₊₁` holds for all `n` exactly when, for all `n`, `xₙ` has norm one,
`xₙ₊₁ = Uₙ(c) x₁ - Uₙ₋₁(c) x₀` and `⟨x₀, xₙ⟩ = Tₙ(c)`. -/
theorem reflection_iff_chebyshev (law : r.Laws) (x : Omega.Nat → RingQuaternion A) :
    let c := RingQuaternion.dot r (x Omega.Nat.zero) (x Omega.Nat.zero.succ)
    Omega.Iff
      (Omega.And (r.eqv (RingQuaternion.normSq r (x Omega.Nat.zero)) r.one)
        (Omega.And (r.eqv (RingQuaternion.normSq r (x Omega.Nat.zero.succ)) r.one)
          (∀ n : Omega.Nat,
            RingQuaternion.Equiv r (x n.succ.succ)
              (RingQuaternion.mul r
                (RingQuaternion.mul r (x n.succ) (RingQuaternion.conj r (x n))) (x n.succ)))))
      (∀ n : Omega.Nat,
        Omega.And (r.eqv (RingQuaternion.normSq r (x n)) r.one)
          (Omega.And
            (RingQuaternion.Equiv r (x n.succ)
              (RingQuaternion.combine r (U r c n) (x Omega.Nat.zero.succ) (V r c n)
                (x Omega.Nat.zero)))
            (r.eqv (RingQuaternion.dot r (x Omega.Nat.zero) (x n)) (T r c n)))) :=
  Omega.Chebyshev.reflection_iff_chebyshev law x

end D5.S3.Quantum.Algebra.Comparison.RingReflectionChebyshev
