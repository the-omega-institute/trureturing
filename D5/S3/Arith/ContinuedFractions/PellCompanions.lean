/- GID: D5/S3/Arith/ContinuedFractions/PellCompanions
   generality: G
   mirror-B: D5/B/S3/Arith/ContinuedFractions/PellCompanions
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Pell numbers, their companions, the convergents of [1; 2, …, 2], and determinants. -/

module
prelude
public import OmegaMath.Arithmetic.ContinuedFraction.Pell

/-! The Pell numbers `P` with `P(0) = 0, P(1) = 1` and their companions `Q` with
`Q(0) = Q(1) = 1`, both satisfying `X(n+2) = 2 X(n+1) + X(n)`.

`linearRecurrence a x y` starts with `x, y` and satisfies `X(n+2) = a X(n+1) + X(n)`, and
`alternatingSign n` is the integer `(-1)^n`. The theorems apply proofs from
`Omega.Arithmetic.ContinuedFraction` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Arith.ContinuedFractions.PellCompanions

open Omega Omega.Arithmetic Omega.Arithmetic.ContinuedFraction

/-- One step of the Pell pair is `P(n+1) = P(n) + Q(n)` and `Q(n+1) = 2 P(n) + Q(n)`, and `P(n)` and
`Q(n)` are coprime. -/
theorem companion_step (n : Omega.Nat) :
    Omega.And (Omega.Eq (pell n.succ) ((pell n).add (companionPell n)))
      (Omega.And
        (Omega.Eq (companionPell n.succ) ((Omega.Nat.one.succ.mul (pell n)).add (companionPell n)))
        (Omega.Eq (Omega.Arithmetic.gcd (pell n) (companionPell n)) Omega.Nat.one)) :=
  Omega.And.intro (pell_companion_step n).left
    (Omega.And.intro (pell_companion_step n).right (pell_companion_coprime n))

/-- Let `p(0) = q(0) = 1`, `p(k+1) = p(k) + 2 q(k)` and `q(k+1) = p(k) + q(k)`. Then
`p(k) = Q(k+1)`, `q(k) = P(k+1)`, and `p(k) / q(k)` is the convergent of the continued fraction
`[1; 2, …, 2]` with `k` twos. -/
theorem one_plus_root_two_powers {p q : Omega.Nat → Omega.Nat}
    (p0 : Omega.Eq (p Omega.Nat.zero) Omega.Nat.one)
    (q0 : Omega.Eq (q Omega.Nat.zero) Omega.Nat.one)
    (hp : ∀ k : Omega.Nat, Omega.Eq (p k.succ) ((p k).add (Omega.Nat.one.succ.mul (q k))))
    (hq : ∀ k : Omega.Nat, Omega.Eq (q k.succ) ((p k).add (q k))) (k : Omega.Nat) :
    Omega.And
      (Omega.And (Omega.Eq (p k) (companionPell k.succ)) (Omega.Eq (q k) (pell k.succ)))
      (Omega.Eq
        (convergentPair (NatList.cons Omega.Nat.one
          (constantCoefficients Omega.Nat.one.succ k))).current
        ⟨p k, q k⟩) :=
  Omega.And.intro (pell_machine_eq p q p0 q0 hp hq k) (convergentPair_one_twos_eq p q p0 q0 hp hq k)

/-- For every natural coefficient `a`, the sequence with `U(0) = 0`, `U(1) = 1` and
`U(n+2) = a U(n+1) + U(n)` satisfies `U(n+2) U(n) - U(n+1)² = (-1)^(n+1)`. The Pell numbers are the
case `a = 2`. -/
theorem recurrence_determinant (a n : Omega.Nat) :
    let U := linearRecurrence a Omega.Nat.zero Omega.Nat.one
    Omega.Eq (((Omega.Int.ofNat (U n.succ.succ)).mul (Omega.Int.ofNat (U n))).sub
      ((Omega.Int.ofNat (U n.succ)).mul (Omega.Int.ofNat (U n.succ)))) (alternatingSign n.succ) :=
  linearRecurrence_determinant a n

/-- Neighbouring ratios `Q / P` have the cross determinant
`Q(n+1) P(n) - Q(n) P(n+1) = (-1)^(n+1)`, and `Q(n)² - 2 P(n)² = (-1)^n`. -/
theorem companion_determinants (n : Omega.Nat) :
    Omega.And
      (Omega.Eq (((Omega.Int.ofNat (companionPell n.succ)).mul (Omega.Int.ofNat (pell n))).sub
        ((Omega.Int.ofNat (companionPell n)).mul (Omega.Int.ofNat (pell n.succ))))
        (alternatingSign n.succ))
      (Omega.Eq
        (((Omega.Int.ofNat (companionPell n)).mul (Omega.Int.ofNat (companionPell n))).sub
          ((Omega.Int.ofNat Omega.Nat.one.succ).mul
            ((Omega.Int.ofNat (pell n)).mul (Omega.Int.ofNat (pell n)))))
        (alternatingSign n)) :=
  Omega.And.intro (pell_companion_cross_determinant n) (companionPell_norm n)

end D5.S3.Arith.ContinuedFractions.PellCompanions
