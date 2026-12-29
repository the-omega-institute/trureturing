/- GID: D5/S3/Algebra/ChebyshevOddFactors
   generality: G
   mirror-B: D5/B/S3/Algebra/ChebyshevOddFactors
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Over every commutative ring, an odd Chebyshev polynomial plus or minus one is a linear factor times a square. -/

module
prelude
public import OmegaMath.Harmonic.ChebyshevHecke.OddFactors

/-! Square factors of the Chebyshev polynomials of odd degree.

The theorems apply proofs from `Omega.Chebyshev` of OmegaMath. The ring laws hold up to a congruence
relation. `T r x n` is the value at `x` of the polynomial of the first kind of degree `n`. `V r x n`
lists the values of the second kind shifted by one: `V 0 = 0` and `V (m + 1) = U m`.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.ChebyshevOddFactors

open Omega.Chebyshev (T V)

/-- `T₂ₘ₊₁(x) + 1 = (x + 1) (Uₘ(x) - Uₘ₋₁(x))²` and `T₂ₘ₊₁(x) - 1 = (x - 1) (Uₘ(x) + Uₘ₋₁(x))²`,
with `U₋₁ = 0`. -/
theorem odd_square_factors {A : Type} {relation : A → A → Prop} (r : Omega.CommRingOps A relation)
    (law : r.Laws) (x : A) (m : Omega.Nat) :
    Omega.And
      (r.eqv (r.add (T r x (m.add m.succ)) r.one)
        (r.mul (r.add x r.one) (r.square (r.sub (V r x m.succ) (V r x m)))))
      (r.eqv (r.sub (T r x (m.add m.succ)) r.one)
        (r.mul (r.sub x r.one) (r.square (r.add (V r x m.succ) (V r x m))))) :=
  ⟨Omega.Chebyshev.T_odd_add_one r law x m, Omega.Chebyshev.T_odd_sub_one r law x m⟩

/-- `T₅(x) + 1 = (x + 1) (4 x² - 2 x - 1)²` and `T₅(x) - 1 = (x - 1) (4 x² + 2 x - 1)²`. This is the
case `m = 2` with the values of the second kind written out. -/
theorem fifth_square_factors {A : Type} {relation : A → A → Prop}
    (r : Omega.CommRingOps A relation) (law : r.Laws) (x : A) :
    Omega.And
      (r.eqv (r.add (T r x Omega.Nat.zero.succ.succ.succ.succ.succ) r.one)
        (r.mul (r.add x r.one)
          (r.square
            (r.sub (r.sub (r.mul (r.square r.two) (r.square x)) (r.mul r.two x)) r.one))))
      (r.eqv (r.sub (T r x Omega.Nat.zero.succ.succ.succ.succ.succ) r.one)
        (r.mul (r.sub x r.one)
          (r.square
            (r.sub (r.add (r.mul (r.square r.two) (r.square x)) (r.mul r.two x)) r.one)))) :=
  ⟨Omega.Chebyshev.T_five_add_one r law x, Omega.Chebyshev.T_five_sub_one r law x⟩

end D5.S3.Algebra.ChebyshevOddFactors
