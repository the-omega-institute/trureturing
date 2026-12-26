/- GID: D5/S3/Arith/CyclotomicFields/WildCompanionTrace
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/WildCompanionTrace
   mirror-E: none(waiver:wild-golden-companion-generator-transport)
   anchors: []
   utility: none
   digest: Root-free split prime companion transport across powers of the golden unit. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

namespace CompanionTrace

/-- Power sums of the two roots of X²-aX+b, without choosing roots. -/
def trace {R : Type*} [Ring R] (a b : R) : ℕ → R
  | 0 => 2
  | 1 => a
  | k+2 => a * trace a b (k+1) - b * trace a b k

private theorem trace_eq {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    trace (x+y) (x*y) k = x^k + y^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [trace]; ring
  | one => simp [trace]
  | more k ih₀ ih₁ =>
    rw [trace, ih₁, ih₀]
    simp only [pow_succ]
    ring

/-- This congruence reads off a local principal-unit digit without discarding the
ramified-place root at high precision. -/
private theorem trace_norm_factor {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    trace (x+y) (x*y) k - 1 - (x*y)^k = (x^k-1)*(1-y^k) := by
  rw [trace_eq, mul_pow]
  ring

private theorem exact_trace_test {R : Type*} [CommRing R] (x y : R) (k : ℕ)
    (hy : IsUnit (1-y^k)) :
    trace (x+y) (x*y) k = 1+(x*y)^k ↔ x^k = 1 := by
  constructor
  · intro h
    have hh := trace_norm_factor x y k
    rw [h] at hh
    have hprod : (x^k-1)*(1-y^k) = 0 := by linear_combination -hh
    rcases hy with ⟨u,hu⟩
    rw [← hu] at hprod
    have hzero := congrArg (· * (↑(u⁻¹) : R)) hprod
    rw [mul_assoc, Units.mul_inv, mul_one, zero_mul] at hzero
    exact sub_eq_zero.mp hzero
  · intro hx
    have hh := trace_norm_factor x y k
    rw [hx, sub_self, zero_mul] at hh
    linear_combination hh

private theorem trace_test_nilpotent {R : Type*} [CommRing R] (x y : R) (k : ℕ)
    (hy : IsNilpotent (y^k)) :
    trace (x+y) (x*y) k = 1+(x*y)^k ↔ x^k = 1 :=
  exact_trace_test x y k (IsNilpotent.isUnit_one_sub hy)

private theorem cancel_one_square {R : Type*} [CommRing R] (x : R)
    (hnil : IsNilpotent (x-1)) (h2 : IsUnit (2:R)) :
    x*x=1 ↔ x=1 := by
  have hu : IsUnit (x+1) := by
    rw [show x + 1 = 2 + (x-1) by ring]
    exact hnil.isUnit_add_left_of_commute h2 (Commute.all _ _)
  constructor
  · intro hx
    obtain ⟨u,hu⟩ := hu
    have hzero : (x-1)*(x+1)=0 := by linear_combination hx
    rw [← hu] at hzero
    have hh := congrArg (fun y : R => y*(↑(u⁻¹) : R)) hzero
    rw [mul_assoc, Units.mul_inv, mul_one, zero_mul] at hh
    exact sub_eq_zero.mp hh
  · intro hx
    simp [hx]

private theorem p_multiple_nilpotent (p d : ℕ) (z : ZMod (p^d)) :
    IsNilpotent ((p : ZMod (p^d))*z) := by
  refine ⟨d,?_⟩
  rw [mul_pow,← Nat.cast_pow,ZMod.natCast_self,zero_mul]

private theorem companion_square_unchanged {R : Type*} [CommRing R]
    (x a b : R) (k m : ℕ) (hk : Even k)
    (hprod : a*b = -1) (hgold : a^k=b^k) :
    (x*b^m)^k*(x*b^m)^k=x^k*x^k := by
  have h₁ : b^k*b^k=1 := by
    conv_lhs => congr; rw [← hgold]
    rw [← mul_pow,hprod,hk.neg_pow]
    simp
  have h₂ : (b^k)^m*(b^k)^m=1 := by rw [← mul_pow,h₁,one_pow]
  rw [mul_pow,← pow_mul,Nat.mul_comm m k,pow_mul]
  calc
    _ = x^k*x^k*((b^k)^m*(b^k)^m) := by ring
    _ = _ := by rw [h₂,mul_one]

/-- In every literal odd-prime-power residue ring, on the golden congruence,
    the doubled Artin readout is independent of any nonnegative power of a
    norm-minus-one golden generator. The undoubled readout is independent
    whenever both powered companions are principal units. -/
theorem generator_invariant_trace (p d k m : ℕ) (hp : p.Prime) (hd : 0<d)
    (hp2 : ¬ p ∣ 2) (hke : Even k) (hk : k ≠ 0)
    (x z a b : ZMod (p^d)) (hprod : a*b = -1) (hgold : a^k=b^k) :
    let y := (p : ZMod (p^d))*z
    let X := x*b^m
    let Y := y*a^m
    (trace (x+y) (x*y) (2*k) = 1+(x*y)^(2*k) ↔
      trace (X+Y) (X*Y) (2*k) = 1+(X*Y)^(2*k)) ∧
    ((∃ u, x^k-1 = (p : ZMod (p^d))*u) →
     (∃ u, X^k-1 = (p : ZMod (p^d))*u) →
      (trace (x+y) (x*y) k = 1+(x*y)^k ↔
        trace (X+Y) (X*Y) k = 1+(X*Y)^k)) := by
  dsimp only
  let y := (p : ZMod (p^d))*z
  let X := x*b^m
  let Y := y*a^m
  change (_ ↔ trace (X+Y) (X*Y) (2*k) = 1+(X*Y)^(2*k)) ∧ (_ → _ → (_ ↔ _))
  have yn : IsNilpotent y := p_multiple_nilpotent p d z
  have Yn : IsNilpotent Y := by
    have e : Y = (p : ZMod (p^d))*(z*a^m) := by dsimp [Y,y]; ring
    rw [e]
    exact p_multiple_nilpotent p d _
  have hs : X^k*X^k=x^k*x^k := companion_square_unchanged x a b k m hke hprod hgold
  constructor
  · rw [trace_test_nilpotent _ _ _ (yn.pow_of_pos (by omega)),trace_test_nilpotent _ _ _ (Yn.pow_of_pos (by omega))]
    rw [show (2*k) = k+k by omega, pow_add, pow_add,hs]
  · rintro ⟨u,hu⟩ ⟨v,hv⟩
    have h2 : IsUnit (2 : ZMod (p^d)) := by
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hd).mpr hp2
    have ux : IsNilpotent (x^k-1) := by rw [hu]; exact p_multiple_nilpotent p d _
    have uX : IsNilpotent (X^k-1) := by rw [hv]; exact p_multiple_nilpotent p d _
    rw [trace_test_nilpotent _ _ _ (yn.pow_of_pos (by omega)),trace_test_nilpotent _ _ _ (Yn.pow_of_pos (by omega)),
        ← cancel_one_square _ ux h2,← cancel_one_square _ uX h2,hs]

end CompanionTrace
