import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace NativeHopfRigidity
open Quaternion
local notation "Q" => Quaternion ℝ
variable {p q v w z : Q}

noncomputable def H (q v : Q) := q * v * star q

theorem single (hp : normSq p = 1) (hq : normSq q = 1) :
    H p v = H q v ↔ (star p * q) * v = v * (star p * q) := by
  have l : star p * p = 1 := by rw [star_mul_self,hp,coe_one]
  have r : star q * q = 1 := by rw [star_mul_self,hq,coe_one]
  have a : p * star p = 1 := by rw [self_mul_star,hp,coe_one]
  have b : q * star q = 1 := by rw [self_mul_star,hq,coe_one]
  constructor
  · intro h
    have e := congrArg (fun x => star p * x * q) h.symm
    simp only [H, ← mul_assoc,l,one_mul] at e
    simpa only [mul_assoc,r,mul_one] using e
  · intro h
    have e := congrArg (fun x => p * x * star q) h.symm
    simp only [← mul_assoc,a,one_mul] at e
    simpa only [H,mul_assoc,b,mul_one] using e

theorem central (hv : star v = -v) (hvw : v*w ≠ w*v)
    (hz : z*v = v*z) (hw : z*w = w*z) : star z = z := by
  have aux (x : Q) (hx : z*x = x*z) : (z-star z)*x = x*(z-star z) := by
    rw [star_eq_two_re_sub, sub_mul, sub_mul, mul_sub, mul_sub, coe_commutes, hx]
  let t := z-star z
  have ht : star (t*v) = t*v := by
    unfold t
    rw [star_mul,hv,star_sub,star_star,← neg_sub z (star z),neg_mul_neg,aux v hz]
  have real := Quaternion.star_eq_self.mp ht
  by_contra ne
  have tn : t ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  apply hvw
  apply mul_left_cancel₀ tn
  calc
    t * (v*w) = t*v*w := (mul_assoc ..).symm
    _ = w*(t*v) := by rw [real,coe_commutes]
    _ = t*(w*v) := by rw [← mul_assoc,← aux w hw,mul_assoc]

theorem pair (hp : normSq p = 1) (hq : normSq q = 1)
    (hv : star v = -v) (hvw : v*w ≠ w*v) :
    (H p v = H q v ∧ H p w = H q w) ↔ q = p ∨ q = -p := by
  constructor
  · rintro ⟨h,k⟩
    have e := central hv hvw ((single hp hq).mp h) ((single hp hq).mp k)
    have n : normSq (star p * q) = 1 := by rw [map_mul,normSq_star,hp,hq,mul_one]
    have u : (star p * q)^2 = 1 := by
      have m := star_mul_self (star p * q)
      rw [e,n,coe_one] at m
      exact (sq _).trans m
    have a : p * star p = 1 := by rw [self_mul_star,hp,coe_one]
    have f : q = p * (star p * q) := by rw [← mul_assoc,a,one_mul]
    rcases sq_eq_one_iff.mp u with h1|h1
    · left
      simpa only [h1,mul_one] using f
    · right
      simpa only [h1,mul_neg,mul_one] using f
  · rintro (rfl|rfl) <;> simp [H]

theorem criterion (hv : star v = -v) (hn : normSq v = 1) :
    (∀ p q : Q, normSq p = 1 → normSq q = 1 →
      H p v = H q v → H p w = H q w → q = p ∨ q = -p) ↔ v*w ≠ w*v := by
  constructor
  · intro inj comm
    have one : normSq (1 : Q) = 1 := map_one _
    have eqv : H 1 v = H v v := (single one hn).mpr (by simp)
    have eqw : H 1 w = H v w := (single one hn).mpr (by simpa using comm)
    have hr := congrArg (fun x : Q => x.re) hv
    rcases inj 1 v one hn eqv eqw with h|h <;> simp [h] at hr <;> norm_num at hr
  · intro h p q hp hq a b
    exact (pair hp hq hv h).mp ⟨a,b⟩

#print axioms criterion
#print axioms single
#print axioms central
#print axioms pair
end NativeHopfRigidity
