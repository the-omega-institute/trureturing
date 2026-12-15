import NativeInitialClass
import Mathlib.NumberTheory.Real.Irrational

namespace NativeWords.Hex

theorem no_third (x : ℚ) (h : 3*x^2 = 1) : False := by
  have hi : Irrational (Real.sqrt 3) := by
    simpa using (show Nat.Prime 3 by decide).irrational_sqrt
  apply hi.ne_rat |3*x|
  push_cast
  have ha : 3*(x:ℝ)^2 = 1 := by exact_mod_cast h
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  nlinarith

theorem three_class (w x y z : ℚ) (hn : w^2+x^2+y^2+z^2 = 1) :
    (agrees ⟨w,x,y,z⟩ 3 ∧ agrees ⟨w,x,y,z⟩ 5 ∧ agrees ⟨w,x,y,z⟩ 7) ↔
    (∀ g, agrees ⟨w,x,y,z⟩ g) := by
  refine ⟨?_,fun h => ⟨h 3,h 5,h 7⟩⟩
  simp only [criterion]
  rintro ⟨a,b,c⟩
  norm_num [reverseGate,step,spin,sign,Fin.val_ofNat] at a b c
  ring_nf at a b c
  have hxy : x^2 = y^2 := by linarith
  have hxz : x^2 = z^2 := by linarith
  have hd : w*(x+y+z) = 0 := by linarith
  have hw : w ≠ 0 := by
    intro e
    exact no_third x (by nlinarith)
  have hs := (mul_eq_zero.mp hd).resolve_left hw
  have hx : x = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with h|h <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxz with j|j <;> linarith
  have hy : y = 0 := by nlinarith
  have hz : z = 0 := by nlinarith
  intro g
  apply (criterion _ _).mp
  apply axes_pass
  subst x y z
  rcases sq_eq_one_iff.mp (show w^2 = 1 by simpa using hn) with rfl|rfl <;>
    simp [axial, Quaternion.ext_iff]

noncomputable section

def realSpin (a : ℕ) : Quaternion ℝ :=
  ⟨1/2, (sign a 4 : ℝ)/2, (sign a 2 : ℝ)/2, (sign a 1 : ℝ)/2⟩

def scalarTest (q : Quaternion ℝ) (g : Fin 64) :=
  let a := realSpin (g.val / 8)
  let b := realSpin (g.val % 8)
  (a * q * star b).re^2 = (star a * q * b).re^2

theorem real_four (w x y z : ℝ) :
    (scalarTest ⟨w,x,y,z⟩ 1 ∧ scalarTest ⟨w,x,y,z⟩ 3 ∧
      scalarTest ⟨w,x,y,z⟩ 5 ∧ scalarTest ⟨w,x,y,z⟩ 19) ↔
      ∀ g, scalarTest ⟨w,x,y,z⟩ g := by
  refine ⟨?_,fun h => ⟨h 1,h 3,h 5,h 19⟩⟩
  rintro ⟨a,b,c,d⟩
  norm_num [scalarTest,realSpin,sign,Fin.val_ofNat] at a b c d
  ring_nf at a b c d
  have hxz : x^2 = z^2 := by linarith
  have hyz : y^2 = z^2 := by linarith
  have h : x*z = 0 := by linarith
  have hz : z = 0 := by
    rcases mul_eq_zero.mp h with e|e
    · nlinarith
    exact e
  have hx : x = 0 := by nlinarith
  have hy : y = 0 := by nlinarith
  subst x y z
  intro g
  simp [scalarTest, realSpin]

theorem real_exception :
    ∃ t : ℝ, 3*t^2 = 1 ∧ scalarTest ⟨0,t,t,t⟩ 3 ∧ scalarTest ⟨0,t,t,t⟩ 5 ∧
      scalarTest ⟨0,t,t,t⟩ 7 ∧ ¬ scalarTest ⟨0,t,t,t⟩ 19 := by
  let t := Real.sqrt 3 / 3
  have h : 3*t^2 = 1 := by
    unfold t
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  refine ⟨t,h,?_,?_,?_,?_⟩ <;>
    norm_num [scalarTest,realSpin,sign,Fin.val_ofNat] <;> ring_nf
  nlinarith

#print axioms real_four
#print axioms real_exception
end

#print axioms three_class
end NativeWords.Hex
