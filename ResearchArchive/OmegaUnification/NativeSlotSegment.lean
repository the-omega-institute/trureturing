import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
namespace NativeSlotSegment
open Finset
noncomputable section
abbrev V := Fin 18 → ℝ
def line (u v : V) (t : ℝ) : V := fun i => (1-t)*u i+t*v i
def mix (a b : ℂ) (t : ℝ) : ℂ :=
  ⟨(1-t)*a.re+t*b.re,(1-t)*a.im+t*b.im⟩

theorem variance (z a b : ℂ) (t : ℝ) :
    ‖z-mix a b t‖^2 = (1-t)*‖z-a‖^2+t*‖z-b‖^2-t*(1-t)*‖b-a‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,mix]
  ring

variable (f : V → ℂ) (S : ∀ u v, ‖f u-f v‖^2 ≤ 4/21*∑ i, (u i-v i)^2)
include S

theorem deviation (u v : V) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖f (line u v t)-mix (f u) (f v) t‖^2 ≤
    t*(1-t)*(4/21*(∑ i, (v i-u i)^2)-‖f v-f u‖^2) := by
  have A := S (line u v t) u
  have B := S (line u v t) v
  have a (i : Fin 18) : (line u v t i-u i)^2 = t^2*(v i-u i)^2 := by unfold line; ring
  have b (i : Fin 18) : (line u v t i-v i)^2 = (1-t)^2*(v i-u i)^2 := by unfold line; ring
  simp only [a,← mul_sum] at A
  simp only [b,← mul_sum] at B
  rw [variance]
  linarith only [mul_le_mul_of_nonneg_left A (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left B ht.1]

theorem rigid (u v : V) (e : (∑ i, (v i-u i)^2) = 21/4*‖f v-f u‖^2)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f (line u v t) = mix (f u) (f v) t := by
  have a := deviation f S u v t ht
  rw [e,show (4:ℝ)/21*(21/4*‖f v-f u‖^2)-‖f v-f u‖^2 = 0 by ring,mul_zero] at a
  apply sub_eq_zero.mp
  simpa using a

theorem reversal (u v : V) (h : f v = -f u) (n : ‖f u‖ = 1)
    (e : (∑ i, (v i-u i)^2) = 21) : f (line u v (1/2)) = 0 := by
  have p : ‖f v-f u‖^2 = 4 := by
    rw [h,show -f u-f u = (-2:ℂ)*f u by ring,norm_mul,n]
    norm_num
  rw [rigid f S u v (by rw [p,e]; norm_num) _ (by norm_num),h]
  apply Complex.ext <;> simp [mix] <;> ring

#print axioms variance
#print axioms deviation
#print axioms rigid
#print axioms reversal
end
end NativeSlotSegment
