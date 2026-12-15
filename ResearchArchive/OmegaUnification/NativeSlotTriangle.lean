import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
namespace NativeSlotTriangle
open Real
noncomputable section

def X (a b c : ℝ) := (2*a-b-c)/3
def Y (_a b c : ℝ) := √3*(b-c)/3

theorem recover (x y z : ℝ) :
    let a := z+x
    let b := z-x/2+√3*y/2
    let c := z-x/2-√3*y/2
    X a b c = x ∧ Y a b c = y := by
  dsimp [X,Y]
  constructor
  · ring
  · linear_combination y/3 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem energy (u v w : ℝ) :
    X u v w ^ 2 + Y u v w ^ 2 =
      2/3*(u^2+v^2+w^2) - 2/9*(u+v+w)^2 := by
  unfold X Y
  linear_combination (v-w)^2/9 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem optimal (a b c K : ℝ) (P Q : ℝ → ℝ → ℝ → ℝ)
    (exactRead : ∀ x y z : ℝ,
      let f := fun θ => z+x*cos θ+y*sin θ
      P (f a) (f b) (f c) = x ∧ Q (f a) (f b) (f c) = y)
    (gain : ∀ u v w, P u v w ^ 2 + Q u v w ^ 2 ≤ K*(u^2+v^2+w^2)) :
    2/3 ≤ K := by
  have h := exactRead 1 0 0
  have g := exactRead 0 1 0
  simp only [zero_add,zero_mul,one_mul,add_zero] at h g
  have s := gain (cos a) (cos b) (cos c)
  have t := gain (sin a) (sin b) (sin c)
  rw [h.1,h.2] at s
  rw [g.1,g.2] at t
  have m := add_le_add s t
  rw [← mul_add,show cos a^2+cos b^2+cos c^2+(sin a^2+sin b^2+sin c^2) = 3 by
    linarith [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b,sin_sq_add_cos_sq c]] at m
  linarith

theorem phase (t z : ℝ) :
    let f := fun θ => z + sin (t+θ)
    X (f 0) (f (2*π/3)) (f (4*π/3)) = sin t ∧
    Y (f 0) (f (2*π/3)) (f (4*π/3)) = cos t := by
  dsimp
  rw [add_zero,show 2*π/3 = π-π/3 by ring,show 4*π/3 = π/3+π by ring,
    sin_add t (π-π/3),sin_add t (π/3+π),sin_pi_sub,cos_pi_sub,
    sin_add_pi,cos_add_pi,sin_pi_div_three,cos_pi_div_three]
  convert recover (sin t) (cos t) z using 2 <;> simp only [X,Y] <;> ring

theorem bound (u v w : ℝ) :
    X u v w ^ 2 + Y u v w ^ 2 ≤ 2/3*(u^2+v^2+w^2) := by
  rw [energy]
  exact sub_le_self _ (by positivity)

theorem sharp (u v w : ℝ) :
    X u v w ^ 2 + Y u v w ^ 2 = 2/3*(u^2+v^2+w^2) ↔ u+v+w = 0 := by
  rw [energy,sub_eq_self]
  simp

theorem noisy (t z u v w : ℝ) :
    let a := z + sin (t+0)
    let b := z + sin (t+2*π/3)
    let c := z + sin (t+4*π/3)
    (X (a+u) (b+v) (c+w) - sin t)^2 + (Y (a+u) (b+v) (c+w) - cos t)^2 =
      2/3*(u^2+v^2+w^2) - 2/9*(u+v+w)^2 := by
  obtain ⟨hx,hy⟩ := phase t z
  dsimp only
  rw [← hx,← hy,← energy]
  unfold X Y
  ring

#print axioms noisy
#print axioms phase
#print axioms bound
#print axioms sharp
#print axioms recover
#print axioms energy
#print axioms optimal
end
end NativeSlotTriangle
