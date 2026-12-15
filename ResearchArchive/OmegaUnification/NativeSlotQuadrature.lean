import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
namespace NativeSlotQuadrature
open Real
noncomputable section

def readout (a b x : ℝ) := a*cos (6*x) + b*sin (6*x)

theorem grid (a b x : ℝ) (k : ℕ) :
    readout a b (x + k*π/6) = (-1:ℝ)^k * readout a b x := by
  unfold readout
  rw [show 6*(x+k*π/6) = 6*x+k*π by ring,cos_add,sin_add,cos_nat_mul_pi,sin_nat_mul_pi]
  ring

theorem blind (a b c d : ℝ) :
    (∀ k : ℕ, readout a b (k*π/6) = readout c d (k*π/6)) ↔ a = c := by
  constructor
  · intro h
    simpa [readout] using h 0
  · intro h k
    simpa [readout,h] using (grid a b 0 k).trans
      (show (-1:ℝ)^k * readout a b 0 = readout c d (0+k*π/6) by
        rw [grid]; simp [readout,h])

theorem pair (a b x : ℝ) :
    readout a b x ^ 2 + readout a b (x+π/12) ^ 2 = a^2+b^2 := by
  unfold readout
  rw [show 6*(x+π/12) = 6*x+π/2 by ring,cos_add_pi_div_two,sin_add_pi_div_two]
  linear_combination (a^2+b^2)*sin_sq_add_cos_sq (6*x)

def recover (θ u v : ℝ) := (v-u*cos (6*θ))/sin (6*θ)

theorem error (a b θ e : ℝ) (p : sin (6*θ) ≠ 0) :
    |recover θ (readout a b 0) (readout a b θ + e) - b| = |e|/|sin (6*θ)| := by
  rw [← abs_div]
  congr 1
  simp [recover,readout]
  field_simp
  ring

theorem distance (a b c d x : ℝ) :
    (readout a b x - readout c d x)^2 +
    (readout a b (x+π/12) - readout c d (x+π/12))^2 = (a-c)^2+(b-d)^2 := by
  have h (t : ℝ) : readout a b t - readout c d t = readout (a-c) (b-d) t := by
    unfold readout
    ring
  rw [h,h,pair]

def lower (x : ℝ) := 2*(-sin x + sin (2*x)/2 - sin (3*x)/3 + sin (4*x)/4 - sin (5*x)/5)

theorem window (k : ℕ) :
    let s := fun x => lower x + sin (6*x)/6
    s (k*π/6) = lower (k*π/6) ∧
    s (π/12+k*π/6) - lower (π/12+k*π/6) = (-1:ℝ)^k/6 := by
  dsimp
  rw [show 6*(k*π/6) = k*π by ring, sin_nat_mul_pi,
    show 6*(π/12+k*π/6) = π/2+k*π by ring,sin_add,cos_nat_mul_pi,sin_nat_mul_pi,sin_pi_div_two]
  constructor <;> ring

open Finset in
theorem cancel (x : ℝ) (j : ℕ) (p : 0 < j) (q : j < 6) :
    ∑ k ∈ range 6, sin (j*(x+k*π/3)) = 0 := by
  let t := (j:ℝ)*π/6
  have r : 0 < t := by unfold t; positivity
  have s : t < π := by
    have u : (j:ℝ) < 6 := by exact_mod_cast q
    unfold t
    nlinarith [Real.pi_pos]
  let f := fun k : ℕ => cos (j*(x+k*π/3)-t)
  apply mul_left_cancel₀ (show 2*sin t ≠ 0 by have := sin_pos_of_pos_of_lt_pi r s; positivity)
  rw [mul_zero,mul_sum]
  have e (k : ℕ) : 2*sin t*sin (j*(x+k*π/3)) = f k - f (k+1) := by
    unfold f
    push_cast
    rw [show (j:ℝ)*(x+(k+1)*π/3)-t = j*(x+k*π/3)+t by unfold t; ring,
      cos_sub,cos_add]
    ring
  simp_rw [e]
  rw [sum_range_sub']
  unfold f
  push_cast
  rw [show (j:ℝ)*(x+6*π/3)-t = j*(x+0*π/3)-t + j*(2*π) by ring,
    cos_add_nat_mul_two_pi,sub_self]

open Finset in
theorem extract (x : ℝ) :
    ∑ k ∈ range 6, (lower (x+k*π/3) + sin (6*(x+k*π/3))/6) = sin (6*x) := by
  have e (k : ℕ) : sin (6*(x+k*π/3)) = sin (6*x) := by
    rw [show 6*(x+k*π/3) = 6*x+k*(2*π) by ring,sin_add_nat_mul_two_pi]
  have a := cancel x 1 (by decide) (by decide)
  have b := cancel x 2 (by decide) (by decide)
  have c := cancel x 3 (by decide) (by decide)
  have d := cancel x 4 (by decide) (by decide)
  have f := cancel x 5 (by decide) (by decide)
  norm_num at a b c d f
  simp only [lower,e,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_div,sum_neg_distrib]
  rw [a,b,c,d,f]
  norm_num

#print axioms cancel
#print axioms extract
#print axioms error
#print axioms distance
#print axioms window
#print axioms grid
#print axioms blind
#print axioms pair
end
end NativeSlotQuadrature
