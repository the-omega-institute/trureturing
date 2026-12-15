import NativeSlotSpectralOrbit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
namespace NativeSlotCosine
open NativeSlotSpectralOrbit Real
noncomputable section

def ev (x : Pair) : ℝ := x.1 + x.2 * √3

theorem times (a b : Pair) : ev (mul a b) = ev a * ev b := by
  simp [ev,mul]
  linear_combination -(a.2:ℝ)*b.2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem fold (l : List Pair) (a : Pair) :
    ev (l.foldl add a) = ev a + (l.map ev).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    simp [ev,add]
    ring

theorem lookup (n : ℤ) : ev (cos2 n) = 2 * cos (n * π/6) := by
  have h : (n : ℝ) = (↑(n%12) : ℝ) + (↑(n/12) : ℝ)*12 := by
    exact_mod_cast (show n = n%12 + n/12*12 by omega)
  rw [show (n:ℝ)*π/6 = (↑(n%12):ℝ)*π/6 + (↑(n/12):ℝ)*(2*π) by
    nth_rw 1 [h]; ring,Real.cos_add_int_mul_two_pi]
  unfold cos2
  have b := Int.emod_nonneg n (by decide : (12:ℤ) ≠ 0)
  have t := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 12)
  generalize n%12 = k at *
  interval_cases k
  · rw [show (↑(0:ℤ):ℝ)*π/6 = 0 by norm_num]
    norm_num [ev,Real.cos_add_pi,Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi_div_six]
  · rw [show (↑(1:ℤ):ℝ)*π/6 = π/6 by norm_num]
    norm_num [ev,Real.cos_add_pi,Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi_div_six]; ring
  · rw [show (↑(2:ℤ):ℝ)*π/6 = π/3 by norm_num; ring]
    norm_num [ev,Real.cos_add_pi,Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi_div_six]
  · rw [show (↑(3:ℤ):ℝ)*π/6 = π/2 by norm_num; ring]
    norm_num [ev,Real.cos_add_pi,Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi_div_six]
  · rw [show (↑(4:ℤ):ℝ)*π/6 = π-π/3 by norm_num; ring]
    norm_num [ev,Real.cos_add_pi,Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi_div_six]
  · rw [show (↑(5:ℤ):ℝ)*π/6 = π-π/6 by norm_num; ring]
    norm_num [ev,Real.cos_add_pi,Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi_div_six]; ring
  · rw [show (↑(6:ℤ):ℝ)*π/6 = π by norm_num]
    norm_num [ev,Real.cos_add_pi,Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi_div_six]
  · rw [show (↑(7:ℤ):ℝ)*π/6 = π/6+π by norm_num; ring]
    norm_num [ev,Real.cos_add_pi,Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi_div_six]; ring
  · rw [show (↑(8:ℤ):ℝ)*π/6 = π/3+π by norm_num; ring]
    norm_num [ev,Real.cos_add_pi,Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi_div_six]
  · rw [show (↑(9:ℤ):ℝ)*π/6 = π/2+π by norm_num; ring]
    norm_num [ev,Real.cos_add_pi,Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi_div_six]
  · rw [show (↑(10:ℤ):ℝ)*π/6 = (π-π/3)+π by norm_num; ring]
    norm_num [ev,Real.cos_add_pi,Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi_div_six]
  · rw [show (↑(11:ℤ):ℝ)*π/6 = (π-π/6)+π by norm_num; ring]
    norm_num [ev,Real.cos_add_pi,Real.cos_pi_sub,Real.cos_pi_div_three,Real.cos_pi_div_six]; ring

theorem realTransfer (p n : ℕ) (z : ℤ) (hp : p ∈ List.range 6)
    (hn : n ∈ List.range (6-p)) (hz : z ∈ ([-1,0,1] : List ℤ)) :
    ((columns.zip coeff).map fun kc =>
      ev kc.2 * ((orbit p n z).map fun d =>
        2 * cos (((List.zipWith (· * ·) kc.1 d).sum : ℤ) * π/6)).sum).sum = 0 := by
  have a := congrArg ev (transfer.2.2 p hp n hn z hz)
  have e : ev (0,0) = 0 := by simp [ev]
  simp only [total,fold,e,zero_add,List.map_map,Function.comp_def,times,lookup] at a
  exact a

theorem scale {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

def wave (k d : List ℤ) := cos (((List.zipWith (· * ·) k d).sum : ℤ) * π/6)

theorem average (p n : ℕ) (z : ℤ) (hp : p ∈ List.range 6)
    (hn : n ∈ List.range (6-p)) (hz : z ∈ ([-1,0,1] : List ℤ)) :
    ((columns.zip coeff).map fun kc => ev kc.2 / 30 *
      (((orbit p n z).map (wave kc.1)).sum / (orbit p n z).length)).sum = 0 := by
  let l := orbit p n z
  let f := fun kc : List ℤ × Pair => ev kc.2 * (l.map fun d => 2 * wave kc.1 d).sum
  have h : ((columns.zip coeff).map f).sum = 0 := realTransfer p n z hp hn hz
  have e : (fun kc : List ℤ × Pair => ev kc.2 / 30 *
      ((l.map (wave kc.1)).sum / l.length)) = fun kc => (1/(60*l.length)) * f kc := by
    funext kc
    unfold f
    rw [scale l (wave kc.1) 2]
    ring
  rw [e,scale,h,mul_zero]

#print axioms average
#print axioms realTransfer
#print axioms lookup
end
end NativeSlotCosine
