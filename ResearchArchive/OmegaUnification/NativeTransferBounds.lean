import Mathlib.Analysis.Calculus.MeanValue
namespace NativeTransferBounds
open Finset

def U (i j : Fin 11) : ℤ :=
  (([[18,22,28,39,-138,-219,-357,-622,-1178,312,180],
    [519,633,811,1128,168,162,139,70,-1161,180,104],
    [-7895,-9626,-12329,-17144,9825,11435,13676,17009,-19027,0,0],
    [309,900,2199,-10069,-238,-227,-188,-79,4738,862,1703],
    [-6828,-1016,-1302,4184,-52,-60,-72,-89,98,-1,-1],
    [-826,-8316,-1290,5515,-51,-59,-71,-88,98,-1,-1],
    [-678,-826,-10419,7890,-42,-49,-58,-72,80,-1,-1],
    [41,50,65,90,4089,114,-4,-266,2026,459,265],
    [36,44,57,79,106,4579,-152,-513,2373,569,329],
    [24,29,37,52,-27,-167,5026,-951,2863,740,427],
    [-7,-8,-11,-15,-317,-559,-985,4973,3608,1030,594]] : List (List ℤ))[i.val]!)[j.val]!

def V (i j : Fin 11) : ℤ :=
  (([[-74040,128239,-3697,0,-138800,28026,28026,0,0,0,0],
    [-96283,166766,-4507,0,28026,-108800,28026,0,0,0,0],
    [-131021,226933,-5773,0,28026,28026,-78800,0,0,0,0],
    [-192887,334089,-8027,0,28026,28026,28026,0,0,0,0],
    [-101648,93941,6852,0,0,0,0,218669,-36564,-36564,-36564],
    [-140027,117334,7975,0,0,0,0,-36564,182736,-36564,-36564],
    [-193450,149895,9538,0,0,0,0,-36564,-36564,146802,-36564],
    [-272913,198330,11863,0,0,0,0,-36564,-36564,-36564,110868],
    [-181562,-181562,-11978,0,0,0,0,31977,31977,31977,31977],
    [2721451,-1845594,0,-478763,-114065,-148333,-201849,165125,227473,314257,443345],
    [-1845594,3063444,0,829240,197565,256920,349612,-152608,-190610,-243506,-322187]] : List (List ℤ))[i.val]!)[j.val]!

set_option maxHeartbeats 4000000 in
theorem integer_bounds : ∀ i : Fin 11,
    (∑ k, |U i k|) ≤ 200000 ∧
    ∀ j : Fin 11, |(if i = j then 1000000000 else 0) - ∑ k, U i k * V k j| ≤ 2811667 := by
  decide +kernel

noncomputable section
abbrev I := Fin 11
def B (i j : I) : ℝ := U i j / (100000 : ℝ)
def J (i j : I) : ℝ := V i j / (10000 : ℝ)

theorem sum_quot (f : I → ℝ) (d : ℝ) :
    (∑ k, f k) / d = ∑ k, f k / d := by simp only [div_eq_mul_inv,sum_mul]

theorem rows (i : I) : ∑ k, |B i k| ≤ 2 := by
  have h : ∑ k, |(U i k : ℝ)| ≤ 200000 := by exact_mod_cast (integer_bounds i).1
  simp only [B,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 100000),← sum_quot]
  linarith

theorem approx (i j : I) :
    |(if i = j then (1:ℝ) else 0) - ∑ k, B i k * J k j| ≤ 2811667/1000000000 := by
  have h : |(if i = j then (1000000000:ℝ) else 0) -
      ∑ k, (U i k : ℝ) * V k j| ≤ 2811667 := by exact_mod_cast (integer_bounds i).2 j
  have e : (if i = j then (1:ℝ) else 0) =
      (if i = j then (1000000000:ℝ) else 0)/1000000000 := by split <;> norm_num
  simp only [B,J,div_mul_div_comm,show (100000:ℝ)*10000 = 1000000000 by norm_num,
    ← sum_quot,e,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 1000000000)]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem weighted (i : I) (x : I → ℝ) (r : ℝ) (hr : 0 ≤ r) (hx : ∀ k, |x k| ≤ r) :
    |∑ k, B i k * x k| ≤ 2*r := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (rows i) hr)
  rw [sum_mul]
  exact sum_le_sum fun k _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _)

theorem contraction (A : I → I → ℝ) (h : ∀ k j, |A k j - J k j| ≤ 1/5000) (i : I) :
    ∑ j, |(if i = j then (1:ℝ) else 0) - ∑ k, B i k * A k j| ≤ 1/4 := by
  have t (j : I) : |(if i = j then (1:ℝ) else 0) - ∑ k, B i k * A k j| ≤ 1/250 := by
    have v := weighted i (fun k => A k j - J k j) (1/5000) (by norm_num) (fun k => h k j)
    simp only [mul_sub,sum_sub_distrib] at v
    have w := approx i j
    rw [abs_le] at v w ⊢
    constructor <;> linarith
  apply (sum_le_sum (fun j _ => t j)).trans
  norm_num [I]

end
#print axioms contraction
#print axioms integer_bounds
end NativeTransferBounds
