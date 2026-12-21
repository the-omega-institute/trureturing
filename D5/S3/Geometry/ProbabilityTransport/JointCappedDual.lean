/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedDual
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedDual
   mirror-E: none(waiver:noncomputational)
   anchors: []
   utility: none
   digest: The finite capped two-moment loss has an attained affine dual. -/

import D5.S3.Analytic.Convexity.FiniteStrongDuality
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix
open D5.S3.Analytic.Convexity.FarkasAlternative
open D5.S3.Analytic.Convexity.ExtendedFarkas
open D5.S3.Analytic.Convexity.FiniteStrongDuality

namespace CostTransport.JointCappedDual
noncomputable section

private theorem coordinate_bound {g u cap budget : ℝ}
    (hcap : 0 ≤ cap) (hu : 0 ≤ cap + u) (hg : g ≤ budget) :
    g * u ≤ budget * |u| + cap * max 0 (-g - budget) := by
  by_cases hp : 0 ≤ u
  · rw [abs_of_nonneg hp]
    have hmain := mul_le_mul_of_nonneg_right hg hp
    have hpen := mul_nonneg hcap (le_max_left 0 (-g - budget))
    linarith
  · have hn : u ≤ 0 := le_of_not_ge hp
    rw [abs_of_nonpos hn]
    have hneg := neg_nonneg.mpr hn
    have hstep := (mul_le_mul_of_nonneg_right (le_max_right 0 (-g - budget)) hneg).trans
      (mul_le_mul_of_nonneg_left (show -u ≤ cap by linarith) (le_max_left 0 (-g - budget)))
    linarith only [show g * u = budget * (-u) + (-g - budget) * (-u) by ring, hstep,
      mul_comm (max 0 (-g - budget)) cap]

private theorem payoff_bound {I : Type*} [Fintype I] (t F h u : I → ℝ)
    {a b budget rho : ℝ} (hb : 0 ≤ budget) (hh : ∀ i, 0 ≤ h i)
    (hu : ∀ i, 0 ≤ h i + u i) (hm : (∑ i, u i) = 0)
    (htm : (∑ i, t i * u i) = 0) (hc : ∑ i, |u i| ≤ rho)
    (hg : ∀ i, F i - a - b * t i ≤ budget) :
    (∑ i, F i * u i) ≤ budget * rho + ∑ i, h i * max 0 (-(F i - a - b * t i) - budget) := by
  calc
    (∑ i, F i * u i) = ∑ i, (F i - a - b * t i) * u i := by
      simp_rw [sub_mul, sum_sub_distrib, mul_assoc b, ← mul_sum, hm, htm, mul_zero, sub_zero]
    _ ≤ ∑ i, (budget * |u i| + h i * max 0 (-(F i - a - b * t i) - budget)) :=
      sum_le_sum fun i _ => coordinate_bound (hh i) (hu i) (hg i)
    _ = budget * (∑ i, |u i|) + ∑ i, h i * max 0 (-(F i - a - b * t i) - budget) := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hc hb) le_rfl


private def realProgram {I J : Type*} (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) :
    ValidELP I J ℝ where
  toExtendedLP := ⟨fun i j => toE (A i j), toE ∘ b, toE ∘ c⟩
  hAi := by rintro ⟨i, ⟨j, hj⟩, _⟩; exact WithBot.coe_ne_bot hj
  hAj := by rintro ⟨j, ⟨i, hi⟩, _⟩; exact WithBot.coe_ne_bot hi
  hbA := by rintro ⟨i, ⟨j, hj⟩, _⟩; exact WithBot.coe_ne_bot hj
  hcA := by rintro ⟨j, ⟨i, hi⟩, _⟩; exact WithTop.coe_ne_top (WithBot.coe_inj.mp hi)
  hAb := by rintro ⟨i, ⟨j, hj⟩, _⟩; exact WithTop.coe_ne_top (WithBot.coe_inj.mp hj)
  hAc := by rintro ⟨j, ⟨i, hi⟩, _⟩; exact WithBot.coe_ne_bot hi

private theorem real_dot {J : Type*} [Fintype J] (c : J → ℝ) (x : J → NNeg ℝ) :
    (toE ∘ c) ᵥ⬝ x = toE (∑ j, (x j).val * c j) :=
  (map_sum (RatAddHom (F := ℝ)) (fun j => (x j).val * c j) univ).symm

private theorem real_reaches {I J : Type*} [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (e : ℝ) :
    (realProgram A b c).Reaches (toE e) ↔
      ∃ x : J → NNeg ℝ, (∀ i, (∑ j, (x j).val * A i j) ≤ b i) ∧
        (∑ j, (x j).val * c j) = e := by
  have order {v u : ℝ} : toE v ≤ toE u ↔ v ≤ u := WithBot.coe_le_coe.trans WithTop.coe_le_coe
  have inj : Function.Injective (toE (F := ℝ)) := fun _ _ h => WithTop.coe_inj.mp (WithBot.coe_inj.mp h)
  change (∃ x : J → NNeg ℝ, (∀ i, (toE ∘ A i) ᵥ⬝ x ≤ toE (b i)) ∧
    (toE ∘ c) ᵥ⬝ x = toE e) ↔ _
  simp only [real_dot, order, inj.eq_iff]

private theorem real_feasible {I J : Type*} [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ)
    (h : ∃ x : J → NNeg ℝ, ∀ i, (∑ j, (x j).val * A i j) ≤ b i) :
    (realProgram A b c).IsFeasible := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, (real_reaches A b c _).mpr ⟨x, hx, rfl⟩,
    fun he => WithTop.coe_ne_top (WithBot.coe_inj.mp he)⟩

private theorem real_matching_values {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ)
    (hp : ∃ x : J → NNeg ℝ, ∀ i, (∑ j, (x j).val * A i j) ≤ b i)
    (hd : ∃ y : I → NNeg ℝ, ∀ j, (∑ i, (y i).val * (-A i j)) ≤ c j) :
    ∃ (x : J → NNeg ℝ) (y : I → NNeg ℝ),
      (∀ i, (∑ j, (x j).val * A i j) ≤ b i) ∧
      (∀ j, (∑ i, (y i).val * (-A i j)) ≤ c j) ∧
      (∑ j, (x j).val * c j) = -(∑ i, (y i).val * b i) := by
  classical
  have dual : (realProgram A b c).dualize = realProgram (-Aᵀ) c b := rfl
  have hQ : (realProgram A b c).dualize.IsFeasible := by
    rw [dual]
    exact real_feasible (-Aᵀ) c b hd
  obtain ⟨r, hpr, hdr⟩ := (realProgram A b c).strong_duality_of_both_feasible
    (real_feasible A b c hp) hQ
  rw [dual] at hdr
  obtain ⟨x, hx, hxobj⟩ := (real_reaches A b c _).mp hpr
  obtain ⟨y, hy, hyobj⟩ := (real_reaches (-Aᵀ) c b _).mp hdr
  exact ⟨x, y, hx, hy, hxobj.trans (congrArg Neg.neg hyobj.symm)⟩


private abbrev Constraints (n : ℕ) := Fin 5 ⊕ Fin n
private abbrev Variables (n : ℕ) := Fin n ⊕ Fin n

private def constraintMatrix {n : ℕ} (t : Fin n → ℝ) : Matrix (Constraints n) (Variables n) ℝ
  | .inl r, .inl j => ![1, -1, t j, -t j, 1] r
  | .inl r, .inr j => ![-1, 1, -t j, t j, 1] r
  | .inr _, .inl _ => 0
  | .inr i, .inr j => if i = j then 1 else 0

private def limits {n : ℕ} (h : Fin n → ℝ) (rho : ℝ) : Constraints n → ℝ :=
  Sum.elim ![0, 0, 0, 0, rho] h

private def costs {n : ℕ} (F : Fin n → ℝ) : Variables n → ℝ := Sum.elim (fun i => -F i) F

private def pos {n : ℕ} (x : Variables n → NNeg ℝ) (i : Fin n) : ℝ := (x (.inl i)).val
private def neg {n : ℕ} (x : Variables n → NNeg ℝ) (i : Fin n) : ℝ := (x (.inr i)).val

private theorem primal_constraints {n : ℕ} (t h : Fin n → ℝ) (rho : ℝ) (x : Variables n → NNeg ℝ) :
    (∀ r, (∑ v, (x v).val * constraintMatrix t r v) ≤ limits h rho r) ↔
    (∑ i : Fin n, (pos x i - neg x i)) = 0 ∧
    (∑ i, t i * (pos x i - neg x i)) = 0 ∧
    (∑ i : Fin n, (pos x i + neg x i)) ≤ rho ∧ (∀ i : Fin n, neg x i ≤ h i) := by
  classical
  simp only [Sum.forall, Fintype.sum_sum_type, limits]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, zero_add, constraintMatrix, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
    mul_one, mul_neg, sum_neg_distrib, mul_zero, sum_const_zero, mul_ite, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, sum_sub_distrib, sum_add_distrib, mul_sub, pos, neg]
  simp only [mul_comm (t _)]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    exact ⟨by linarith, by linarith, by linarith, h6⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith, h3⟩, h4⟩


private def intercept {n : ℕ} (y : Constraints n → NNeg ℝ) : ℝ :=
  (y (.inl 0)).val - (y (.inl 1)).val

private def slope {n : ℕ} (y : Constraints n → NNeg ℝ) : ℝ :=
  (y (.inl 2)).val - (y (.inl 3)).val

private def multiplier {n : ℕ} (y : Constraints n → NNeg ℝ) : ℝ := (y (.inl 4)).val
private def penalty {n : ℕ} (y : Constraints n → NNeg ℝ) (i : Fin n) : ℝ := (y (.inr i)).val

private theorem sum_fin_five (f : Fin 5 → ℝ) :
    (∑ r, f r) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem dual_constraints {n : ℕ} (t F : Fin n → ℝ) (y : Constraints n → NNeg ℝ) :
    (∀ v, (∑ r, (y r).val * (-constraintMatrix t r v)) ≤ costs F v) ↔
    (∀ i, F i - intercept y - slope y * t i ≤ multiplier y) ∧
    (∀ i : Fin n, -(F i - intercept y - slope y * t i) - multiplier y ≤ penalty y i) := by
  classical
  simp only [Sum.forall, Fintype.sum_sum_type, sum_fin_five, costs,
    Sum.elim_inl, Sum.elim_inr, constraintMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, neg_neg, neg_zero, mul_zero, sum_const_zero, add_zero,
    neg_ite, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [intercept, slope, multiplier, penalty]
  constructor
  · rintro ⟨hp, hn⟩
    exact ⟨fun i => by nlinarith only [hp i], fun i => by nlinarith only [hn i]⟩
  · rintro ⟨hp, hn⟩
    exact ⟨fun i => by nlinarith only [hp i], fun i => by nlinarith only [hn i]⟩

private theorem objective_primal {n : ℕ} (F : Fin n → ℝ) (x : Variables n → NNeg ℝ) :
    (∑ v, (x v).val * costs F v) = -(∑ i, F i * (pos x i - neg x i)) := by
  simp only [mul_sub, sum_sub_distrib]
  simp only [Fintype.sum_sum_type, costs, pos, neg, Sum.elim_inl, Sum.elim_inr,
    mul_neg, sum_neg_distrib, mul_comm (F _)]
  ring

private theorem objective_dual {n : ℕ} (h : Fin n → ℝ) (rho : ℝ) (y : Constraints n → NNeg ℝ) :
    (∑ r, (y r).val * limits h rho r) = multiplier y * rho + ∑ i, h i * penalty y i := by
  simp only [Fintype.sum_sum_type, sum_fin_five, limits, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, mul_zero, zero_add, multiplier, penalty, mul_comm (h _)]


private theorem primal_split {n : ℕ} (t h u : Fin n → ℝ) (rho : ℝ) (hh : ∀ i, 0 ≤ h i)
    (hm : (∑ i, u i) = 0) (htm : (∑ i, t i * u i) = 0)
    (hu : ∀ i, 0 ≤ h i + u i) (hc : (∑ i, |u i|) ≤ rho) :
    ∃ x : Variables n → NNeg ℝ,
      (∀ r, (∑ v, (x v).val * constraintMatrix t r v) ≤ limits h rho r) ∧
      ∀ i, pos x i - neg x i = u i := by
  let x : Variables n → NNeg ℝ :=
    Sum.elim (fun i => ⟨max 0 (u i), le_max_left _ _⟩) (fun i => ⟨max 0 (-u i), le_max_left _ _⟩)
  have hdiff (i : Fin n) : pos x i - neg x i = u i := by
    change max 0 (u i) - max 0 (-u i) = u i
    rcases le_total 0 (u i) with hp | hn
    · simp [max_eq_right hp, max_eq_left (neg_nonpos.mpr hp)]
    · simp [max_eq_left hn, max_eq_right (neg_nonneg.mpr hn)]
  have hsum (i : Fin n) : pos x i + neg x i = |u i| := by
    change max 0 (u i) + max 0 (-u i) = |u i|
    rcases le_total 0 (u i) with hp | hn
    · simp [max_eq_right hp, max_eq_left (neg_nonpos.mpr hp), abs_of_nonneg hp]
    · simp [max_eq_left hn, max_eq_right (neg_nonneg.mpr hn), abs_of_nonpos hn]
  refine ⟨x, (primal_constraints t h rho x).mpr ⟨?_, ?_, ?_, ?_⟩, hdiff⟩
  · simpa only [hdiff] using hm
  · simpa only [hdiff] using htm
  · simpa only [hsum] using hc
  · intro i
    exact max_le (hh i) (by linarith [hu i])

/-- The capped two-moment pairing admits matching attained primal and affine dual values. -/
theorem exists_primal_affine_dual {n : ℕ} (t F h : Fin n → ℝ) (rho : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hrho : 0 ≤ rho) :
    ∃ value : ℝ,
      IsGreatest {p : ℝ | ∃ u : Fin n → ℝ, (∑ i, u i) = 0 ∧ (∑ i, t i * u i) = 0 ∧
        (∀ i, 0 ≤ h i + u i) ∧ (∑ i, |u i|) ≤ rho ∧ (∑ i, F i * u i) = p} value ∧
      IsLeast {d : ℝ | ∃ a b budget : ℝ, 0 ≤ budget ∧
        (∀ i, F i - a - b * t i ≤ budget) ∧
        d = budget * rho + ∑ i, h i * max 0 (-(F i - a - b * t i) - budget)} value := by
  classical
  obtain ⟨x0, hx0, _⟩ := primal_split t h 0 rho hh (by simp) (by simp)
    (by simpa using hh) (by simpa using hrho)
  let B := ∑ i, |F i|
  have hB : 0 ≤ B := sum_nonneg (fun i _ => abs_nonneg (F i))
  let y0 : Constraints n → NNeg ℝ := Sum.elim
    (fun r => if r = 4 then ⟨B, hB⟩ else 0) (fun _ => 0)
  have hy0 : ∀ v, (∑ r, (y0 r).val * (-constraintMatrix t r v)) ≤ costs F v := by
    apply (dual_constraints t F y0).2
    have hAbs (i : Fin n) : |F i| ≤ B :=
      single_le_sum (fun j _ => abs_nonneg (F j)) (mem_univ i)
    constructor
    · intro i
      simpa [intercept, slope, multiplier, y0] using (le_abs_self (F i)).trans (hAbs i)
    · intro i
      have hle := (neg_le_abs (F i)).trans (hAbs i)
      simpa [intercept, slope, multiplier, penalty, y0] using sub_nonpos.mpr hle
  obtain ⟨x, y, hx, hy, obj⟩ :=
    real_matching_values (constraintMatrix t) (limits h rho) (costs F) ⟨x0, hx0⟩ ⟨y0, hy0⟩
  let u (i : Fin n) := pos x i - neg x i
  let value := ∑ i, F i * u i
  obtain ⟨hm, htm, hcost, hcap⟩ := (primal_constraints t h rho x).mp hx
  have hpos (i : Fin n) : 0 ≤ pos x i := (x (.inl i)).property
  have hneg (i : Fin n) : 0 ≤ neg x i := (x (.inr i)).property
  have hbase (i : Fin n) : 0 ≤ h i + u i := by
    dsimp only [u]
    linarith [hcap i, hpos i]
  have hbudget : (∑ i, |u i|) ≤ rho := (sum_le_sum fun i _ =>
    (abs_le.mpr ⟨by dsimp [u]; linarith [hpos i], by dsimp [u]; linarith [hneg i]⟩ :
      |u i| ≤ pos x i + neg x i)).trans hcost
  obtain ⟨hup, hdown⟩ := (dual_constraints t F y).mp hy
  have hmult : 0 ≤ multiplier y := (y (.inl 4)).property
  have hpen (i : Fin n) : 0 ≤ penalty y i := (y (.inr i)).property
  have heq : value = multiplier y * rho + ∑ i, h i * penalty y i := by
    rw [objective_primal, objective_dual] at obj
    exact neg_injective obj
  have hminimal :
      multiplier y * rho + ∑ i, h i * max 0 (-(F i - intercept y - slope y * t i) - multiplier y) =
        value := by
    refine le_antisymm ?_ (payoff_bound t F h u hmult hh hbase hm htm hbudget hup)
    rw [heq]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (max_le (hpen i) (hdown i)) (hh i)
  refine ⟨value, ⟨⟨u, hm, htm, hbase, hbudget, rfl⟩, ?_⟩,
    ⟨⟨intercept y, slope y, multiplier y, hmult, hup, hminimal.symm⟩, ?_⟩⟩
  · rintro p ⟨u', hm', htm', hbase', hbudget', rfl⟩
    exact (payoff_bound t F h u' hmult hh hbase' hm' htm' hbudget' hup).trans_eq hminimal
  · rintro d ⟨a, b, budget, hb, hp, rfl⟩
    exact payoff_bound t F h u hb hh hbase hm htm hbudget hp

end
end CostTransport.JointCappedDual
