/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/RationalDistance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rational projection tables converge to the tetrahedral table with exact total variation. -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

abbrev CellLabel := Fin 4 × Bool

/-- A table on four pairs of parent labels. A false sign denotes the
rank-`k` factor, and a true sign denotes its complement. -/
noncomputable def parameterTable (δ : ℝ) (a b : CellLabel) : ℝ :=
  (if a.1 = b.1 then
    if a.2 = b.2 then if a.2 then 1/2 + δ else 1/2 - δ else 0
  else
    if a.2 = b.2 then
      if a.2 then 1/6 + δ + 4*δ^2/3 else 1/6 - δ + 4*δ^2/3
    else 1/3 - 4*δ^2/3) / 16

noncomputable def totalVariation (p q : CellLabel → CellLabel → ℝ) : ℝ :=
  (1/2) * ∑ a, ∑ b, |p a b - q a b|

private theorem perBlock (δ : ℝ) (hδ : 0 ≤ δ) (hhalf : δ ≤ 1/2)
    (i j : Fin 4) :
    (∑ a : Bool, ∑ b : Bool, |parameterTable δ (i,a) (j,b) -
      parameterTable 0 (i,a) (j,b)|) =
      if i = j then 2*δ/16 else (2*δ + 8*δ^2/3)/16 := by
  have hfour : 4*δ^2/3 ≤ δ := by
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hhalf)]
  have hx : 0 ≤ 4*δ^2/3 := by positivity
  have opposite : (1/3 - 4*δ^2/3)/16 - (1/3)/16 ≤ 0 := by linarith
  have plus : 0 ≤ (1/6 + δ + 4*δ^2/3)/16 - (1/6)/16 := by linarith
  have minus : (1/6 - δ + 4*δ^2/3)/16 - (1/6)/16 ≤ 0 := by linarith
  have samePlus : 0 ≤ (1/2 + δ)/16 - (1/2)/16 := by linarith
  have sameMinus : (1/2 - δ)/16 - (1/2)/16 ≤ 0 := by linarith
  simp only [one_div] at opposite plus minus samePlus sameMinus
  by_cases eq : i = j
  · simp [parameterTable, eq]
    rw [abs_of_nonneg samePlus, abs_of_nonpos sameMinus]
    ring
  · simp [parameterTable, eq]
    rw [abs_of_nonneg plus, abs_of_nonpos minus, abs_of_nonpos opposite]
    ring

theorem exact_variation (δ : ℝ) (hδ : 0 ≤ δ) (hhalf : δ ≤ 1/2) :
    totalVariation (parameterTable δ) (parameterTable 0) = δ + δ^2 := by
  unfold totalVariation
  simp only [Fintype.sum_prod_type]
  have interchange (i : Fin 4) :
      (∑ a : Bool, ∑ j : Fin 4, ∑ b : Bool,
        |parameterTable δ (i,a) (j,b) - parameterTable 0 (i,a) (j,b)|) =
      ∑ j : Fin 4, ∑ a : Bool, ∑ b : Bool,
        |parameterTable δ (i,a) (j,b) - parameterTable 0 (i,a) (j,b)| :=
    Finset.sum_comm
  simp_rw [interchange, perBlock δ hδ hhalf]
  have row (i : Fin 4) :
      (∑ j : Fin 4, if i = j then 2*δ/16 else (2*δ + 8*δ^2/3)/16) =
      2*δ/16 + 3*((2*δ + 8*δ^2/3)/16) := by
    let d := 2*δ/16
    let o := (2*δ + 8*δ^2/3)/16
    change (∑ j : Fin 4, if i = j then d else o) = d + 3*o
    calc
      _ = ∑ j : Fin 4, ((if i = j then d-o else 0) + o) := by
        apply Finset.sum_congr rfl
        intro j _
        split <;> simp
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  simp_rw [row]
  norm_num
  ring

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open scoped BigOperators

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

/-- The normalized eight-factor table written using only rational
arithmetic on the projection rank and ambient dimension. -/
def rationalTable (k : ℕ) (a b : CellLabel) : ℚ :=
  let q : ℚ := (k : ℚ) / (2*(k : ℚ)+1)
  let cross : ℚ := q*(4*q-1)/3
  (if a.1 = b.1 then
      if a.2 = b.2 then if a.2 then 1-q else q else 0
    else if a.2 = b.2 then
      if a.2 then 1/(2*(k:ℚ)+1)+cross else cross
    else q-cross) / 16

noncomputable def displacement (k : ℕ) : ℝ := 1/(2*(2*(k:ℝ)+1))

theorem displacement_pos (k : ℕ) : 0 < displacement k := by
  unfold displacement
  positivity

theorem displacement_le_half (k : ℕ) : displacement k ≤ 1/2 := by
  unfold displacement
  have pos : 0 < 2*(2*(k:ℝ)+1) := by positivity
  apply (div_le_iff₀ pos).mpr
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem rationalTable_eq_parameter (k : ℕ) (a b : CellLabel) :
    (rationalTable k a b : ℝ) = parameterTable (displacement k) a b := by
  have nz : (2*(k:ℝ)+1) ≠ 0 := by positivity
  have ratio : (k:ℝ)/(2*(k:ℝ)+1) = 1/2 - displacement k := by
    unfold displacement
    field_simp
    ring
  have recip : 1/(2*(k:ℝ)+1) = 2 * displacement k := by
    unfold displacement
    field_simp
  rcases a with ⟨i,_|_⟩
  all_goals rcases b with ⟨j,_|_⟩
  all_goals by_cases h : i = j
  all_goals simp [rationalTable, parameterTable, h]
  all_goals simp only [one_div] at ratio recip ⊢
  all_goals try rw [ratio]
  all_goals try rw [recip]
  all_goals ring

theorem indexed_variation (k : ℕ) :
    totalVariation (fun a b => (rationalTable k a b : ℝ)) (parameterTable 0) =
      displacement k + displacement k ^ 2 := by
  simp_rw [rationalTable_eq_parameter]
  exact exact_variation (displacement k) (displacement_pos k).le (displacement_le_half k)

theorem hundredth_variation :
    totalVariation (fun a b => (rationalTable 100 a b : ℝ)) (parameterTable 0) =
      403/161604 := by
  rw [indexed_variation]
  norm_num [displacement]

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open scoped BigOperators

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

theorem parameter_total (δ : ℝ) :
    ∑ a : CellLabel, ∑ b : CellLabel, parameterTable δ a b = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
  norm_num [parameterTable]
  ring

theorem rational_total (k : ℕ) :
    ∑ a : CellLabel, ∑ b : CellLabel, (rationalTable k a b : ℝ) = 1 := by
  simp_rw [rationalTable_eq_parameter]
  exact parameter_total _

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

open Filter
open scoped Topology

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild

/-- The rational tables converge in total variation to the tetrahedral
table as the model's minimum retained dimension tends to infinity. -/
theorem variation_converges :
    Tendsto (fun k => totalVariation (fun a b => (rationalTable k a b : ℝ))
      (parameterTable 0)) atTop (𝓝 0) := by
  have scaled : Tendsto (fun k : ℕ => 2*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have shifted : Tendsto (fun k : ℕ => 2*(k:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ scaled
  have denominator : Tendsto (fun k : ℕ => 2*(2*(k:ℝ)+1)) atTop atTop :=
    shifted.const_mul_atTop (by norm_num)
  have delta : Tendsto displacement atTop (𝓝 0) := by
    unfold displacement
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp denominator
  simpa only [indexed_variation, zero_pow (by decide : 2 ≠ 0), add_zero] using
    delta.add (delta.pow 2)

end D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild
