/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Duality
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hahn–Banach witnesses for finite-coordinate best approximation and their exact dual mass. -/
import OmegaBuild.Commands
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Tactic

compile_only_with_mathlib

namespace KLLChordalGap

open scoped BigOperators
open Metric

variable {I U X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A continuous linear functional on a finite sup product has dual mass at most its norm. -/
private theorem sum_component_norm_le (L : (I → X) →L[ℝ] ℝ)
    (φ : I → X →L[ℝ] ℝ) (hφ : ∀ (x : I → X), L x = ∑ i, φ i (x i)) :
    ∑ i, ‖φ i‖ ≤ ‖L‖ := by
  classical
  by_contra! h
  let ε : ℝ := (∑ i, ‖φ i‖) - ‖L‖
  have hε : 0 < ε := sub_pos.mpr h
  let δ : ℝ := ε / ((Fintype.card I : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hex (i : I) : ∃ x : X, ‖x‖ < 1 ∧ ‖φ i‖ - δ < φ i x := by
    obtain ⟨y, hy, hfy⟩ := (φ i).exists_lt_apply_of_lt_opNorm
      (show ‖φ i‖ - δ < ‖φ i‖ by linarith)
    by_cases hp : 0 ≤ φ i y
    · refine ⟨y, hy, ?_⟩
      simpa [Real.norm_eq_abs, abs_of_nonneg hp] using hfy
    · refine ⟨-y, by simpa using hy, ?_⟩
      simpa [Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hp)] using hfy
  choose x hx hval using hex
  have hxn : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hx i).le
  have hL : L x ≤ ‖L‖ := (le_abs_self _).trans <|
    (L.le_opNorm x).trans (by nlinarith [norm_nonneg L])
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hval i).le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hφ] at hsum
  have hδ' : ((Fintype.card I : ℝ) + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  dsimp [ε] at hδ'
  linarith

/-- Every finite-coordinate best approximation problem has a norm-bounded annihilating
functional, decomposed into its coordinate functionals. -/
theorem exists_best_approximation_dual [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ X] (D : U →ₗ[ℝ] (I → X)) (x : I → X) :
    ∃ (u : U) (φ : I → X →L[ℝ] ℝ),
      (∑ i, ‖φ i‖) ≤ 1 ∧
      (∀ v : U, ∑ i, φ i (D v i) = 0) ∧
      ‖x - D u‖ = ∑ i, φ i (x i) := by
  classical
  let S := LinearMap.range D
  have hS : IsClosed (S : Set (I → X)) := S.closed_of_finiteDimensional
  obtain ⟨y, hy, hdist⟩ := hS.exists_infDist_eq_dist
    (show (S : Set (I → X)).Nonempty from ⟨0, S.zero_mem⟩) x
  obtain ⟨u, rfl⟩ : y ∈ LinearMap.range D := hy
  let q : (I → X) →L[ℝ] ((I → X) ⧸ S) :=
    S.mkQ.mkContinuous 1 (fun z => by simpa using Submodule.Quotient.norm_mk_le S z)
  have hq (z : I → X) : q z = Submodule.Quotient.mk z := rfl
  have hnorm : ‖q x‖ = ‖x - D u‖ := by
    change ‖(↑x : (I → X) ⧸ S.toAddSubgroup)‖ = _
    rw [QuotientAddGroup.norm_mk]
    change infDist x (S : Set (I → X)) = _
    rw [hdist, dist_eq_norm]
  obtain ⟨F, hF, hFx⟩ := exists_dual_vector'' ℝ (q x)
  let L := F.comp q
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound L zero_le_one
    intro z
    change ‖F (q z)‖ ≤ 1 * ‖z‖
    rw [one_mul]
    calc
      _ ≤ ‖F‖ * ‖q z‖ := F.le_opNorm _
      _ ≤ 1 * ‖q z‖ := mul_le_mul_of_nonneg_right hF (norm_nonneg _)
      _ = ‖q z‖ := one_mul _
      _ ≤ ‖z‖ := Submodule.Quotient.norm_mk_le S z
  let φ (i : I) := L.comp (ContinuousLinearMap.single ℝ (fun _ : I => X) i)
  have hφ (z : I → X) : L z = ∑ i, φ i (z i) :=
    (ContinuousLinearMap.sum_comp_single ℝ (fun _ : I => X) L z).symm
  refine ⟨u, φ, (sum_component_norm_le L φ hφ).trans hL, ?_, ?_⟩
  · intro v
    rw [← hφ]
    have hqv : q (D v) = 0 := by
      rw [hq, Submodule.Quotient.mk_eq_zero]
      exact ⟨v, rfl⟩
    change F (q (D v)) = 0
    rw [hqv, map_zero]
  · rw [← hφ]
    change ‖x - D u‖ = F (q x)
    rw [hFx, hnorm]
    rfl

end KLLChordalGap
