import D5.S3.Weil.ZetaTail.TailOrdinateBandGrid
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the moment coefficient used in the weighted band error allowance. -/

namespace Reg.D5.S3.Weil.ZetaTail.TailOrdinateBandGrid

open _root_.D5.S3.Weil.ZetaTail.TailOrdinateBandGrid (construct_ordinate_band_grid)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset LeanInformationAudit MeasureTheory Set

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => A) (fun e => nomatch e)

private def reversed : Realization signature :=
  realize signature (fun _ _ A => -A) (fun e => nomatch e)

open Classical in
private abbrev momentArena : Arena where
  signature := signature
  Law O := ∀ {μ : Measure ℝ} {s H A B : ℝ} (N : ℕ) (d : ℕ → ℝ)
    (_hs : 2 < s) (_hH : 0 < H) (_hsH : s ≤ Real.log H)
    (_hd : ∀ j < N, 0 < d j ∧ d j ≤ 1)
    (S : Set ℝ) (_hS : ∀ᵐ x ∂μ, x ∈ S)
    (_hMoment : ∀ t ≥ H, let F := fun x : ℝ => x / Real.log x ^ s
      IntegrableOn F (Ioi t) μ ∧ (∫ x in Ioi t, F x ∂μ) ≤ A * Real.log t ^ (2 - s))
    (_hAnchor : ∀ t ≥ H, let F := fun x : ℝ => x / Real.log x ^ s
      ∃ v ∈ S ∩ Ioi t, (∫ x in Ioi t, |F x - F v| ∂μ) ≤ B * Real.log t ^ (2 - s)),
    let b := fun j : ℕ => Real.log H * (2 : ℝ) ^ j
    let F := fun x : ℝ => x / Real.log x ^ s
    ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
      (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧
      sites.card ≤ (∑ j ∈ range N, ⌈b j / d j⌉₊) + 1 ∧
      (∫ x in Ioi H, |F x - F (Q x)| ∂μ) ≤
        2 * (O.readout () () A) * (∑ j ∈ range N, d j * b j ^ (2 - s)) +
          B * b N ^ (2 - s)

private theorem reversed_moment_impossible : ¬ momentArena.Law reversed := by
  intro h
  have hMoment (t : ℝ) (ht : Real.exp 3 ≤ t) :
      IntegrableOn (fun x : ℝ => x / Real.log x ^ (3 : ℝ)) (Ioi t) (0 : Measure ℝ) ∧
        (∫ x in Ioi t, x / Real.log x ^ (3 : ℝ) ∂(0 : Measure ℝ)) ≤
          1 * Real.log t ^ (2 - (3 : ℝ)) := by
    have ht0 := (Real.exp_pos 3).trans_le ht
    have htlog : 3 ≤ Real.log t := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) ht
    simp only [IntegrableOn, Measure.restrict_zero, integrable_zero_measure, integral_zero_measure,
      true_and, one_mul]
    exact Real.rpow_nonneg (by linarith) _
  have hAnchor (t : ℝ) (_ht : Real.exp 3 ≤ t) :
      ∃ v ∈ (Set.univ : Set ℝ) ∩ Ioi t,
        (∫ x in Ioi t, |x / Real.log x ^ (3 : ℝ) - v / Real.log v ^ (3 : ℝ)|
          ∂(0 : Measure ℝ)) ≤ 0 * Real.log t ^ (2 - (3 : ℝ)) := by
    exact ⟨t + 1, ⟨Set.mem_univ _, Set.mem_Ioi.mpr (lt_add_of_pos_right t zero_lt_one)⟩, by simp⟩
  obtain ⟨Q, sites, _, _, _, _, hcost⟩ :=
    h (μ := 0) (s := 3) (H := Real.exp 3) (A := 1) (B := 0)
      1 (fun _ => 1) (by norm_num) (Real.exp_pos 3) (by rw [Real.log_exp])
      (fun _ _ => ⟨zero_lt_one, le_rfl⟩) Set.univ
      (ae_of_all _ fun _ => Set.mem_univ _) hMoment hAnchor
  change (∫ x in Ioi (Real.exp 3), _ ∂(0 : Measure ℝ)) ≤
    2 * (-1 : ℝ) * (∑ j ∈ range 1, 1 * (Real.log (Real.exp 3) * (2 : ℝ) ^ j) ^ (2 - (3 : ℝ))) +
      0 * (Real.log (Real.exp 3) * (2 : ℝ) ^ (1 : ℕ)) ^ (2 - (3 : ℝ)) at hcost
  simp only [Measure.restrict_zero, integral_zero_measure, Real.log_exp, Finset.sum_range_one,
    pow_zero, mul_one, one_mul, zero_mul, add_zero] at hcost
  have hWeight : 0 < (3 : ℝ) ^ (2 - (3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

def momentSource : Registration momentArena
    (type_of% @construct_ordinate_band_grid) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@construct_ordinate_band_grid, reversed, reversed_moment_impossible⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    momentArena.Law actual reversed reversed_moment_impossible
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def momentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@construct_ordinate_band_grid) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaTail.TailOrdinateBandGrid.construct_ordinate_band_grid.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.TailOrdinateBandGrid.momentSource
  realizationSource := none
  generated := false
  arena := .source ⟨momentArena⟩
  objectArena := .source ⟨momentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source momentArena ⟨momentSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.TailOrdinateBandGrid
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "fn",
        "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaTail.TailOrdinateBandGrid
