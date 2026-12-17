import D5.S3.Quantum.Analysis.NullConeGravity.WeightedDifferenceDeterminant
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Source-equivalent weighted-coordinate matrix registration. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.WeightedDifferenceDeterminant

open _root_.D5.S3.Quantum.Analysis.NullConeGravity.WeightedDifferenceDeterminant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix
open scoped BigOperators

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit
    (fun _ => GridWeights) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ w => weightedDeterminant w) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let observe := R.readout () ()
    ∀ w : GridWeights,
    (∀ i, 0 < w.retained i) → 0 < w.terminal →
      |observe w| = (w.terminal * ∏ i, w.retained i)/total w ∧
      ∀ y : Fin w.n → ℝ,
        ∃ v : Fin (w.n+1) → ℝ,
          (∀ i : Fin w.n, v i.succ-v i.castSucc = y i) ∧
          w.terminal*v (Fin.last w.n)+∑ i, w.retained i*v i.castSucc = 0 ∧
          (∀ i : Fin w.n, (weightedMatrix w *ᵥ y) i = w.retained i*v i.castSucc) ∧
          ∀ v' : Fin (w.n+1) → ℝ,
            (∀ i : Fin w.n, v' i.succ-v' i.castSucc = y i) →
            w.terminal*v' (Fin.last w.n)+∑ i, w.retained i*v' i.castSucc = 0 →
            v' = v

private abbrev sample : GridWeights := ⟨2, fun _ => 1, 1⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hh := (h sample (by intro i; norm_num [sample]) (by norm_num [sample])).1
  change |(0 : ℝ)| =
    (sample.terminal * ∏ i, sample.retained i)/total sample at hh
  norm_num [sample,total] at hh

private abbrev singleton : GridWeights := ⟨0, fun _ => 1, 1⟩

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), singleton,sample, ?_⟩
  change weightedDeterminant singleton ≠ weightedDeterminant sample
  have h0 := (weighted_difference_determinant singleton
    (by intro i; norm_num [singleton]) (by norm_num [singleton])).1
  have h2 := (weighted_difference_determinant sample
    (by intro i; norm_num [sample]) (by norm_num [sample])).1
  have he0 : |weightedDeterminant singleton| = 1 := by simpa [singleton,total] using h0
  have he2 : |weightedDeterminant sample| = 1/3 := by
    norm_num [sample,total] at h2 ⊢
    exact h2
  intro he
  rw [he,he2] at he0
  norm_num at he0

def source : Registration arena (type_of% @weighted_difference_determinant) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨weighted_difference_determinant, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_difference_determinant) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.NullConeGravity.WeightedDifferenceDeterminant.weighted_difference_determinant.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.WeightedDifferenceDeterminant.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => weightedDeterminant w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.WeightedDifferenceDeterminant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.NullConeGravity.WeightedDifferenceDeterminant
