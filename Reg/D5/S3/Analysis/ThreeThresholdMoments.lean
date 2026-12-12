import D5.S3.Analysis.ThreeThresholdMoments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration of the four-moment cancellation predicate as the observation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Analysis.ThreeThresholdMoments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

namespace Reg.D5.S3.Analysis.ThreeThresholdMoments

private abbrev Profile := Fin 3 → ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Profile × Profile)
    (fun _ => Profile) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ p u => Cancels p.1 u p.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (x u v : Profile), Function.Injective x →
    (R.readout () (x, v) u ↔
      u = v ∨ ∃ c l : ℝ, l ≠ 0 ∧
        u = (fun i => c + l * stencil x i) ∧
        v = (fun i => c - l * stencil x i) ∧
        ∀ α β γ : ℝ,
          (∑ i, ((α + β * x i + γ * u i) ^ 3 - (α + β * x i + γ * v i) ^ 3)) / 6 =
            vandermonde x * (β ^ 2 * γ * l - (γ * l) ^ 3))

private def thresholds : Profile := ![0, 1, 2]

private theorem thresholds_injective : Function.Injective thresholds := by
  intro i j hij
  apply Fin.ext
  have h (i : Fin 3) : thresholds i = (i.val : ℝ) := by
    fin_cases i <;> norm_num [thresholds]
  simpa only [h, Nat.cast_inj] using hij

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have impossible := (h thresholds 0 0 thresholds_injective).mpr (Or.inl rfl)
  exact impossible

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(thresholds, 0), 0, (fun _ => 1), ?_⟩
  change Cancels thresholds 0 0 ≠ Cancels thresholds (fun _ => 1) 0
  have hz : Cancels thresholds 0 0 := by simp [Cancels]
  intro h
  have hm := (h ▸ hz).1
  norm_num at hm

def source : Registration arena (type_of% @cancels_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cancels_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cancels_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.ThreeThresholdMoments.cancels_iff.__information_unit
  realizationName := `Reg.D5.S3.Analysis.ThreeThresholdMoments.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.ThreeThresholdMoments
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analysis.ThreeThresholdMoments
