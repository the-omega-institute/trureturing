import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.BanachGeometry.FiniteCircularSharpRoot
import Reg.Support.SingleDependentReadout

open FiniteCircular LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.BanachGeometry.FiniteCircularSharpRoot

noncomputable section

open scoped BigOperators

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun m => Finset (Fin m)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ m A => ‖∑ k ∈ A, root m ^ (k : ℕ)‖) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (_hm : 2 ≤ m) (A : Finset (Fin m)),
    R.readout () m A ≤ profile m A.card

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h' := h (m := 2) (by decide) ∅
  change (1 : ℝ) ≤ profile 2 (∅ : Finset (Fin 2)).card at h'
  norm_num [profile] at h'

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨2, ∅, {(0 : Fin 2)}, ?_⟩
  change ‖∑ k ∈ (∅ : Finset (Fin 2)), root 2 ^ (k : ℕ)‖ ≠
    ‖∑ k ∈ ({(0 : Fin 2)} : Finset (Fin 2)), root 2 ^ (k : ℕ)‖
  simp

def family : Registration arena (type_of% (@norm_root_subset_sum_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_root_subset_sum_le, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_root_subset_sum_le) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.BanachGeometry.FiniteCircularSharpRoot.unit
  realizationName := `Reg.D5.S3.Analytic.BanachGeometry.FiniteCircularSharpRoot.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m A => ‖∑ k ∈ A, root m ^ (k : ℕ)‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.BanachGeometry.FiniteCircularSharpRoot
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.BanachGeometry.FiniteCircularSharpRoot
