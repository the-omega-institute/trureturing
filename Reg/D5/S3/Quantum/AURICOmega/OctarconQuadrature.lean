import D5.S3.Quantum.AURICOmega.OctarconQuadrature
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.OctarconQuadrature
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.OctarconQuadrature

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℚ)

private abbrev arena : Arena where
  signature := signature
  Law r := (∃ x : Fin 64 → ℚ, (∀ j ≤ 7, (∑ i, x i ^ j) = 64 * r.readout () () j) ∧
      ∀ i, x i ^ 2 ≤ 7) ∧
    ¬ (∃ x : Fin 64 → ℚ, ∀ j ≤ 8, (∑ i, x i ^ j) = 64 * r.readout () () j)

private def actual : Realization signature :=
  realize signature (fun _ _ j => target j) (fun e => nomatch e)
private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)
private theorem erased_fails : ¬ arena.Law erased := by
  rintro ⟨⟨x, hx, _⟩, _⟩
  have h := hx 0 (by decide)
  change (∑ i, x i ^ 0) = 64 * (0 : ℚ) at h
  simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h
private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change target 0 ≠ target 1
  norm_num [target]

def source : Registration arena (type_of% (@sharp_single_mode_degree)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_single_mode_degree, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_single_mode_degree) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.OctarconQuadrature.sharp_single_mode_degree.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.OctarconQuadrature.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ j => target j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.OctarconQuadrature
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Quantum.AURICOmega.OctarconQuadrature
