import D5.S3.Quantum.AURICOmega.HopfTransport.NativeMomentDisks
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.NativeMomentDisks

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.NativeMomentDisks (balanced_law_disks)
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false
noncomputable section

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def quartic : Unit → ℝ → ℝ := fun _ d => d^4

private def actual : Realization sig :=
  realize sig (fun _ => quartic) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private def law (R : Realization sig) : Prop :=
  ∀ (c d r : ℝ) (_ : 0 ≤ c) (_ : 0 < d) (_ : 0 ≤ r) (_ : c^2 + d^2 = 1),
    let valid := fun w m : ℝ => 0 ≤ (w+m)/4 ∧ 0 ≤ (w-m)/4
    let m₀ := fun y z : ℝ => (d*y-c*z)/d^2
    let m₁ := fun z : ℝ => z/d^2
    ((∀ y z : ℝ, y^2 + z^2 ≤ r^2 → valid (1/2) (m₀ y z) ∧ valid (1/2) (m₁ z)) ↔
      4*r^2 ≤ R.readout () () d) ∧
    ((∀ y z : ℝ, y^2 + z^2 ≤ r^2 → ∃ w : ℝ, valid w (m₀ y z) ∧ valid (1-w) (m₁ z)) ↔
      2*(1+c)*r^2 ≤ d^4)

private abbrev arena : Arena where
  signature := sig
  Law := law

private theorem rejectedFails : ¬ arena.Law rejected := by
  intro h
  have actualAtZero := (balanced_law_disks 0 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1.2 (by norm_num)
  have impossible := (h 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.1
    actualAtZero
  change (4 : ℝ) * 0^2 ≤ -1 at impossible
  norm_num at impossible

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  change (1 : ℝ)^4 ≠ 2^4
  norm_num

def typedEvidence : Registration arena (type_of% @balanced_law_disks) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@balanced_law_disks, rejected, rejectedFails⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedFails
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@balanced_law_disks) (Realization sig) Unit Unit where
  unitName := .str ``typedEvidence "unit"
  realizationName := ``typedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨typedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ => quartic) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.NativeMomentDisks
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.NativeMomentDisks
