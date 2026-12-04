import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity
open _root_.D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev cubeSignature := SingleDependentReadout.signature Experiment (fun _ => Bool) (fun S => Route S.length → ℝ)

def measured : Realization cubeSignature :=
  realize cubeSignature (fun _ S page => experimentRead S page) (fun e => nomatch e)

def erased : Realization cubeSignature :=
  realize cubeSignature (fun _ _ _ _ => 1) (fun e => nomatch e)

private def input : Experiment := ⟨1,fun s => if s=∅ then 1 else 0⟩

private theorem depends : ObservationalDependence cubeSignature measured := by
  intro _
  refine ⟨input,false,true,?_⟩
  intro eq
  have h := congrFun eq ∅
  change pageMass input.masses false ∅ = pageMass input.masses true ∅ at h
  change (if (∅ : Route 1)=∅ then (1:ℝ) else 0) =
    (if (∅ : Route 1)ᶜ=∅ then (1:ℝ) else 0) at h
  norm_num at h

abbrev cubeArena : Arena where
  signature := cubeSignature
  Law observer := ∀ e : Experiment, cubeLaw e.masses (observer.readout () e)

private theorem erased_fails : ¬cubeArena.Law erased := by
  intro H
  have disjoint := (((H ⟨1,@weight 1⟩).2.2.2 rfl (by decide)).2.2.2 (by decide)) ∅
  change (1:ℝ)*1=0 at disjoint
  norm_num at disjoint

def registrationEvidence : Registration cubeArena (type_of% (@bilateral_punctured_parity)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@bilateral_punctured_parity, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity cubeArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bilateral_punctured_parity) (Realization cubeSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity.bilateral_punctured_parity.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cubeArena⟩
  objectArena := .source ⟨cubeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubeArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cubeSignature (fun _ S page => experimentRead S page) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The state selects the spin page of the weighted exposure cube.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace ToggleReadout

abbrev signature := SingleDependentReadout.signature ℕ Fin (fun m => Route m → Route m)

def actual : Realization signature :=
  realize signature (fun _ _ i => toggle i) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law q := ∀ {m : ℕ} (i : Fin m), Function.Involutive (q.readout () m i)

private theorem depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨2, 0, 1, ?_⟩
  intro h
  have eq := congrFun h (∅ : Route 2)
  change toggle (0 : Fin 2) ∅ = toggle (1 : Fin 2) ∅ at eq
  simp [toggle] at eq

private theorem erasedFails : ¬arena.Law erased := by
  intro law
  have eq := law (0 : Fin 1) ({0} : Route 1)
  change (∅ : Route 1) = {0} at eq
  simp at eq

def evidence : Registration arena (type_of% (@toggleInv)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@toggleInv, erased, erasedFails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erasedFails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@toggleInv) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity.toggleInv.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity.ToggleReadout.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ i => toggle i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ToggleReadout

end Reg.D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity
