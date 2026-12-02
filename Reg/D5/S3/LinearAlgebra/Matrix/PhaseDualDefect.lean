import LeanInformationAuditInterface.Contract.Registration
import D5.S3.LinearAlgebra.Matrix.PhaseDualDefect
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.LinearAlgebra.Matrix.PhaseDualDefect
open _root_.D5.S3.LinearAlgebra.Matrix.PhaseDualDefect
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

open Finset

open _root_.Matrix
open scoped ComplexOrder

abbrev trialSig : Signature := SingleDependentReadout.signature ℕ Vec Vec
def trialActual : Realization trialSig := realize trialSig (fun _ _ x => x) (fun e => nomatch e)
def trialErased : Realization trialSig := realize trialSig (fun _ _ _ => 0) (fun e => nomatch e)
private theorem trialDependence : ObservationalDependence trialSig trialActual := by
  intro _
  refine ⟨1,0,1,?_⟩
  change (0 : Vec 1) ≠ 1
  exact zero_ne_one

abbrev trialArena : Arena where
  signature := trialSig
  Law R := ∀ {n : ℕ} [NeZero n] (B : Mat n) (_hB : B.PosDef),
    ∃ z x : Vec n, phase z ∧ x ≠ 0 ∧
      (∀ u, phase u → energy B⁻¹ u ≤ energy B⁻¹ z) ∧
      (∀ y : Vec n, mass y ^ 2 ≤ energy B⁻¹ z * energy B (R.readout () n y)) ∧
      mass x ^ 2 = energy B⁻¹ z * energy B x

private theorem trialFails : ¬ trialArena.Law trialErased := by
  intro h
  obtain ⟨_, _, _, _, _, bound, _⟩ := h (1 : Mat 1) Matrix.PosDef.one
  have bad := bound (fun _ => 1)
  norm_num [trialErased, realize, energy, mass, dotProduct, mulVec, Pi.zero_apply] at bad
  have ez : (0 : Vec 1) 0 = (0:ℂ) := rfl
  norm_num [ez] at bad

def trialEvidence : Registration trialArena (type_of% (@phase_duality)) where
  actual := trialActual
  bridge := Iff.rfl
  variation := ⟨@phase_duality,trialErased,trialFails⟩
  sensitivity := SingleDependentReadout.sensitivity trialArena.Law trialActual trialErased trialFails
  dependence := trialDependence

def trialRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@phase_duality) (Realization trialSig) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.PhaseDualDefect.phase_duality.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.PhaseDualDefect.trialEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨trialArena⟩
  objectArena := .source ⟨trialArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source trialArena ⟨trialEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize trialSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the trial.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.PhaseDualDefect
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","arg","body","arg","body","arg","arg","arg","fn","arg","body","arg","arg","arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev probeSig : Signature := SingleDependentReadout.signature ℕ Vec Vec
def probeActual : Realization probeSig := realize probeSig (fun _ _ x => x) (fun e => nomatch e)
def probeErased : Realization probeSig := realize probeSig (fun _ _ _ => 0) (fun e => nomatch e)
private theorem probeDependence : ObservationalDependence probeSig probeActual := by
  intro _
  refine ⟨1,0,1,?_⟩
  change (0 : Vec 1) ≠ 1
  exact zero_ne_one

abbrev probeArena : Arena where
  signature := probeSig
  Law R := ∀ {n : ℕ} [NeZero n] (B : Mat n) (_hB : B.PosDef) (_diag : ∀ i, B i i = 1),
    ∃ z : Vec n, phase z ∧ (∀ u, phase u → energy B⁻¹ u ≤ energy B⁻¹ (R.readout () n z)) ∧
      IsGreatest {r : ℝ | ∃ C : Mat n, C.PosSemidef ∧ (B-C).PosSemidef ∧
        (∀ i, C i i = (r:ℂ)) ∧ ∃ x : Vec n, x ≠ 0 ∧ C *ᵥ x = 0} (1 - 1 / energy B⁻¹ z)

private theorem probeFails : ¬ probeArena.Law probeErased := by
  intro h
  obtain ⟨_, _, bound, _⟩ := h (1 : Mat 1) Matrix.PosDef.one (by simp)
  have bad := bound (fun _ => 1) (by simp [phase])
  norm_num [probeErased, realize, energy, dotProduct, mulVec, Pi.zero_apply] at bad
  have ez : (0 : Vec 1) 0 = (0:ℂ) := rfl
  norm_num [ez] at bad

def probeEvidence : Registration probeArena (type_of% (@defect_bound)) where
  actual := probeActual
  bridge := Iff.rfl
  variation := ⟨@defect_bound,probeErased,probeFails⟩
  sensitivity := SingleDependentReadout.sensitivity probeArena.Law probeActual probeErased probeFails
  dependence := probeDependence

def probeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@defect_bound) (Realization probeSig) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.PhaseDualDefect.defect_bound.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.PhaseDualDefect.probeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨probeArena⟩
  objectArena := .source ⟨probeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source probeArena ⟨probeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize probeSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the probe.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.PhaseDualDefect
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","arg","body","arg","fn","arg","body","body","arg","arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.LinearAlgebra.Matrix.PhaseDualDefect
