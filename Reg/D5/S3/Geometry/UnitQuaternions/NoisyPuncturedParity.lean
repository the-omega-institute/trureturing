import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
open _root_.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
open _root_.D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity (Route pageMass)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev noiseSignature := SingleDependentReadout.signature Experiment (fun e => Fin e.length) (fun _ => ℝ)
def actual : Realization noiseSignature :=
  realize noiseSignature (fun _ e i => measured e i) (fun e => nomatch e)

def erased : Realization noiseSignature :=
  realize noiseSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def w (s : Route 2) : ℝ := if 0∈s then 0 else 1/2
private def input : Experiment := ⟨2,w⟩

private theorem weights (i : Fin 2) : measured input i = if i=0 then 0 else 1 := by
  classical
  have routes : (Finset.univ : Finset (Route 2))={∅,{0},{1},{0,1}} := by decide
  have sum (f : Route 2 → ℝ) : (∑ s, f s) = f ∅ + f {0} + f {1} + f {0,1} := by
    rw [routes]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    ring
  change deletionTV w i = _
  fin_cases i <;> norm_num [deletionTV,w,pageMass,sum]

private theorem depends : ObservationalDependence noiseSignature actual := by
  intro _
  refine ⟨input,(0:Fin 2),(1:Fin 2),?_⟩
  change measured input (0:Fin 2)≠measured input (1:Fin 2)
  rw [weights,weights]
  norm_num

abbrev noiseArena : Arena where
  signature := noiseSignature
  Law observer := ∀ e, noiseLaw e (observer.readout () e)

private theorem erased_fails : ¬noiseArena.Law erased := by
  intro H
  have h := (H input).1 (1:Fin 2)
  change (0:ℝ)=measured input (1:Fin 2) at h
  rw [weights] at h
  norm_num at h

def registrationEvidence : Registration noiseArena (type_of% (@noisy_punctured_parity)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@noisy_punctured_parity, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity noiseArena.Law actual erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@noisy_punctured_parity) (Realization noiseSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.noisy_punctured_parity.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨noiseArena⟩
  objectArena := .source ⟨noiseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source noiseArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize noiseSignature (fun _ e i => measured e i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The state selects which exposure is omitted in the observed deletion law.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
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

end Reg.D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
