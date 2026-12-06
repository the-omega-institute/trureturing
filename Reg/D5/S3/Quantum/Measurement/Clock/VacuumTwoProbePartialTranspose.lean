import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Measurement.Clock.VacuumTwoProbePartialTranspose

/-! Dependence of the common drive test on the controlled phase. -/
noncomputable section
namespace Reg.D5.S3.Quantum.Measurement.Clock.VacuumTwoProbePartialTranspose

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.Clock.VacuumTwoProbePartialTranspose
open Complex
open _root_.D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)

abbrev sig : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization sig := realize sig (fun _ _ f => f) (fun e => nomatch e)
def discardPhase : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law Q :=
    ∀ (N M a b phi : ℝ) (hN : 0≤N) (hM : 0≤M) (gram : a^2+b^2≤N*M),
    (Negative (partialTranspose (density N M a b phi)) ↔
      Real.sinh (N/2)*Real.sinh (M/2)<Real.sin (phi/2)^2+Real.sinh (a/2)^2) ∧
    ((∃ t : ℝ, 0<t ∧ Negative (partialTranspose (density (t*N) (t*M) (t*a) (t*b) (t*phi)))) ↔
      N*M<(Q.readout () () phi)^2+a^2)

private theorem discardPhase_fails : ¬arena.Law discardPhase := by
  intro h
  have hreal := (classification 1 1 0 0 2 (by norm_num) (by norm_num) (by norm_num)).2.mpr (by norm_num)
  have hbad := (h 1 1 0 0 2 (by norm_num) (by norm_num) (by norm_num)).2.mp hreal
  change (1:ℝ)*1<0^2+0^2 at hbad
  norm_num at hbad

def family : Registration arena (arena.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classification, discardPhase, discardPhase_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨discardPhase, fun j h => (h (Subsingleton.elim j i)).elim, rfl, discardPhase_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (0:ℝ) ≠ 1
    norm_num

def phaseRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@classification) (Realization sig) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Clock.VacuumTwoProbePartialTranspose.classification.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Clock.VacuumTwoProbePartialTranspose.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ d => d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Clock.VacuumTwoProbePartialTranspose
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","arg","arg","arg","fn","arg","fn","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Clock.VacuumTwoProbePartialTranspose
