import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.SkewPhaseChannel

/-! Source-bound audit of the trace equality in the axial-skew channel specification. -/

open Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.ActualPureQubitCostInfimum (bloch)
open _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf.MatrixMap
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.SkewPhaseChannel

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.SkewPhaseChannel

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => Qubit) (fun _ => ℂ)

def actual : Realization signature :=
  realize signature (fun _ p A => (skewMap p.1 p.2 A).trace) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (c w : ℝ) (A : Qubit),
    ((skewMap c w).IsCompletelyPositive ↔
      -1/3 ≤ c ∧ c ≤ 1 ∧ 4*w^2 ≤ (1-c)*(1+3*c)) ∧
    r.readout () ⟨c, w⟩ A = A.trace ∧
    bloch (skewMap c w A) =
      WithLp.toLp 2 ![c * (bloch A) 0 - w * (bloch A) 1,
        w * (bloch A) 0 + c * (bloch A) 1, c * (bloch A) 2]

private theorem trace_one_ne_zero : ((1 : Qubit).trace) ≠ 0 := by
  norm_num [Matrix.trace, Fin.sum_univ_two]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact trace_one_ne_zero ((h 0 0 1).2.1.symm)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨0, 0⟩, 1, 0, ?_⟩
  change (skewMap 0 0 (1 : Qubit)).trace ≠ (skewMap 0 0 (0 : Qubit)).trace
  rw [(skewMap_spec 0 0 1).2.1, (skewMap_spec 0 0 0).2.1, Matrix.trace_zero]
  exact trace_one_ne_zero

def source : Registration arena (type_of% @skewMap_spec) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@skewMap_spec, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@skewMap_spec) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.SkewPhaseChannel.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.SkewPhaseChannel.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A => (skewMap p.1 p.2 A).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.SkewPhaseChannel
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.SkewPhaseChannel
