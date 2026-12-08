import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics.HalfTraceSquare

open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics
  (trace_mul_self_le_half_trace_sq)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u

private abbrev PairedMatrix (n : Type u) := Matrix (Fin 2 × n) (Fin 2 × n) ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ n : Type u, Fintype n) (fun p => PairedMatrix p.1) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, hn⟩ B =>
    letI := hn
    (B * B).trace) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {n : Type u} [hn : Fintype n]
      (B : PairedMatrix n) (_hB : B.PosSemidef)
      (_hdiag : ∀ y, B (0, y) (0, y) = B (1, y) (1, y))
      (_hpair : ∀ y, B (0, y) (1, y) = 0),
    model.readout () ⟨n, hn⟩ B ≤ B.trace ^ 2 / 2

private abbrev Singleton := ULift.{u} Unit

private theorem identity_trace : (1 : PairedMatrix Singleton.{u}).trace = 2 := by
  norm_num [Matrix.trace_one, Fintype.card_prod]

private theorem rejects_three : ¬ arena.{u}.Law rejected := by
  intro law
  have hpair (y : Singleton.{u}) : (1 : PairedMatrix Singleton.{u}) (0, y) (1, y) = 0 := by
    norm_num [Matrix.one_apply]
  have hb := law (1 : PairedMatrix Singleton.{u}) Matrix.PosSemidef.one
    (fun _ => (Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm) hpair
  change (3 : ℝ) ≤ (1 : PairedMatrix Singleton.{u}).trace ^ 2 / 2 at hb
  norm_num [identity_trace] at hb

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let I : PairedMatrix Singleton.{u} := 1
  refine ⟨⟨Singleton.{u}, inferInstance⟩, I, (2 : ℝ) • I, ?_⟩
  change (I * I).trace ≠ (((2 : ℝ) • I) * ((2 : ℝ) • I)).trace
  norm_num [I, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, identity_trace]

def source : Registration arena.{u} (type_of% @trace_mul_self_le_half_trace_sq.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@trace_mul_self_le_half_trace_sq.{u}, rejected, rejects_three⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual rejected rejects_three
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@trace_mul_self_le_half_trace_sq.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics.trace_mul_self_le_half_trace_sq.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics.HalfTraceSquare.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ ⟨_, hn⟩ B =>
    letI := hn
    (B * B).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end
end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics.HalfTraceSquare

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics.WordCardinality

open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics
  (Word card_word)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout

private abbrev wordSignature : Signature := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization wordSignature :=
  realize wordSignature (fun _ _ n => Fintype.card (Word n)) (fun e => nomatch e)

private def rejected : Realization wordSignature :=
  realize wordSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := wordSignature
  Law model := ∀ n : ℕ, model.readout () () n = 2 ^ n

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro law
  have bad := law 0
  change (0 : ℕ) = 2 ^ 0 at bad
  norm_num at bad

private theorem dependence : ObservationalDependence wordSignature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change Fintype.card (Word 0) ≠ Fintype.card (Word 1)
  rw [card_word, card_word]
  decide

def source : Registration arena (type_of% @card_word) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨card_word, rejected, rejects_zero⟩
  sensitivity := sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@card_word) (Realization wordSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics.card_word.audit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics.WordCardinality.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordSignature (fun _ _ n => Fintype.card (Word n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitProductStatistics.WordCardinality
