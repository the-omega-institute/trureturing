import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.WernerPauliCoupling

/-! Source-bound audit of the sharp lower endpoint in the Werner interval. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.WernerPauliCoupling

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.WernerPauliCoupling

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ d => max (-(1:ℝ)/3) (2*d-1)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout := ∀ (c d t : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ),
    c ≤ d → -c ≤ d → 2*d ≤ 1+c → R.transpose * R = 1 →
    ((∃ m, HasPauliMarginals ((1+c+2*d)/4) ((1-c)/4) ((1+c-2*d)/4) m ∧
      R * singletTensor m * R.transpose = (-t) • 1) ↔
      readout.readout () () d ≤ t ∧ t ≤ 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hR : (1 : Matrix (Fin 3) (Fin 3) ℝ).transpose * 1 = 1 := by simp
  have h₀ := (exists_hopfWernerTensor_iff 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) hR).2 (by norm_num)
  have h₁ := (h 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) hR).1 h₀
  change (2 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 at h₁
  norm_num at h₁

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change max (-(1:ℝ)/3) (2*0-1) ≠ max (-(1:ℝ)/3) (2*1-1)
  norm_num

def source : Registration arena (type_of% @exists_hopfWernerTensor_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_hopfWernerTensor_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_hopfWernerTensor_iff) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.WernerPauliCoupling.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.WernerPauliCoupling.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => max (-(1:ℝ)/3) (2*d-1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.WernerPauliCoupling
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.WernerPauliCoupling
