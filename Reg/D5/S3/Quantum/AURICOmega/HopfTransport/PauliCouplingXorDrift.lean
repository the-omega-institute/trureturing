import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingXorDrift

set_option autoImplicit false
noncomputable section

open _root_.D5.S3.TotalVariation.Pinsker (totalVariation)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingXorDrift

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingXorDrift

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ s t => |s - t|) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (s t : ℝ) (_ : 0 ≤ s) (_ : s ≤ 1) (_ : 0 ≤ t) (_ : t ≤ 1),
    let distance := r.readout () s t
    (∃! m, HasMarginals uniformThree uniformThree m ∧ ∀ k, xorWeight m k = xorLine s k) ∧
    (∃! n, HasMarginals uniformThree uniformThree n ∧ ∀ k, xorWeight n k = xorLine t k) ∧
    ∀ m n : JointTable,
      HasMarginals uniformThree uniformThree m →
      HasMarginals uniformThree uniformThree n →
      (∀ k, xorWeight m k = xorLine s k) →
      (∀ k, xorWeight n k = xorLine t k) →
      (totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2)
        (fun ij => n ij.1 ij.2) = distance) ∧
      (totalVariation (xorWeight m) (xorWeight n) = (2 / 3) * distance)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have accepted := xor_lift_drift_spec 0 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have rejectedAtEndpoints := h 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨m, hm, _⟩ := accepted.1
  obtain ⟨n, hn, _⟩ := accepted.2.1
  have aa := (accepted.2.2 m n hm.1 hn.1 hm.2 hn.2).1
  have rr := (rejectedAtEndpoints.2.2 m n hm.1 hn.1 hm.2 hn.2).1
  norm_num [rejected, realize] at aa rr
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, 0, 1, ?_⟩
  change |(0 : ℝ) - 0| ≠ |(0 : ℝ) - 1|
  norm_num

def source : Registration arena (type_of% @xor_lift_drift_spec) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@xor_lift_drift_spec, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@xor_lift_drift_spec) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingXorDrift.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingXorDrift.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ s t => |s - t|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingXorDrift
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingXorDrift
