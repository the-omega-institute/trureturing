import D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ


namespace Checker

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ Mat (fun _ => ℚ → ℚ → Prop)

private abbrev observation (_ : signature.Role) (n : ℕ) (B : Mat n) : ℚ → ℚ → Prop :=
  TransferLaw B

private def actual : Realization signature :=
  realize signature observation (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (B : Mat n) (t₁ t₂ : ℤ)
    (C D : Matrix (Fin n) (Fin n) ℤ), TransferChecks B t₁ t₂ C D →
      R.readout () n B t₁ t₂

private theorem zero_checks : TransferChecks (0 : Mat 1) 0 0 0 0 where
  entries := by simp
  symmetric := by simp
  square := by simp
  cube := by simp
  trace := by simp
  traceSquare := by simp

private theorem erased_fails : ¬ arena.Law erased :=
  fun h => h (0 : Mat 1) 0 0 0 0 zero_checks

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, 1, ?_⟩
  intro h
  have law₀ := certify_transfer (0 : Mat 1) 0 0 0 0 zero_checks
  have law₁ : TransferLaw (1 : Mat 1) 0 0 := by
    change TransferLaw (0 : Mat 1) 0 0 at law₀
    rw [show TransferLaw (1 : Mat 1) 0 0 = TransferLaw (0 : Mat 1) 0 0 from
      (congrFun (congrFun h 0) 0).symm]
    exact law₀
  have hh := law₁.2.2.1
  norm_num [Matrix.trace, Fin.sum_univ_one] at hh

def family : Registration arena (type_of% @certify_transfer) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@certify_transfer, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@certify_transfer) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel.certify_transfer.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel.Checker.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observation (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 1
      functionOperand := false
      booleanPredicate := false
      stateOperand := none }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Checker


namespace Endpoint

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Mat 12) (fun _ => ℚ → ℚ → Prop)

private abbrev observation (_ : Unit) (_ : Unit) (B : Mat 12) : ℚ → ℚ → Prop :=
  TransferLaw B

private def actual : Realization signature :=
  realize signature observation (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := R.readout () () endpointScaled 24 288

private theorem erased_fails : ¬ arena.Law erased := id

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), endpointScaled, 0, ?_⟩
  intro h
  have hbad : TransferLaw (0 : Mat 12) 24 288 :=
    Eq.mp (congrFun (congrFun h 24) 288) endpoint_certificate
  have ht := hbad.2.2.1
  norm_num at ht

def family : Registration arena (type_of% @endpoint_certificate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_certificate, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpoint_certificate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel.endpoint_certificate.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel.Endpoint.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observation (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"] }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Endpoint


namespace Tangent

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Mat 36) (fun _ => ℚ → ℚ → Prop)

private abbrev observation (_ : Unit) (_ : Unit) (B : Mat 36) : ℚ → ℚ → Prop :=
  TransferLaw B

private def actual : Realization signature :=
  realize signature observation (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := R.readout () () tangentScaled 144 1728

private theorem erased_fails : ¬ arena.Law erased := id

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), tangentScaled, 0, ?_⟩
  intro h
  have hbad : TransferLaw (0 : Mat 36) 144 1728 :=
    Eq.mp (congrFun (congrFun h 144) 1728) tangent_certificate
  have ht := hbad.2.2.1
  norm_num at ht

def family : Registration arena (type_of% @tangent_certificate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tangent_certificate, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tangent_certificate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel.tangent_certificate.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel.Tangent.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observation (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"] }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Tangent


end Reg.D5.S3.Geometry.UnitQuaternions.HurwitzTransferKernel
