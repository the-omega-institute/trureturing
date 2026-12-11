import D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin

open _root_.D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit Matrix
open scoped Matrix Quaternion

abbrev EndpointSignature := SingleDependentReadout.signature Unit (fun _ => ℍ[ℝ])
  (fun _ => ℍ[ℝ])

def endpoint : Realization EndpointSignature :=
  realize EndpointSignature (fun _ _ c => c) (fun e => nomatch e)

private def i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
private def j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
private def k : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- Replace the observed endpoint with a fixed unit station. -/
def erasedEndpoint : Realization EndpointSignature :=
  realize EndpointSignature (fun _ _ _ => i) (fun e => nomatch e)

private theorem norm_i : Quaternion.normSq i = 1 := by norm_num [i, Quaternion.normSq_def']
private theorem norm_j : Quaternion.normSq j = 1 := by norm_num [j, Quaternion.normSq_def']
private theorem norm_k : Quaternion.normSq k = 1 := by norm_num [k, Quaternion.normSq_def']

private theorem volume_k : orientedVolume i j k = 1 := by
  change ![0, 0, 1] ⬝ᵥ (![1, 0, 0] ⨯₃ ![0, 1, 0]) = (1 : ℝ)
  norm_num [vec3_dotProduct, cross_apply]

private theorem volume_i : orientedVolume i j i = 0 := by
  change ![1, 0, 0] ⬝ᵥ (![1, 0, 0] ⨯₃ ![0, 1, 0]) = (0 : ℝ)
  norm_num [vec3_dotProduct, cross_apply]

private theorem endpoint_depends : ObservationalDependence EndpointSignature endpoint := by
  intro _
  refine ⟨(), i, k, ?_⟩
  change i ≠ k
  intro h
  have h' := congrArg Quaternion.imI h
  norm_num [i, k] at h'

abbrev signedArena : Arena where
  signature := EndpointSignature
  Law R := ∀ a b c : ℍ[ℝ], Quaternion.normSq a = 1 → Quaternion.normSq b = 1 →
    Quaternion.normSq c = 1 → 0 < 1 + b.re →
    axialDot (rawReturn a b c) c = 2 * (1 + c.re) * orientedVolume a b (R.readout () () c)

private theorem signed_rejects_erasure : ¬signedArena.Law erasedEndpoint := by
  intro law
  have positive : 0 < 1 + j.re := by norm_num [j]
  have h := law i j k norm_i norm_j norm_k positive
  change axialDot (rawReturn i j k) k = 2 * (1 + k.re) * orientedVolume i j i at h
  rw [raw_axialDot i j k norm_i norm_j norm_k positive, volume_k, volume_i] at h
  norm_num [k] at h

def signedEvidence : Registration signedArena (type_of% @raw_axialDot) where
  actual := endpoint
  bridge := Iff.rfl
  variation := ⟨@raw_axialDot, erasedEndpoint, signed_rejects_erasure⟩
  sensitivity :=
    SingleDependentReadout.sensitivity signedArena.Law endpoint erasedEndpoint signed_rejects_erasure
  dependence := endpoint_depends

def signedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_axialDot) (Realization EndpointSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin.raw_axialDot.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin.signedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨signedArena⟩
  objectArena := .source ⟨signedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source signedArena ⟨signedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EndpointSignature (fun _ _ c => c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev normArena : Arena where
  signature := EndpointSignature
  Law R := ∀ a b c : ℍ[ℝ], Quaternion.normSq a = 1 → Quaternion.normSq b = 1 →
    Quaternion.normSq c = 1 → Quaternion.normSq (rawReturn a b c) =
      16 * (1 + c.re) * (1 + a.re) * (1 + overlap a b) * (1 + overlap b (R.readout () () c))

private theorem norm_rejects_erasure : ¬normArena.Law erasedEndpoint := by
  intro law
  have h := law i j j norm_i norm_j norm_j
  change Quaternion.normSq (rawReturn i j j) =
    16 * (1 + j.re) * (1 + i.re) * (1 + overlap i j) * (1 + overlap j i) at h
  rw [rawReturn_normSq i j j norm_i norm_j norm_j] at h
  norm_num [overlap, Quaternion.re_mul, i, j] at h

def normEvidence : Registration normArena (type_of% @rawReturn_normSq) where
  actual := endpoint
  bridge := Iff.rfl
  variation := ⟨@rawReturn_normSq, erasedEndpoint, norm_rejects_erasure⟩
  sensitivity :=
    SingleDependentReadout.sensitivity normArena.Law endpoint erasedEndpoint norm_rejects_erasure
  dependence := endpoint_depends

def normAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rawReturn_normSq) (Realization EndpointSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin.rawReturn_normSq.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin.normEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨normArena⟩
  objectArena := .source ⟨normArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source normArena ⟨normEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EndpointSignature (fun _ _ c => c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev squareArena : Arena where
  signature := EndpointSignature
  Law R := ∀ a b c : ℍ[ℝ], Quaternion.normSq a = 1 → Quaternion.normSq b = 1 →
    Quaternion.normSq c = 1 → 0 < 1 + a.re → 0 < 1 + b.re → 0 < 1 + c.re → c.re < 1 →
    0 < 1 + overlap a b → 0 < 1 + overlap b c →
    axialComponent a b c ^ 2 *
      (4 * (1 - c.re) * (1 + a.re) * (1 + overlap a b) * (1 + overlap b c)) =
      orientedVolume a b (R.readout () () c) ^ 2

private theorem square_rejects_erasure : ¬squareArena.Law erasedEndpoint := by
  intro law
  have pos_i : 0 < 1 + i.re := by norm_num [i]
  have pos_j : 0 < 1 + j.re := by norm_num [j]
  have pos_k : 0 < 1 + k.re := by norm_num [k]
  have lt_k : k.re < 1 := by norm_num [k]
  have pos_ij : 0 < 1 + overlap i j := by norm_num [overlap, Quaternion.re_mul, i, j]
  have pos_jk : 0 < 1 + overlap j k := by norm_num [overlap, Quaternion.re_mul, j, k]
  have h := law i j k norm_i norm_j norm_k pos_i pos_j pos_k lt_k pos_ij pos_jk
  change axialComponent i j k ^ 2 *
    (4 * (1 - k.re) * (1 + i.re) * (1 + overlap i j) * (1 + overlap j k)) =
    orientedVolume i j i ^ 2 at h
  rw [axialComponent_sq_mul i j k norm_i norm_j norm_k pos_i pos_j pos_k lt_k pos_ij pos_jk,
    volume_k, volume_i] at h
  norm_num at h

def squareEvidence : Registration squareArena (type_of% @axialComponent_sq_mul) where
  actual := endpoint
  bridge := Iff.rfl
  variation := ⟨@axialComponent_sq_mul, erasedEndpoint, square_rejects_erasure⟩
  sensitivity :=
    SingleDependentReadout.sensitivity squareArena.Law endpoint erasedEndpoint square_rejects_erasure
  dependence := endpoint_depends

def squareAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@axialComponent_sq_mul) (Realization EndpointSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin.axialComponent_sq_mul.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin.squareEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨squareArena⟩
  objectArena := .source ⟨squareArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source squareArena ⟨squareEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize EndpointSignature (fun _ _ c => c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin
