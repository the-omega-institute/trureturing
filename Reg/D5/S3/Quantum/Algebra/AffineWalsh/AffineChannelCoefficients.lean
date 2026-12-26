import D5.S3.Quantum.Algebra.AffineWalsh.AffineChannelCoefficients
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineChannelCoefficients

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Matrix

set_option autoImplicit false

noncomputable section

private def origin : Cell := (0, 0, 0)
private def shifted : Cell := (1, 0, 0)

private abbrev projectorSig : Signature :=
  signature Unit (fun _ => Affine) (fun _ => CellMatrix)

private def projectorActual : Realization projectorSig :=
  realize projectorSig (fun _ _ f => forwardAffine f.scale f.shift) (fun e => nomatch e)

private def projectorErased : Realization projectorSig :=
  realize projectorSig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem projectorDepends : ObservationalDependence projectorSig projectorActual := by
  intro _
  let turn : Affine := ⟨(1, 1, 1), shifted⟩
  refine ⟨(), identity, turn, ?_⟩
  change forwardAffine identity.scale identity.shift ≠ forwardAffine turn.scale turn.shift
  intro equal
  exact (by decide +kernel :
    forwardAffine identity.scale identity.shift origin origin ≠
      forwardAffine turn.scale turn.shift origin origin)
    (congrFun (congrFun equal origin) origin)

private def halfIdentity : CellMatrix := (1/2 : ℚ) • (1 : CellMatrix)

private theorem halfIdentitySquare :
    halfIdentity * halfIdentity = (1/4 : ℚ) • (1 : CellMatrix) := by
  unfold halfIdentity
  rw [smul_mul_smul_comm, one_mul]
  norm_num

private theorem identityInvolution : comp identity identity = identity := by
  decide +kernel

private abbrev tracePairArena : Arena where
  signature := projectorSig
  Law O := ∀ (f : Affine), comp f f = identity →
    let P := O.readout () () f
    let plus : CellMatrix := (1/2 : ℚ) • (1 + P)
    let minus : CellMatrix := (1/2 : ℚ) • (1 - P)
    plusᵀ * plus + minusᵀ * minus = 1

private theorem tracePairFails : ¬ tracePairArena.Law projectorErased := by
  intro law
  have bad := law identity identityInvolution
  change ((1/2 : ℚ) • (1 + 0 : CellMatrix))ᵀ * ((1/2 : ℚ) • (1 + 0 : CellMatrix)) +
    ((1/2 : ℚ) • (1 - 0 : CellMatrix))ᵀ * ((1/2 : ℚ) • (1 - 0 : CellMatrix)) = 1 at bad
  simp only [add_zero, sub_zero] at bad
  change halfIdentityᵀ * halfIdentity + halfIdentityᵀ * halfIdentity = 1 at bad
  have symm : halfIdentityᵀ = halfIdentity := by simp [halfIdentity]
  rw [symm, halfIdentitySquare, ← add_smul] at bad
  have entry := congrFun (congrFun bad origin) origin
  norm_num [Matrix.smul_apply] at entry

private abbrev inImageArena : Arena where
  signature := projectorSig
  Law O := ∀ (f : Affine), comp f f = identity →
    let P := O.readout () () f
    let plus : CellMatrix := (1/2 : ℚ) • (1 + P)
    let minus : CellMatrix := (1/2 : ℚ) • (1 - P)
    plus ∈ (affineMonoidAlgebraHom ℚ).range ∧ minus ∈ (affineMonoidAlgebraHom ℚ).range ∧
      plus * plus = plus ∧ minus * minus = minus ∧ plus * minus = 0 ∧ minus * plus = 0

private theorem inImageFails : ¬ inImageArena.Law projectorErased := by
  intro law
  have bad := (law identity identityInvolution).2.2.1
  change ((1/2 : ℚ) • (1 + 0 : CellMatrix)) * ((1/2 : ℚ) • (1 + 0 : CellMatrix)) =
    (1/2 : ℚ) • (1 + 0 : CellMatrix) at bad
  simp only [add_zero] at bad
  change halfIdentity * halfIdentity = halfIdentity at bad
  rw [halfIdentitySquare] at bad
  have entry := congrFun (congrFun bad origin) origin
  norm_num [halfIdentity, Matrix.smul_apply] at entry

private abbrev constantSig : Signature :=
  signature Unit (fun _ => Cell) (fun _ => CellMatrix)

private def constantActual : Realization constantSig :=
  realize constantSig
    (fun _ _ a => forwardAffine (constant a).scale (constant a).shift)
    (fun e => nomatch e)

private def constantErased : Realization constantSig :=
  realize constantSig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev constantFailureArena : Arena where
  signature := constantSig
  Law O := ∀ a : Cell,
    let M := O.readout () () a
    Mᵀ * M ≠ 1

private theorem constantFailureFails : ¬ constantFailureArena.Law constantErased := by
  intro bad
  exact (bad origin) (by change (1 : CellMatrix)ᵀ * 1 = 1; simp)

private theorem constantDepends : ObservationalDependence constantSig constantActual := by
  intro _
  refine ⟨(), origin, shifted, ?_⟩
  change forwardAffine (constant origin).scale (constant origin).shift ≠
    forwardAffine (constant shifted).scale (constant shifted).shift
  intro equal
  exact (by decide +kernel :
    forwardAffine (constant origin).scale (constant origin).shift origin origin ≠
      forwardAffine (constant shifted).scale (constant shifted).shift origin origin)
    (congrFun (congrFun equal origin) origin)

def tracePairFamily : Registration tracePairArena (type_of% @affine_involution_projector_pair) where
  actual := projectorActual
  bridge := Iff.rfl
  variation := ⟨@affine_involution_projector_pair, projectorErased, tracePairFails⟩
  sensitivity := sensitivity tracePairArena.Law projectorActual projectorErased tracePairFails
  dependence := projectorDepends

def tracePairAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affine_involution_projector_pair) (Realization projectorSig) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.affine_involution_projector_pair.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineChannelCoefficients.tracePairFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tracePairArena⟩
  objectArena := .source ⟨tracePairArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source tracePairArena ⟨tracePairFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize projectorSig (fun _ _ f => forwardAffine f.scale f.shift) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineChannelCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def inImageFamily : Registration inImageArena (type_of% @affine_involution_projectors_in_image) where
  actual := projectorActual
  bridge := Iff.rfl
  variation := ⟨@affine_involution_projectors_in_image, projectorErased, inImageFails⟩
  sensitivity := sensitivity inImageArena.Law projectorActual projectorErased inImageFails
  dependence := projectorDepends

def inImageAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affine_involution_projectors_in_image) (Realization projectorSig) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.affine_involution_projectors_in_image.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineChannelCoefficients.inImageFamily
  realizationSource := none
  generated := false
  arena := .source ⟨inImageArena⟩
  objectArena := .source ⟨inImageArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source inImageArena ⟨inImageFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize projectorSig (fun _ _ f => forwardAffine f.scale f.shift) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineChannelCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def constantFailureFamily : Registration constantFailureArena (type_of% @constant_affine_not_trace_preserving) where
  actual := constantActual
  bridge := Iff.rfl
  variation := ⟨@constant_affine_not_trace_preserving, constantErased, constantFailureFails⟩
  sensitivity := sensitivity constantFailureArena.Law constantActual constantErased constantFailureFails
  dependence := constantDepends

def constantFailureAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@constant_affine_not_trace_preserving) (Realization constantSig) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.constant_affine_not_trace_preserving.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineChannelCoefficients.constantFailureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨constantFailureArena⟩
  objectArena := .source ⟨constantFailureArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source constantFailureArena ⟨constantFailureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize constantSig (fun _ _ a => forwardAffine (constant a).scale (constant a).shift) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineChannelCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev integralSig : Signature :=
  signature Unit (fun _ => Affine) (fun _ => Matrix Cell Cell ℤ)

private def integralActual : Realization integralSig :=
  realize integralSig (fun _ _ f => integralForwardAffine f) (fun e => nomatch e)

private def integralErased : Realization integralSig :=
  realize integralSig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev columnArena : Arena where
  signature := integralSig
  Law O := ∀ (coeff : Affine → ℤ) (x : Cell),
    (∑ y, (∑ f, coeff f • O.readout () () f) y x) = ∑ f, coeff f

private def identityCoeff : Affine → ℤ := fun f => if f = identity then 1 else 0

private theorem columnFails : ¬ columnArena.Law integralErased := by
  intro bad
  have h := bad identityCoeff origin
  change (∑ y : Cell, (∑ f : Affine, identityCoeff f • (0 : Matrix Cell Cell ℤ)) y origin) =
    ∑ f, identityCoeff f at h
  simp [identityCoeff] at h

private theorem integralDepends : ObservationalDependence integralSig integralActual := by
  intro _
  let reset := constant shifted
  refine ⟨(), identity, reset, ?_⟩
  change integralForwardAffine identity ≠ integralForwardAffine reset
  intro equal
  exact (by decide +kernel :
    integralForwardAffine identity origin origin ≠ integralForwardAffine reset origin origin)
    (congrFun (congrFun equal origin) origin)

def columnFamily : Registration columnArena (type_of% @affineIntegral_sum_column) where
  actual := integralActual
  bridge := Iff.rfl
  variation := ⟨@affineIntegral_sum_column, integralErased, columnFails⟩
  sensitivity := sensitivity columnArena.Law integralActual integralErased columnFails
  dependence := integralDepends

def columnAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affineIntegral_sum_column) (Realization integralSig) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.affineIntegral_sum_column.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineChannelCoefficients.columnFamily
  realizationSource := none
  generated := false
  arena := .source ⟨columnArena⟩
  objectArena := .source ⟨columnArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source columnArena ⟨columnFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize integralSig (fun _ _ f => integralForwardAffine f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineChannelCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "fn", "fn", "arg", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


universe u

private def reflectionSign (x : Cell) : ℤ := if x = origin then -1 else 1

private def reflection : Matrix Cell Cell ℤ := Matrix.diagonal reflectionSign

private theorem reflectionGram : reflectionᵀ * reflection = 1 := by
  unfold reflection
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, reflectionSign]
    split <;> norm_num
  · simp [Matrix.diagonal_apply, Matrix.one_apply, h]

private def signedErased : Realization integralSig :=
  realize integralSig (fun _ _ _ => reflection) (fun e => nomatch e)

private abbrev signedArena : Arena where
  signature := integralSig
  Law O := ∀ {I : Type u} [Fintype I] (coeff : I → Affine → ℤ)
    (K : I → Matrix Cell Cell ℤ),
    (∀ j, K j = ∑ f, coeff j f • O.readout () () f) →
    (∑ j, (K j)ᵀ * K j = 1) →
    ∃ (j : I) (σ : Equiv.Perm Cell) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
      (∀ y x, K j y x = if y = σ x then sign else 0) ∧
      (∀ k, k ≠ j → K k = 0)

private theorem signedFails : ¬ signedArena.{u}.Law signedErased := by
  intro law
  let coeff : ULift.{u} Unit → Affine → ℤ := fun _ => identityCoeff
  let K : ULift.{u} Unit → Matrix Cell Cell ℤ := fun _ => reflection
  have identifies : ∀ j, K j = ∑ f, coeff j f • signedErased.readout () () f := by
    intro _
    change reflection = ∑ f : Affine, identityCoeff f • reflection
    simp [identityCoeff, ite_smul]
  have gram : ∑ j, (K j)ᵀ * K j = 1 := by
    simp [K, reflectionGram]
  obtain ⟨j, σ, sign, _, entries, _⟩ := law coeff K identifies gram
  have neg : (-1 : ℤ) = sign := by
    have h := entries origin origin
    change reflection origin origin = _ at h
    rw [reflection, Matrix.diagonal_apply_eq, reflectionSign, ite_eq_left rfl] at h
    split at h
    · exact h
    · omega
  have pos : (1 : ℤ) = sign := by
    have hn : shifted ≠ origin := by decide +kernel
    have h := entries shifted shifted
    change reflection shifted shifted = _ at h
    rw [reflection, Matrix.diagonal_apply_eq, reflectionSign, ite_eq_right hn] at h
    split at h
    · exact h
    · omega
  omega

def signedFamily : Registration signedArena.{u} (type_of% @affineIntegral_tracePreserving.{u}) where
  actual := integralActual
  bridge := Iff.rfl
  variation := ⟨@affineIntegral_tracePreserving.{u}, signedErased, signedFails⟩
  sensitivity := sensitivity signedArena.Law integralActual signedErased signedFails
  dependence := integralDepends

def signedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@affineIntegral_tracePreserving.{u}) (Realization integralSig) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.affineIntegral_tracePreserving.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineChannelCoefficients.signedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨signedArena.{u}⟩
  objectArena := .source ⟨signedArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source signedArena.{u} ⟨signedFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize integralSig (fun _ _ f => integralForwardAffine f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineChannelCoefficients
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "body", "arg", "arg", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineChannelCoefficients
