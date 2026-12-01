import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Ring.ULift
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.PowerSeries.SchmidtCorrelationEndpoints

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.PowerSeries.SchmidtCorrelationEndpoints

open LeanInformationAudit SchmidtCorr
open _root_.D5.S3.ConceptDynamics.InformationEscape
open DependentFamily

noncomputable section

private def integerValues : Set ℝ :=
  {x | ∃ C : PowerSeries ℤ, PowerSeries.constantCoeff C = 1 ∧
    PaperFiniteValue (PowerSeries.map (Int.castRingHom ℝ) C) x}

def endpointSignature : DependentFamily.Signature where
  Params := Unit
  State := fun _ => PowerSeries ℚ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => PowerSeries ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def endpointArena : DependentFamily.Arena where
  signature := endpointSignature
  Law := fun R => Endpoint {x : ℝ | ∃ C : PowerSeries ℚ, PowerSeries.constantCoeff C ≠ 0 ∧
      PaperFiniteValue (R.readout () () C) x} ∧ Endpoint integerValues

private def rejectedEndpoint : DependentFamily.Realization endpointSignature :=
  DependentFamily.realize endpointSignature (fun _ _ _ => (0 : PowerSeries ℝ)) (fun e => nomatch e)

private theorem rejectedEndpoint_law : ¬ endpointArena.Law rejectedEndpoint := by
  intro h
  obtain ⟨x, ⟨C, hC, hvalue⟩, _⟩ := h.1.2.2.2.1 threshold
  obtain ⟨hdenom, _⟩ := hvalue
  have hzero : paperDenominator (0 : PowerSeries ℝ) (0 + 1) ≠ 0 := hdenom 0
  simp [paperDenominator] at hzero

def endpointFamilyRegistration :
    DependentFamily.Registration endpointArena (type_of% (@question_5_86_original)) where
  actual := DependentFamily.realize endpointSignature
    (fun _ _ C => PowerSeries.map (Rat.castHom ℝ) C) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨question_5_86_original, rejectedEndpoint, rejectedEndpoint_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejectedEndpoint, ?_, rfl, rejectedEndpoint_law⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), (0 : PowerSeries ℚ), (1 : PowerSeries ℚ), ?_⟩
    change PowerSeries.map (Rat.castHom ℝ) 0 ≠ PowerSeries.map (Rat.castHom ℝ) 1
    simp

def endpointRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@question_5_86_original) (DependentFamily.Realization endpointSignature) Type Unit where
  unitName := `SchmidtCorr.question_5_86_original.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.PowerSeries.SchmidtCorrelationEndpoints.endpointFamilyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena⟩
  objectArena := .source ⟨endpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena ⟨endpointFamilyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize endpointSignature (fun _ _ C => PowerSeries.map (Rat.castHom ℝ) C)
    (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PowerSeries.SchmidtCorrelationEndpoints
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "arg", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def triangleSignature : Signature where
  Params := Unit
  State := fun _ => ℤ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Matrix ℕ ℕ ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

def triangleArena : DependentFamily.Arena where
  signature := triangleSignature
  Law R :=
    (∀ i j, 0 ≤ R.readout () () (2 : ℤ) i j) ∧
    (∀ i, kernel (2 : ℤ) i i = 1) ∧
    (∀ i j, i < j → kernel (2 : ℤ) i j = 0) ∧
    (∀ i j, i < j → kernel (-2 : ℤ) i j = 0)

private def rejectedTriangle : Realization triangleSignature :=
  realize triangleSignature (fun _ _ _ _ _ => -1) (fun e => nomatch e)

private theorem rejectedTriangle_law : ¬ triangleArena.Law rejectedTriangle := by
  intro h
  have hf : (0 : ℤ) ≤ -1 := h.1 (0 : ℕ) 0
  omega

def triangleFamilyRegistration :
    Registration triangleArena (type_of% (@kernel_nonneg_unit_triangular)) where
  actual := realize triangleSignature (fun _ _ a => kernel a) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨kernel_nonneg_unit_triangular, rejectedTriangle, rejectedTriangle_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejectedTriangle, ?_, rfl, rejectedTriangle_law⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), (0 : ℤ), (1 : ℤ), ?_⟩
    change kernel (0 : ℤ) ≠ kernel (1 : ℤ)
    intro h
    have hf := congrArg (fun M : Matrix ℕ ℕ ℤ => M 1 0) h
    norm_num [kernel, Matrix.one_apply, Matrix.single_apply] at hf

def triangleRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@kernel_nonneg_unit_triangular) (Realization triangleSignature) Type Unit where
  unitName := `SchmidtCorr.kernel_nonneg_unit_triangular.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.PowerSeries.SchmidtCorrelationEndpoints.triangleFamilyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨triangleArena⟩
  objectArena := .source ⟨triangleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source triangleArena ⟨triangleFamilyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (realize triangleSignature (fun _ _ a => kernel a) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PowerSeries.SchmidtCorrelationEndpoints
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

universe u

def inverseSignature : Signature where
  Params := Σ R : Type u, Ring R
  State := fun p => p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ p => Matrix ℕ ℕ p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def inverseArena : DependentFamily.Arena where
  signature := inverseSignature.{u}
  Law F := ∀ {R : Type u} [r : Ring R] (N : ℕ),
    leading (F.readout () ⟨R, r⟩ (2 : R)) N * leading (kernel (-2 : R)) N = 1 ∧
    leading (kernel (-2 : R)) N * leading (kernel (2 : R)) N = 1

private def rejectedInverse : Realization inverseSignature.{u} :=
  realize inverseSignature (fun _ p _ _ _ => letI := p.2; (0 : p.1)) (fun e => nomatch e)

private theorem rejectedInverse_law : ¬ inverseArena.{u}.Law rejectedInverse := by
  intro h
  have hzero := (@h (ULift.{u} ℤ) inferInstance 1).1
  have hf : (0 : Matrix (Fin 1) (Fin 1) (ULift.{u} ℤ)) *
      leading (kernel (-2 : ULift.{u} ℤ)) 1 = 1 := hzero
  rw [zero_mul] at hf
  exact zero_ne_one hf

def inverseFamilyRegistration :
    Registration inverseArena.{u} (type_of% (@leading_inverse.{u})) where
  actual := realize inverseSignature (fun _ p a => letI := p.2; kernel a)
    (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@leading_inverse.{u}, rejectedInverse, rejectedInverse_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejectedInverse, ?_, rfl, rejectedInverse_law⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} ℤ, inferInstance⟩, (0 : ULift.{u} ℤ), (1 : ULift.{u} ℤ), ?_⟩
    change kernel (0 : ULift.{u} ℤ) ≠ kernel (1 : ULift.{u} ℤ)
    intro h
    have hf := congrArg (fun M : Matrix ℕ ℕ (ULift.{u} ℤ) => M 1 0) h
    simp [kernel] at hf

def inverseRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, u+1, u, 0, u, 0, 0}
      (@leading_inverse.{u}) (Realization inverseSignature.{u}) (Type u) Unit where
  unitName := `SchmidtCorr.leading_inverse.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.PowerSeries.SchmidtCorrelationEndpoints.inverseFamilyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨inverseArena.{u}⟩
  objectArena := .source ⟨inverseArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source inverseArena.{u} ⟨inverseFamilyRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (realize inverseSignature
    (fun _ p a => letI := p.2; kernel a) (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PowerSeries.SchmidtCorrelationEndpoints
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.PowerSeries.SchmidtCorrelationEndpoints
