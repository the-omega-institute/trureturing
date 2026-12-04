import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Decoherence.PechukasAssignment
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Quantum.Decoherence.PechukasAssignment

open _root_.D5.S3.Quantum.Decoherence.PechukasAssignment
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceRight)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix
noncomputable section
universe u v

abbrev Spaces := (S : Type u) × Type v

abbrev Assignment (p : Spaces) :=
  Matrix p.1 p.1 ℂ →ₗ[ℂ]
    Matrix (p.1 × p.2) (p.1 × p.2) ℂ

abbrev signature : Signature where
  Params := Spaces.{u,v}
  State := Assignment
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Matrix p.1 p.1 ℂ → Matrix (p.1 × p.2) (p.1 × p.2) ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v} :=
  realize signature (fun _ _ F => fun ρ => F ρ) (fun e => nomatch e)

def eraseJoint : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => fun _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {S : Type u} {E : Type v} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
    [Nonempty S] (F : Matrix S S ℂ →ₗ[ℂ] Matrix (S × E) (S × E) ℂ),
    (∀ ρ : Matrix S S ℂ, ρ.PosSemidef → ρ.trace = 1 →
      (F ρ).PosSemidef ∧ partialTraceRight (R.readout () ⟨S, E⟩ F ρ) = ρ) ↔
    ∃ τ : Matrix E E ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧ ∀ X, F X = X ⊗ₖ τ

private abbrev point : Spaces.{u,v} := ⟨PUnit.{u+1}, PUnit.{v+1}⟩

private theorem actualLaw : arena.{u,v}.Law actual := @positive_consistent_assignment_iff_product.{u,v}

private def appendOne : Assignment point.{u,v} where
  toFun X := X ⊗ₖ (1 : Matrix (PUnit.{v+1}) (PUnit.{v+1}) ℂ)
  map_add' _ _ := add_kronecker _ _ _
  map_smul' _ _ := smul_kronecker _ _ _

private theorem eraseJointFails : ¬ arena.{u,v}.Law eraseJoint := by
  intro h
  have assigned := (h (S := PUnit.{u+1}) (E := PUnit.{v+1}) appendOne).mpr ⟨1, PosSemidef.one, by simp [point], fun _ => rfl⟩
  have marginal := (assigned 1 PosSemidef.one (by simp [point])).2
  have entry := congrArg (fun A : Matrix (PUnit.{u+1}) (PUnit.{u+1}) ℂ => A PUnit.unit PUnit.unit) marginal
  simp [eraseJoint, realize, partialTraceRight, point] at entry

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨point, appendOne, 0, ?_⟩
  intro h
  have entry := congrArg (fun f => f (1 : Matrix (PUnit.{u+1}) (PUnit.{u+1}) ℂ) (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h
  simp [actual, realize, appendOne, point, Matrix.kroneckerMap_apply] at entry

def source_registration : Registration arena.{u,v}
    (type_of% @positive_consistent_assignment_iff_product.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actualLaw, eraseJoint, eraseJointFails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨eraseJoint, ?_, rfl, eraseJointFails⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@positive_consistent_assignment_iff_product.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Decoherence.PechukasAssignment.unit
  realizationName := `Reg.D5.S3.Quantum.Decoherence.PechukasAssignment.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source_registration.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,v} (fun _ _ F => fun ρ => F ρ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.PechukasAssignment
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Decoherence.PechukasAssignment
