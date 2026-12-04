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

structure Spaces where
  system : Type u
  environment : Type v
  [systemFinite : Fintype system]
  [systemEq : DecidableEq system]
  [environmentFinite : Fintype environment]
  [environmentEq : DecidableEq environment]
  [systemNonempty : Nonempty system]

attribute [instance] Spaces.systemFinite Spaces.systemEq Spaces.environmentFinite
  Spaces.environmentEq Spaces.systemNonempty

abbrev Assignment (p : Spaces) :=
  Matrix p.system p.system ℂ →ₗ[ℂ]
    Matrix (p.system × p.environment) (p.system × p.environment) ℂ

abbrev signature : Signature where
  Params := Spaces.{u,v}
  State := Assignment
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v} :=
  realize signature (fun _ p F => ∀ ρ : Matrix p.system p.system ℂ, ρ.PosSemidef →
    ρ.trace = 1 → (F ρ).PosSemidef ∧ partialTraceRight (F ρ) = ρ)
    (fun e => nomatch e)

def positiveOnly : Realization signature.{u,v} :=
  realize signature (fun _ p F => ∀ ρ : Matrix p.system p.system ℂ, ρ.PosSemidef →
    ρ.trace = 1 → (F ρ).PosSemidef) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ (p : Spaces) (F : Assignment p), R.readout () p F ↔
    ∃ τ : Matrix p.environment p.environment ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧
      ∀ X, F X = X ⊗ₖ τ

private abbrev point : Spaces.{u,v} where
  system := PUnit.{u+1}
  environment := PUnit.{v+1}

private theorem zeroFails : ¬ actual.readout () point.{u,v} 0 := by
  intro h
  have hh := (h (1 : Matrix (PUnit.{u+1}) (PUnit.{u+1}) ℂ) PosSemidef.one (by simp [point])).2
  have hentry := congrArg (fun A : Matrix (PUnit.{u+1}) (PUnit.{u+1}) ℂ => A PUnit.unit PUnit.unit) hh
  simpa [partialTraceRight, point] using hentry

private theorem actualLaw : arena.{u,v}.Law actual := fun _ F => positive_consistent_assignment_iff_product F

private theorem positiveOnlyFails : ¬ arena.{u,v}.Law positiveOnly := by
  intro hlaw
  apply zeroFails.{u,v}
  apply (actualLaw.{u,v} point 0).mpr
  apply (hlaw point 0).mp
  intro ρ _ _
  exact PosSemidef.zero

private def appendOne : Assignment point.{u,v} where
  toFun X := X ⊗ₖ (1 : Matrix (PUnit.{v+1}) (PUnit.{v+1}) ℂ)
  map_add' _ _ := add_kronecker _ _ _
  map_smul' _ _ := smul_kronecker _ _ _

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨point, appendOne, 0, ?_⟩
  intro he
  apply zeroFails.{u,v}
  apply Eq.mp he
  apply (actualLaw.{u,v} point appendOne).mpr
  exact ⟨1, PosSemidef.one, by simp [point], fun _ => rfl⟩

def source_registration : Registration arena.{u,v}
    (type_of% @positive_consistent_assignment_iff_product.{u,v}) where
  actual := actual
  bridge := by
    constructor
    · intro h p F
      exact @h p.system p.environment _ _ _ _ _ F
    · intro h S E _ _ _ _ _ F
      exact h ⟨S, E⟩ F
  variation := ⟨actualLaw, positiveOnly, positiveOnlyFails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨positiveOnly, ?_, rfl, positiveOnlyFails⟩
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
  readout := some (realize signature.{u,v} (fun _ p F => ∀ ρ : Matrix p.system p.system ℂ,
    ρ.PosSemidef → ρ.trace = 1 → (F ρ).PosSemidef ∧ partialTraceRight (F ρ) = ρ)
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
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Decoherence.PechukasAssignment
