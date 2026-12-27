import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.LinearGroups.PlaneClosedGroups
import Reg.Support.DependentFamily

/-! Source-bound audit of the theorem on connected orthogonal groups with plane-closed Lie
algebra. -/

namespace Reg.D5.S3.Quantum.Analysis.LinearGroups.PlaneClosedGroups

open _root_.D5.S3.Quantum.Analysis.LinearGroups.PlaneClosedGroups
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Algebra.PlaneClosedLie.Classification
open _root_.D5.S3.Algebra.PlaneClosedLie.CompactForm
open _root_.D5.S3.Quantum.Analysis.LinearGroups.OneParameterGenerators
open scoped Quaternion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section
universe u v

attribute [local instance] LieRing.ofAssociativeRing

/-! ## The algebra `su(2)` is not abelian -/

/-- A real Lie algebra with zero bracket is not `su(2)`. -/
theorem not_su2_of_abelian {L : Type*} [LieRing L] [LieAlgebra ℝ L] (h : ∀ X Y : L, ⁅X, Y⁆ = 0) :
    ¬ Nonempty (L ≃ₗ⁅ℝ⁆ su2) := by
  intro he
  obtain ⟨-, -, b, h01, -, -⟩ := threeDimensionalSimple_real.1.mp he
  exact b.ne_zero 2 (h01.symm.trans (h _ _))

/-- The trivial homomorphism on the trivial group is injective. -/
theorem trivial_injective {H : Type*} [Group H] :
    Function.Injective (1 : PUnit.{u + 1} →* H) := fun _ _ _ => Subsingleton.elim _ _

/-- The quaternion `i` in an arbitrary universe. -/
def quatI : ULift.{v} ℍ[ℝ] := ⟨⟨0, 1, 0, 0⟩⟩

/-- The quaternion `j` in an arbitrary universe. -/
def quatJ : ULift.{v} ℍ[ℝ] := ⟨⟨0, 0, 1, 0⟩⟩

/-- The quaternions `i` and `j` do not commute. -/
theorem lie_quatI_quatJ_ne : ⁅quatI.{v}, quatJ.{v}⁆ ≠ 0 := by
  intro h
  have h1 := congrArg (fun q : ULift.{v} ℍ[ℝ] => q.down.imK) h
  rw [Ring.lie_def] at h1
  simp [quatI, quatJ] at h1

/-! ## `planeClosed_group_tfae`: the bracket in the abelian alternative -/
namespace Bracket

set_option linter.checkUnivs false in
/-- The bracket `⁅X, Y⁆` as a function of `Y`. -/
abbrev signature : Signature where
  Params := Σ A : Type v, Σ _ : NormedRing A, A
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{v} :=
  realize signature (fun _ p Y => letI := p.2.1; ⁅p.2.2, Y⁆)
    (fun e => nomatch e)

/-- The constant value `1`. -/
def rejected : Realization signature.{v} :=
  realize signature (fun _ p _ => letI := p.2.1; 1)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The statement of `planeClosed_group_tfae` with the selected value replaced by the readout. -/
abbrev arena : Arena where
  signature := signature.{v}
  Law r := ∀ {G : Type u} [TopologicalSpace G] [Group G] {n : ℕ} [IsTopologicalGroup G]
    [LocallyCompactSpace G] [PreconnectedSpace G] (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ)
    (_ : Continuous ρ) (_ : Function.Injective ρ) {A : Type v} [iA : NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (σ : G →* Aˣ) (hσ : Continuous σ)
    (hσi : Function.Injective σ),
    [PlaneClosed ℝ (generatorSubalgebra σ hσ hσi),
      (∀ X ∈ generatorSubalgebra σ hσ hσi, ∀ Y ∈ generatorSubalgebra σ hσ hσi,
          r.readout () ⟨A, iA, X⟩ Y = 0) ∨
        Nonempty (generatorSubalgebra σ hσ hσi ≃ₗ⁅ℝ⁆ su2),
      (∀ a b : G, a * b = b * a) ∨ Nonempty (G ≃ₜ* unitary ℍ[ℝ]) ∨
        Nonempty (G ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ)].TFAE ∧
    (Nonempty (generatorSubalgebra σ hσ hσi ≃ₗ⁅ℝ⁆ su2) ↔ Nonempty (G ≃ₜ* unitary ℍ[ℝ]) ∨
      Nonempty (G ≃ₜ* Matrix.specialOrthogonalGroup (Fin 3) ℝ))

/-- The trivial group is commutative, its Lie algebra is not `su(2)`, and `1` is not zero. -/
theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have h1 := (h (1 : PUnit.{u + 1} →* Matrix.orthogonalGroup (Fin 0) ℝ) continuous_const
    trivial_injective (1 : PUnit.{u + 1} →* (ULift.{v} ℝ)ˣ) continuous_const trivial_injective).1
  rcases (h1.out 3 2).mp (Or.inl fun _ _ => rfl) with h2 | h2
  · have h3 : (1 : ULift.{v} ℝ) = 0 := h2 0 (zero_mem _) 0 (zero_mem _)
    exact one_ne_zero h3
  · refine not_su2_of_abelian (fun X Y => Subtype.ext ?_) h2
    change (X : ULift.{v} ℝ) * Y - Y * X = 0
    rw [mul_comm, sub_self]

theorem dependence : ObservationalDependence signature.{v} actual := by
  intro i
  cases i
  refine ⟨⟨ULift.{v} ℍ[ℝ], inferInstance, quatI⟩, quatJ, (0 : ULift.{v} ℍ[ℝ]), ?_⟩
  change ⁅quatI.{v}, quatJ.{v}⁆ ≠ ⁅quatI.{v}, (0 : ULift.{v} ℍ[ℝ])⁆
  rw [lie_zero]
  exact lie_quatI_quatJ_ne

def source_registration :
    Registration arena.{u, v} (type_of% @planeClosed_group_tfae.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@planeClosed_group_tfae.{u, v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

end Bracket

def planeClosed_group_tfae_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@planeClosed_group_tfae.{u, v}) (Realization Bracket.signature.{v}) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.Analysis.LinearGroups.PlaneClosedGroups.planeClosed_group_tfae_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.LinearGroups.PlaneClosedGroups.Bracket.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨Bracket.arena.{u, v}⟩
  objectArena := .source ⟨Bracket.arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source Bracket.arena.{u, v} ⟨Bracket.source_registration.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Bracket.signature.{v}
    (fun _ p Y => letI := p.2.1; ⁅p.2.2, Y⁆)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.LinearGroups.PlaneClosedGroups
    definition := none
    coordinates := #[10, 17]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "arg", "fn", "arg", "fn", "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 19
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Quantum.Analysis.LinearGroups.PlaneClosedGroups
