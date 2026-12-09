import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressOrdered

/-! Real norm-comparison observation with the complete Hilbert operator telescope.
The intervention changes the comparison, preserving every operator and column premise. -/

set_option autoImplicit false
noncomputable section
universe u v

open _root_.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressOrdered
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressOrdered

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {D : Type u} {F : Type v}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (Z BY LY : D →L[ℂ] F) (P Q F0 F1 Es Dt : F →L[ℂ] F)
    {C C0 δ kA kB bB l s t : ℝ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hEsSA : IsSelfAdjoint Es)
    (hZ : ‖Z‖ ≤ C)
    (hF0 : ‖F0‖ ≤ 1) (hF1 : ‖F1‖ ≤ 1)
    (h0 : ‖F0 - P‖ ≤ δ) (h1 : ‖F1 - Q‖ ≤ δ)
    (hEs : ‖Es‖ ≤ 1 / s) (hDt : ‖Dt‖ ≤ 1 / t)
    (hB : ‖Es.comp (P.comp Z) - BY‖ ≤ kB * s ^ 2)
    (hBY : ‖BY‖ ≤ bB)
    (hA : ‖Q.comp (Dt.comp (P.comp Z)) - LY‖ ≤ kA * t ^ 2 * C0)
    (hLY : ‖LY‖ ≤ l * C0),
    R.readout () () ‖approximation Z F0 F1 Es Dt - BY.adjoint.comp LY‖
      (3 * C ^ 2 * δ / (s * t) +
       kB * s ^ 2 * (l + kA * t ^ 2) * C0 + bB * kA * t ^ 2 * C0)

private theorem actual_law : arena.{u,v}.Law actual := @bounded_column_extraction.{u,v}

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro h
  exact h (D := PUnit.{u+1}) (F := PUnit.{v+1})
    (C := 0) (C0 := 0) (δ := 0) (kA := 0) (kB := 0) (bB := 0) (l := 0)
    (s := 1) (t := 1)
    0 0 0 0 0 0 0 0 0
    (IsStarProjection.zero _) (IsStarProjection.zero _) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

def family : Registration arena.{u,v} (type_of% (@bounded_column_extraction.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_law, rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j hji
      exact (hji (show j = i from @Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
    intro he
    have hb : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
    norm_num at hb

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@bounded_column_extraction.{u,v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressOrdered.unit
  realizationName := `Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressOrdered.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨family.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressOrdered
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressOrdered
