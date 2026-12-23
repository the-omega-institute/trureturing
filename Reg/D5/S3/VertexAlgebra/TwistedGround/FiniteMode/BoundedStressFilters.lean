import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters

/-! The original Hilbert grading, positivity, contraction and exact shell
projection remain in the law. Only the alias-error norm comparison is observed. -/

set_option autoImplicit false
noncomputable section
universe u v

open _root_.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters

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
  Law R := ∀ {ι : Type u} {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (energy : ι → ℕ) (q : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (J e : ℕ) [NeZero J] (he : e < J),
    (shellFilter b energy q hq.le hq1.le J e).IsPositive ∧
    ‖shellFilter b energy q hq.le hq1.le J e‖ ≤ 1 ∧
    R.readout () ()
      ‖shellFilter b energy q hq.le hq1.le J e - shell b energy e‖ (q ^ J) ∧
    IsStarProjection (shell b energy e)

private theorem actual_law : arena.{u,v}.Law actual := @shell_filter_certificate.{u,v}

private def emptyBasis : HilbertBasis PEmpty.{u+1} ℂ PUnit.{v+1} := by
  apply HilbertBasis.mk (Orthonormal.of_isEmpty (𝕜 := ℂ) (fun i => isEmptyElim i))
  intro x _
  have hx : x = 0 := Subsingleton.elim _ _
  rw [hx]
  exact Submodule.zero_mem _

private theorem rejected_fails : ¬ arena.{u,v}.Law rejected := by
  intro h
  have hh := h emptyBasis.{u,v} (fun i => isEmptyElim i) (1 / 2)
    (by norm_num) (by norm_num) 1 0 (by norm_num)
  exact hh.2.2.1

def family : Registration arena.{u,v} (type_of% (@shell_filter_certificate.{u,v})) where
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
    (@shell_filter_certificate.{u,v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters.unit
  realizationName := `Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters.family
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
    owner := `D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters
