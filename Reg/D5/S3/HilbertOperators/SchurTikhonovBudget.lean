import D5.S3.HilbertOperators.SchurTikhonovBudget
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.Support.RealScalarLift

/-! The norm readout determines membership of trial vectors in the Schur budget ball. -/

open _root_.D5.S3.HilbertOperators.SchurTikhonovBudget
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.RealScalarLift
open LeanInformationAudit RCLike

noncomputable section
universe u v w
namespace Reg.D5.S3.HilbertOperators.SchurTikhonovBudget

abbrev signature : Signature where
  Params := Σ E : Type v, NormedAddCommGroup E
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{v} :=
  realize signature (fun _ p z => by letI := p.2; exact ‖z‖) (fun e => nomatch e)

def rejected : Realization signature.{v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{v}
  Law R := ∀ {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) (b : E) (_hb : b ∉ (T.adjoint ∘L T).range) (r : ℝ) (_hr : 0 < r),
    let admissible := fun p : ℝ × E =>
      0 < p.1 ∧ T.adjoint (T p.2) + (p.1 : 𝕜) • p.2 = b ∧ ‖p.2‖ = r
    let q := fun x : E => ‖T x‖ ^ 2 - 2 * re (inner 𝕜 b x)
    (∃! p, admissible p) ∧
      ∀ p, admissible p → ∀ z : E, R.readout () ⟨E, inferInstance⟩ z ≤ r → z ≠ p.2 → q p.2 < q z

private theorem rejected_law : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  let T : ULift.{v} ℝ →L[ULift.{u} ℝ] ULift.{w} ℝ := 0
  let b : ULift.{v} ℝ := ULift.up 1
  let z : ULift.{v} ℝ := ULift.up 2
  have hb : b ∉ (T.adjoint ∘L T).range := by
    rintro ⟨x, hx⟩
    have he : (0 : ULift.{v} ℝ) = b := by simpa [T] using hx
    exact zero_ne_one (congrArg ULift.down he)
  have hadmissible : 0 < (1 : ℝ) ∧
      T.adjoint (T b) + ((1 : ℝ) : ULift.{u} ℝ) • b = b ∧ ‖b‖ = 1 := by
    refine ⟨zero_lt_one, ?_, ?_⟩
    · simp [T]
    · change ‖(1 : ℝ)‖ = 1
      simp
  have hne : z ≠ b := by
    intro he
    have : (2 : ℝ) = 1 := congrArg ULift.down he
    norm_num at this
  have hh := (h T b hb 1 zero_lt_one).2 (1, b) hadmissible z (by
    change (0 : ℝ) ≤ 1
    norm_num) hne
  change ‖T b‖ ^ 2 - 2 * (1 * 1) < ‖T z‖ ^ 2 - 2 * (1 * 2) at hh
  norm_num [T] at hh

private theorem dependence : ObservationalDependence signature.{v} actual := by
  intro i
  refine ⟨⟨ULift.{v} ℝ, inferInstance⟩, 0, ULift.up 1, ?_⟩
  change ‖(0 : ℝ)‖ ≠ ‖(1 : ℝ)‖
  simp

def family : Registration arena.{u,v,w} (arena.{u,v,w}.Law actual) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_unique_budget_pair.{u,v,w}, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_unique_budget_pair.{u,v,w}) (Realization signature.{v}) Unit Unit where
  unitName := `Reg.D5.S3.HilbertOperators.SchurTikhonovBudget.unit
  realizationName := `Reg.D5.S3.HilbertOperators.SchurTikhonovBudget.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p z => by letI := p.2; exact ‖z‖)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.SchurTikhonovBudget
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 19
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.HilbertOperators.SchurTikhonovBudget
