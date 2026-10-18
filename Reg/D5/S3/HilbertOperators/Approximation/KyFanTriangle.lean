import LeanInformationAuditInterface.Contract.Registration
import D5.S3.HilbertOperators.Approximation.KyFanTriangle
import Reg.Support.DependentFamily

open D5.S3.HilbertOperators.Approximation.MinMaxLowerBound
open D5.S3.HilbertOperators.Approximation.KyFanTriangle
open scoped InnerProductSpace
noncomputable section
universe u v

private theorem a0_eq_norm {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →L[ℂ] F) :
    approximation_number T 0 = ‖T‖ := by
  apply le_antisymm
  · simpa using approximation_number_le_error T (n := 0) (R := 0) (by simp [LinearMap.rank_zero])
  · letI : Nonempty {R : E →L[ℂ] F // R.rank ≤ (0 : Cardinal)} := ⟨⟨0, by simp [LinearMap.rank_zero]⟩⟩
    apply le_ciInf
    rintro ⟨R,hR⟩
    have h0 : R = 0 := by
      have hlinear : R.toLinearMap = 0 := by
        apply LinearMap.range_eq_bot.mp
        apply Submodule.rank_eq_zero.mp
        exact le_antisymm (by simpa using hR) (bot_le)
      ext x
      exact congrArg (fun f : E →ₗ[ℂ] F => f x) hlinear
    simp [h0]

namespace Reg.D5.S3.HilbertOperators.Approximation.KyFanTriangle
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
structure Params where
  E : Type u
  F : Type v
  [groupE : NormedAddCommGroup E]
  [ipE : InnerProductSpace ℂ E]
  [completeE : CompleteSpace E]
  [groupF : NormedAddCommGroup F]
  [ipF : InnerProductSpace ℂ F]
  [completeF : CompleteSpace F]
  k : ℕ
attribute [instance] Params.groupE Params.ipE Params.completeE Params.groupF Params.ipF Params.completeF

abbrev signature : Signature where
  Params := Params.{u,v}
  State p := p.E →L[ℂ] p.F
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u,v} :=
  realize signature (fun _ p T => ky_fan_gauge T p.k) (fun e => nomatch e)
def bad : Realization signature.{u,v} := realize signature (fun _ _ _ => -1) (fun e => nomatch e)
abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F]
    (S T : E →L[ℂ] F) (k : ℕ),
    R.readout () (Params.mk E F k) (S+T) ≤
      R.readout () (Params.mk E F k) S + R.readout () (Params.mk E F k) T

def witness : Params.{u,v} where
  E := EuclideanSpace ℂ (ULift.{u} Unit)
  F := EuclideanSpace ℂ (ULift.{v} Unit)
  groupE := inferInstance
  ipE := inferInstance
  completeE := inferInstance
  groupF := inferInstance
  ipF := inferInstance
  completeF := inferInstance
  k := 1

theorem actual_law : arena.{u,v}.Law actual := by
  intro E F gE ipE gF ipF cE cF S T k
  exact ky_fan_gauge_add_le S T k
theorem bad_law : ¬ arena.{u,v}.Law bad := by
  intro h
  have hh := h (E := (witness.{u,v}).E) (F := (witness.{u,v}).F) 0 0 1
  norm_num [bad,realize] at hh

theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro role
  let bE := EuclideanSpace.basisFun (ULift.{u} Unit) ℂ
  let bF := EuclideanSpace.basisFun (ULift.{v} Unit) ℂ
  let A := InnerProductSpace.rankOne ℂ (bF ⟨()⟩) (bE ⟨()⟩)
  refine ⟨witness, 0, A, ?_⟩
  change ky_fan_gauge (0 : EuclideanSpace ℂ (ULift.{u} Unit) →L[ℂ]
    EuclideanSpace ℂ (ULift.{v} Unit)) 1 ≠ ky_fan_gauge A 1
  simp only [ky_fan_gauge, Finset.range_one, Finset.sum_singleton]
  rw [a0_eq_norm, a0_eq_norm]
  simp [A, bE.orthonormal.norm_eq_one, bF.orthonormal.norm_eq_one]

def source_statement : Prop :=
  ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F]
    (S T : E →L[ℂ] F) (k : ℕ),
    ky_fan_gauge (S+T) k ≤ ky_fan_gauge S k + ky_fan_gauge T k

def evidence : Registration arena.{u,v} source_statement where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_law,bad,bad_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨bad,?_,?_,bad_law⟩
      · intro j h; exact (h (Subsingleton.elim _ _)).elim
      · funext e; exact nomatch e
    · intro e; exact nomatch e
  dependence := dependence

noncomputable def registration_1 : LeanInformationAudit.Contract.Registration
    (@_root_.D5.S3.HilbertOperators.Approximation.KyFanTriangle.ky_fan_gauge_add_le.{u,v})
    (type_of% (realize signature.{u,v}
      (fun _ p T => ky_fan_gauge T p.k) (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.HilbertOperators.Approximation.KyFanTriangle.ky_fan_whole_family_unit
  realizationName := `Reg.D5.S3.HilbertOperators.Approximation.KyFanTriangle.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,v}
    (fun _ p T => ky_fan_gauge T p.k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.Approximation.KyFanTriangle
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5, 6, 7, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg"],
      stateBinder := 0,
      functionOperand := false,
      stateOperand := some #["fn", "arg"],
      booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]
}

#print axioms registration_1
#print axioms evidence
end Reg.D5.S3.HilbertOperators.Approximation.KyFanTriangle
