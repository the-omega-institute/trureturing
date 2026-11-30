import D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound equality readouts for ordinary zero-mode traces. -/

namespace Reg.D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open _root_.D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction (Grading)
open _root_.D5.S3.VertexAlgebra.StateFieldResidueReconstruction (integerBinomial)
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open scoped BigOperators VertexOperator

noncomputable section
universe u

private abbrev ZeroSpace := ULift.{u} (Fin 0) → ℂ

def zeroVertexAlgebra : StateFieldVertexAlgebra (ZeroSpace.{u}) where
  stateField := 0
  vacuum := 0
  translation := 0
  vacuum_field := by
    apply VertexOperator.ext
    intro x
    apply HahnModule.ext
    funext n
    exact Subsingleton.elim _ _
  creation _ := Subsingleton.elim _ _
  creativity _ _ _ := Subsingleton.elim _ _
  translation_vacuum := Subsingleton.elim _ _
  covariance _ _ := Subsingleton.elim _ _
  locality _ _ := ⟨0, by
    funext p q
    exact Subsingleton.elim _ _⟩
  borcherds _ _ _ _ _ _ := by
    dsimp
    refine ⟨?_, ?_, ?_, Subsingleton.elim _ _⟩
    all_goals
      change Set.Finite (Function.support _)
      rw [show Function.support _ = ∅ from Set.eq_empty_iff_forall_notMem.mpr
        (fun _ h => h (Subsingleton.elim _ _))]
      exact Set.finite_empty

private def zeroGrading : Grading zeroVertexAlgebra.{u} where
  grade _ := ⊥
  negative _ _ := rfl
  mode_mem _ _ _ := by
    simp only [Submodule.mem_bot]
    exact Subsingleton.elim _ _

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℂ → Prop)

private def exactEquality : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def reversedEquality : Realization signature :=
  realize signature (fun _ _ x y => x ≠ y) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature exactEquality := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (Eq.mp (congrFun h 0) rfl)

private abbrev reductionArena : Arena where
  signature := signature
  Law R := ∀ {V : Type u} [AddCommGroup V] [Module ℂ V] {F : StateFieldVertexAlgebra V}
    (G : Grading F) {h : ℕ} {k : ℤ} {a b : V} (_hh : 0 < h)
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k) (_h₁ : G.grade 1 = ⊥)
    [FiniteDimensional ℂ (G.grade 0)] [FiniteDimensional ℂ (G.grade 2)]
    [FiniteDimensional ℂ (G.grade 3)],
    R.readout () () (LinearMap.trace ℂ (G.grade 3) (G.modeProduct ha hb 3 3))
      ((∑ i ∈ Finset.range h,
        ((h - 1).choose i : ℂ) * LinearMap.trace ℂ (G.grade 3) (G.iterateBlock ha hb i 3)) -
        LinearMap.trace ℂ (G.grade 2) (G.modeProduct ha hb 2 3 + G.modeProduct hb ha 2 3) -
        LinearMap.trace ℂ (G.grade 0) (G.modeProduct ha hb 0 3 + G.modeProduct hb ha 0 3))

private theorem reductionRejected : ¬ reductionArena.{u}.Law reversedEquality := by
  intro h
  let (d : ℤ) : FiniteDimensional ℂ (zeroGrading.{u}.grade d) := by
    change FiniteDimensional ℂ (⊥ : Submodule ℂ ZeroSpace.{u})
    infer_instance
  have falseEquality := h zeroGrading (h := 1) (k := 0) (a := 0) (b := 0)
    Nat.one_pos (Submodule.zero_mem _) (Submodule.zero_mem _) rfl
  exact falseEquality (zeroGrading.two_zero_mode_trace_grade_three (h := 1) (k := 0) Nat.one_pos
    (Submodule.zero_mem _) (Submodule.zero_mem _) rfl)

def reductionSource : Registration reductionArena.{u}
    (type_of% @Grading.two_zero_mode_trace_grade_three.{u}) where
  actual := exactEquality
  bridge := Iff.rfl
  variation := ⟨@Grading.two_zero_mode_trace_grade_three, reversedEquality, reductionRejected⟩
  sensitivity := sensitivity _ _ _ reductionRejected
  dependence := dependence

def reductionRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@Grading.two_zero_mode_trace_grade_three.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction.Grading.two_zero_mode_trace_grade_three.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction.reductionSource
  realizationSource := none
  arena := .source ⟨reductionArena⟩
  objectArena := .source ⟨reductionArena⟩
  catalog := Lean.Name.anonymous
  generated := false
  localNames := false
  realization := .source reductionArena ⟨reductionSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev torusArena : Arena where
  signature := signature
  Law R := ∀ {V : Type u} [AddCommGroup V] [Module ℂ V] {F : StateFieldVertexAlgebra V}
    (G : Grading F) {h k : ℕ} {a b : V} (_hh : 0 < h)
    (ha : a ∈ G.grade h) (hb : b ∈ G.grade k)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] (N : ℕ),
    R.readout () () (LinearMap.trace ℂ (G.grade N) (G.modeProduct ha hb N N))
      ((∑ i ∈ Finset.range h,
        ((h - 1).choose i : ℂ) * LinearMap.trace ℂ (G.grade N) (G.iterateBlock ha hb i N)) -
        ∑ m ∈ Finset.range N, ∑ d ∈ Finset.range (N / (m + 1)), ∑ j ∈ Finset.range (h + k),
          (integerBinomial ((h : ℤ) - 1 + (m + 1 : ℕ)) j -
            integerBinomial ((h : ℤ) - 1 - (m + 1 : ℕ)) j) *
            LinearMap.trace ℂ (G.grade (↑(N - (d + 1) * (m + 1) : ℕ)))
              (G.iterateBlock ha hb (j + 1) (↑(N - (d + 1) * (m + 1) : ℕ))))

private theorem torusRejected : ¬ torusArena.{u}.Law reversedEquality := by
  intro h
  let (n : ℕ) : FiniteDimensional ℂ (zeroGrading.{u}.grade n) := by
    change FiniteDimensional ℂ (⊥ : Submodule ℂ ZeroSpace.{u})
    infer_instance
  have falseEquality := h zeroGrading (h := 1) (k := 0) (a := 0) (b := 0)
    Nat.one_pos (Submodule.zero_mem _) (Submodule.zero_mem _) 0
  exact falseEquality (zeroGrading.two_zero_mode_trace_torus (h := 1) (k := 0) Nat.one_pos
    (Submodule.zero_mem _) (Submodule.zero_mem _) 0)

def torusSource : Registration torusArena.{u}
    (type_of% @Grading.two_zero_mode_trace_torus.{u}) where
  actual := exactEquality
  bridge := Iff.rfl
  variation := ⟨@Grading.two_zero_mode_trace_torus, reversedEquality, torusRejected⟩
  sensitivity := sensitivity _ _ _ torusRejected
  dependence := dependence

def torusRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@Grading.two_zero_mode_trace_torus.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction.Grading.two_zero_mode_trace_torus.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction.torusSource
  realizationSource := none
  arena := .source ⟨torusArena⟩
  objectArena := .source ⟨torusArena⟩
  catalog := Lean.Name.anonymous
  generated := false
  localNames := false
  realization := .source torusArena ⟨torusSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
