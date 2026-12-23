import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonProduct

/-! Product-weighted traces with the list of further widths fixed in each parameter fiber. -/

noncomputable section

open LeanInformationAudit Real Set
open scoped ContDiff
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth
  (actualTrace actualFrequency)
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonProduct

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonProduct

abbrev signature : Signature where
  Params := List ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ widths r => productTrace r widths) Empty.elim

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) Empty.elim

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (widths : List ℝ) {r : ℝ}, 0 < r → (∀ a ∈ widths, 0 < a) →
    let k := 2 * widths.length
    let W := iteratedDeriv k (R.readout () widths r)
    ContDiff ℝ (↑k) (R.readout () widths r) ∧
      (∀ {t : ℝ}, 0 < t →
        (DifferentiableAt ℝ W t ↔ ∀ q : ℕ, IsPrimePow q → t ≠ log q)) ∧
      (∀ {q : ℕ}, IsPrimePow q →
        DifferentiableWithinAt ℝ W (Iic (log q)) (log q) ∧
        DifferentiableWithinAt ℝ W (Ici (log q)) (log q) ∧
        derivWithin W (Ici (log q)) (log q) - derivWithin W (Iic (log q)) (log q) =
          (-1 : ℝ) ^ widths.length * (ArithmeticFunction.vonMangoldt q / sqrt q))

private theorem bridge : (type_of% @primePowerJumps) ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hlog : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hd : DifferentiableAt ℝ (iteratedDeriv (2 * ([] : List ℝ).length)
      (rejected.readout () [] 1)) (log 2) := by
    rw [List.length_nil, mul_zero, iteratedDeriv_zero]
    change DifferentiableAt ℝ (fun _ : ℝ => (0 : ℝ)) (log 2)
    exact differentiableAt_const 0
  have hclasses := ((h [] (r := 1) (by norm_num) (by simp)).2.1 hlog).mp hd
  exact hclasses 2 Nat.prime_two.prime.isPrimePow rfl

private theorem product_nil (η : ℝ) : productTrace (η ^ 2) [] = actualTrace η := by
  funext t
  simp only [productTrace, actualTrace, actualFrequency, List.map_nil,
    List.prod_nil, mul_one, one_div]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  obtain ⟨p, v, w, h⟩ := ActualPoissonWidth.source.dependence ()
  cases p
  refine ⟨[], v ^ 2, w ^ 2, ?_⟩
  change productTrace (v ^ 2) [] ≠ productTrace (w ^ 2) []
  rw [product_nil, product_nil]
  exact h

def source : Registration arena (type_of% @primePowerJumps) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@primePowerJumps), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@primePowerJumps) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonProduct.unit
  realizationName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonProduct.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonProduct
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonProduct
