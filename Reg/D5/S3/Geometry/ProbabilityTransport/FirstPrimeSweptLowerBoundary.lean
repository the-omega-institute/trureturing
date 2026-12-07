import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary

/-! A source-bound lower ray for the first-prime sweep. -/

noncomputable section

open Real LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
open _root_.D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary

namespace Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary

abbrev signature : Signature where
  Params := Σ _ : ℝ, Σ _ : ℝ, ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p x => lowerRay p.1 p.2.1 p.2.2 x) (fun e => nomatch e)

def rejected : Realization signature := realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {rates : Set ℝ} {a b d t₀ t₁ : ℝ},
    0 < d → 0 < t₀ → t₀ ≤ t₁ → log 2 < a * t₀ → b * (t₁ + d) ≤ log 3 →
    b ∈ rates → rates ⊆ Set.Icc a b →
    let F := response b d t₁
    let L := lowerRay b d t₁
    let K := convexHull ℝ (sweptVertices rates d t₀ t₁)
    0 < F.1 ∧
      (∀ p ∈ K, p.1 ∈ Set.Icc 0 F.1 ∧ L p.1 ≤ p.2) ∧
      ∀ x ∈ Set.Icc 0 F.1,
        (x, R.readout () ⟨b, d, t₁⟩ x) ∈ segment ℝ 0 F ∧ (x, L x) ∈ K

private theorem bridge : (type_of% @lower_boundary) ↔ arena.Law actual := Iff.rfl

private def parameters : signature.Params := ⟨9/10, 1/10, 1⟩

private def fast : ℝ × ℝ := response (9/10) (1/10) 1

private theorem fast_first_pos : 0 < fast.1 := by
  change 0 < sinh ((9/10 : ℝ) * 1 - log 2)
  exact sinh_pos_iff.mpr (by linarith only [Real.log_two_lt_d9])

private theorem fast_second_pos : 0 < fast.2 := by
  change 0 < sinh ((9/10 : ℝ) * (1 + 1/10) - log 2)
  exact sinh_pos_iff.mpr (by linarith only [Real.log_two_lt_d9])

private theorem sample_value (R : Realization signature) (h : arena.Law R) :
    R.readout () parameters fast.1 = fast.2 := by
  have bounds : ({9/10} : Set ℝ) ⊆ Set.Icc (9/10) (9/10) :=
    Set.singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩
  have hsample := h (rates := {9/10}) (a := 9/10) (b := 9/10)
    (d := 1/10) (t₀ := 1) (t₁ := 1) (by norm_num) (by norm_num)
    le_rfl (by linarith only [Real.log_two_lt_d9])
    (by linarith only [Real.log_three_gt_d9]) (by simp) bounds
  have hr := (hsample.2.2 fast.1 ⟨fast_first_pos.le, le_rfl⟩).1
  change (fast.1, R.readout () parameters fast.1) ∈ segment ℝ 0 fast at hr
  rw [segment_eq_image_lineMap] at hr
  obtain ⟨θ, _, hθ⟩ := hr
  have hfirst := congrArg Prod.fst hθ
  rw [AffineMap.lineMap_apply_module] at hfirst
  change (1 - θ) * 0 + θ * fast.1 = fast.1 at hfirst
  have hθone : θ = 1 := by
    apply mul_right_cancel₀ fast_first_pos.ne'
    simpa using hfirst
  rw [hθone, AffineMap.lineMap_apply_one] at hθ
  exact (congrArg Prod.snd hθ).symm

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := sample_value rejected h
  change 0 = fast.2 at bad
  exact fast_second_pos.ne' bad.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨parameters, 0, fast.1, ?_⟩
  intro eq
  have hi : i = () := Subsingleton.elim _ _
  subst i
  change fast.2 / fast.1 * 0 = fast.2 / fast.1 * fast.1 at eq
  rw [mul_zero, div_mul_cancel₀ _ fast_first_pos.ne'] at eq
  exact fast_second_pos.ne' eq.symm

def source : Registration arena (type_of% @lower_boundary) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@lower_boundary), rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@lower_boundary) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary.source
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
    owner := `D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary
    definition := none
    coordinates := #[2, 3, 5]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary
