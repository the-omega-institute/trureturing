import Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus
import D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingSharpLimit

/-! Complete-source audits and full-hypothesis applications of the sharp modulus. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingSharpLimit

open MeasureTheory Set Filter Topology
open _root_.ExponentialCouplingModulus _root_.ExponentialCouplingSharpLimit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingModulus

noncomputable section

namespace LowerFamily

abbrev arena : Arena where
  signature := Reflection.signature
  Law f := ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b : ℝ → ℝ} {K β c L U a : ℝ},
    Measurable b → 0 < K → 0 ≤ β → 0 < c → 0 < L → 0 < U →
    (∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x ∧ b x ≤ U * Real.exp (-β * x)) →
    Tendsto (fun R : ℝ => μ.real (Ioi R)/(Real.log R/R)) atTop (𝓝 K) →
    0 < a → a < 1 →
    let χ := (Real.sqrt β + Real.sqrt (β+2*c))^2
    (∀ᶠ t : ℝ in atTop,
      IsProbabilityMeasure (reflectedTailCoupling μ (t/(a*χ))) ∧
      CostTransport.IsCoupling (reflectedTailCoupling μ (t/(a*χ))) μ μ ∧
      observationCost b c (reflectedTailCoupling μ (t/(a*χ))) ≤ f.readout () () (-t)) ∧
    Tendsto (fun t : ℝ => transportDistance (reflectedTailCoupling μ (t/(a*χ))) *
      t / Real.log t) atTop (𝓝 (K*a*χ))

theorem source_bridge : (type_of% @sharp_lower_family) ↔ arena.Law Reflection.actual := Iff.rfl

theorem rejected_law : ¬ arena.Law Reflection.rejected := by
  intro h
  have hi := h (μ := witnessLaw) (b := fun _ => 1) (K := Real.exp 1)
    (β := 0) (c := 1) (L := 1) (U := 1) (a := 1/2) measurable_const (Real.exp_pos 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intros; simp) witness_tail_limit (by norm_num) (by norm_num)
  obtain ⟨t, ht⟩ := hi.1.exists
  have hn : 0 ≤ observationCost (fun _ : ℝ => 1) 1
      (reflectedTailCoupling witnessLaw
        (t / ((1/2) * (Real.sqrt 0 + Real.sqrt (0+2*1))^2))) := by
    apply integral_nonneg
    intro p
    dsimp [observationKernel]
    positivity
  have hb := ht.2.2
  change _ ≤ (-1 : ℝ) at hb
  linarith

def source_registration : Registration arena (type_of% @sharp_lower_family) where
  actual := Reflection.actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@sharp_lower_family), Reflection.rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨Reflection.rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := Reflection.dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_lower_family) (Realization Reflection.signature) (Type) Unit := {
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingSharpLimit.LowerFamily.unit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingSharpLimit.LowerFamily.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Reflection.signature (fun _ _ => Real.exp) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℝ
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingSharpLimit
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "fn",
          "arg", "fn", "arg", "body", "arg", "arg", "arg",
          "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end LowerFamily

namespace FullLimit

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Fin 2
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ => Real.sqrt) (fun e => nomatch e)

def rejected (i : Fin 2) : Realization signature :=
  realize signature (fun j _ x => if j = i then 0 else Real.sqrt x) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law f := ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {b : ℝ → ℝ} {K β c L U : ℝ}, μ (Iio 0) = 0 → Measurable b → 0 < K →
    0 ≤ β → 0 < c → 0 < L → 0 < U →
    (∀ x, 0 ≤ x → L * Real.exp (-β * x) ≤ b x ∧ b x ≤ U * Real.exp (-β * x)) →
    Tendsto (fun R : ℝ => μ.real (Ioi R)/(Real.log R/R)) atTop (𝓝 K) →
    Tendsto (fun ε : ℝ =>
      sSup {v : ℝ | ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
        CostTransport.IsCoupling π μ μ ∧ observationCost b c π ≤ ε ∧
        v = transportDistance π} * Real.log (1/ε) / Real.log (Real.log (1/ε)))
      (𝓝[>] 0) (𝓝 (K*(f.readout 0 () β + f.readout 1 () (β+2*c))^2))

theorem source_bridge : (type_of% @sharp_modulus_limit) ↔ arena.Law actual := Iff.rfl

theorem actual_law : arena.Law actual := source_bridge.mp (@sharp_modulus_limit)

theorem rejected_law (i : Fin 2) : ¬ arena.Law (rejected i) := by
  intro h
  fin_cases i
  · have hg := actual_law (μ := witnessLaw) (b := fun x : ℝ => Real.exp (-x))
      (K := Real.exp 1) (β := 1) (c := 1) (L := 1) (U := 1)
      witness_support (by fun_prop) (Real.exp_pos 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intros; simp) witness_tail_limit
    have hb := h (μ := witnessLaw) (b := fun x : ℝ => Real.exp (-x))
      (K := Real.exp 1) (β := 1) (c := 1) (L := 1) (U := 1)
      witness_support (by fun_prop) (Real.exp_pos 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intros; simp) witness_tail_limit
    have heq := tendsto_nhds_unique hg hb
    norm_num [actual, rejected, realize] at heq
    nlinarith [Real.sqrt_nonneg (3 : ℝ), Real.exp_pos 1]
  · have hg := actual_law (μ := witnessLaw) (b := fun _ : ℝ => 1)
      (K := Real.exp 1) (β := 0) (c := 1) (L := 1) (U := 1)
      witness_support measurable_const (Real.exp_pos 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intros; simp) witness_tail_limit
    have hb := h (μ := witnessLaw) (b := fun _ : ℝ => 1)
      (K := Real.exp 1) (β := 0) (c := 1) (L := 1) (U := 1)
      witness_support measurable_const (Real.exp_pos 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by intros; simp) witness_tail_limit
    have heq := tendsto_nhds_unique hg hb
    norm_num [actual, rejected, realize] at heq

theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  norm_num [actual, realize]

def source_registration : Registration arena (type_of% @sharp_modulus_limit) where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_law, rejected 1, rejected_law 1⟩
  sensitivity := ⟨fun i => ⟨rejected i,
    fun j hj => by funext p x; simp [actual, rejected, realize, hj], rfl, rejected_law i⟩,
    fun e => nomatch e⟩
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_modulus_limit) (Realization signature) (Type) Unit := {
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingSharpLimit.FullLimit.unit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingSharpLimit.FullLimit.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => Real.sqrt) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℝ
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingSharpLimit
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "arg", "arg", "arg", "fn",
          "arg", "fn", "arg", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "arg", "arg", "arg", "fn",
          "arg", "arg", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end FullLimit

#print axioms LowerFamily.source_registration
#print axioms FullLimit.source_registration

end
end Reg.D5.S3.Geometry.ProbabilityTransport.ExponentialCouplingSharpLimit
