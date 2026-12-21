import D5.S3.Geometry.ProbabilityTransport.JointCappedTwoAtom
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The four source laws retain every premise and conclusion while exposing the
mass-budget observation in the feasibility of the attaining pair. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedTwoAtom

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.CostTransport.JointCappedTwoAtom
open _root_.CostTransport.JointCappedCompactDual
open LeanInformationAudit
open MeasureTheory Set

noncomputable section

private abbrev BudgetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ B => 2 * B) (fun a => nomatch a)

private def rejected : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ _ => -2) (fun a => nomatch a)

private theorem rejected_feasible {K : Set ℝ} {C p n : FiniteMeasure ℝ} {B : ℝ}
    (h : Feasible K C (rejected.readout () () B) p n) : False := by
  have hBudget := h.2.2.2
  change (p.mass : ℝ) ≤ (-2 : ℝ) / 2 at hBudget
  exact (not_le_of_gt (by norm_num : (-2 : ℝ) / 2 < 0))
    (p.mass.coe_nonneg.trans hBudget)

private theorem budget_dependence :
    ObservationalDependence BudgetSignature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change (2 : ℝ) * 0 ≠ 2 * 1
  norm_num

private theorem const_concave :
    ConcaveOn ℝ (Icc 0 1) (fun _ : ℝ => (0 : ℝ)) :=
  concaveOn_const 0 (convex_Icc _ _)

private abbrev paddingArena : Arena where
  signature := BudgetSignature
  Law O := ∀ {K : Set ℝ} (_ : IsCompact K) {F : ℝ → ℝ}
    (_ : ContinuousOn F K) {C p n : FiniteMeasure ℝ}
    (_ : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B m : ℝ}
    (_ : Feasible K C (2 * B) p n) (_ : (p.mass : ℝ) ≤ m)
    (_ : m ≤ B) (_ : m ≤ (C.mass : ℝ)),
    ∃ r : FiniteMeasure ℝ, (r : Measure ℝ) ≤ (C : Measure ℝ) - (n : Measure ℝ) ∧
      Feasible K C (O.readout () () B) (p + r) (n + r) ∧
      ((p + r).mass : ℝ) = m ∧ ((n + r).mass : ℝ) = m ∧
      momentDefect (p + r) (n + r) = momentDefect p n ∧
      readoutDifference F (p + r) (n + r) = readoutDifference F p n

private theorem padding_rejected_law : ¬ paddingArena.Law rejected := by
  intro law
  have hFeas : Feasible ({0} : Set ℝ) 0 (2 * 0) 0 0 := by
    refine ⟨by simp [FiniteMeasure.toMeasure_zero], bot_le, rfl, ?_⟩
    norm_num
  obtain ⟨r, _, h, _⟩ :=
    law (K := {0}) isCompact_singleton (F := fun _ => 0) continuousOn_const
      (C := 0) (p := 0) (n := 0) (by simp) (B := 0) (m := 0)
      hFeas (by simp) le_rfl (by simp)
  exact rejected_feasible h

def paddingFamily : Registration paddingArena (type_of% @exists_common_padding) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_common_padding, rejected, padding_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    paddingArena.Law actual rejected padding_rejected_law
  dependence := budget_dependence

def paddingAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_common_padding) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCappedTwoAtom.exists_common_padding.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedTwoAtom.paddingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨paddingArena⟩
  objectArena := .source ⟨paddingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source paddingArena ⟨paddingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ B => 2 * B) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedTwoAtom
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "fn", "arg", "fn",
        "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev atMeanArena : Arena where
  signature := BudgetSignature
  Law O := ∀ {F : ℝ → ℝ} (_ : ContinuousOn F (Icc 0 1))
    (_ : ConcaveOn ℝ (Icc 0 1) F) {c₀ c₁ B q : ℝ}
    (_ : 0 ≤ c₀) (_ : 0 ≤ c₁) (_ : 0 < min B (c₀ + c₁))
    (_ : q ∈ feasibleMeans c₀ c₁ (min B (c₀ + c₁)))
    (_ : IsMaxOn (chordGap F) (feasibleMeans c₀ c₁ (min B (c₀ + c₁))) q),
    let m := min B (c₀ + c₁)
    let p := atom m q
    let n := endpointMeasure (m * (1 - q)) (m * q)
    Feasible (Icc 0 1) (endpointMeasure c₀ c₁) (O.readout () () B) p n ∧
      (p.mass : ℝ) = m ∧ (n.mass : ℝ) = m ∧
      momentDefect p n = 0 ∧ readoutDifference F p n = m * chordGap F q ∧
      IsGreatest (equalMomentValues F c₀ c₁ B) (m * chordGap F q)

private theorem atMean_rejected_law : ¬ atMeanArena.Law rejected := by
  intro law
  have hq : (0 : ℝ) ∈ feasibleMeans 1 1 (min 1 (1 + 1)) := by
    norm_num [feasibleMeans]
  have hMax : IsMaxOn (chordGap (fun _ : ℝ => 0))
      (feasibleMeans 1 1 (min 1 (1 + 1))) 0 := by
    apply isMaxOn_iff.mpr
    intro x hx
    simp [chordGap]
  have h := law continuousOn_const const_concave (c₀ := 1) (c₁ := 1) (B := 1)
    (q := 0) (by norm_num) (by norm_num) (by norm_num) hq hMax
  exact rejected_feasible h.1

def atMeanFamily : Registration atMeanArena (type_of% @exact_max_at_mean) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_max_at_mean, rejected, atMean_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    atMeanArena.Law actual rejected atMean_rejected_law
  dependence := budget_dependence

def atMeanAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_max_at_mean) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCappedTwoAtom.exact_max_at_mean.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedTwoAtom.atMeanFamily
  realizationSource := none
  generated := false
  arena := .source ⟨atMeanArena⟩
  objectArena := .source ⟨atMeanArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source atMeanArena ⟨atMeanFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ B => 2 * B) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedTwoAtom
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev existsMaxArena : Arena where
  signature := BudgetSignature
  Law O := ∀ {F : ℝ → ℝ} (_ : ContinuousOn F (Icc 0 1))
    (_ : ConcaveOn ℝ (Icc 0 1) F) {c₀ c₁ B : ℝ}
    (_ : 0 ≤ c₀) (_ : 0 ≤ c₁) (_ : 0 < min B (c₀ + c₁)),
    let m := min B (c₀ + c₁)
    ∃ q ∈ feasibleMeans c₀ c₁ m,
      IsMaxOn (chordGap F) (feasibleMeans c₀ c₁ m) q ∧
      let p := atom m q
      let n := endpointMeasure (m * (1 - q)) (m * q)
      Feasible (Icc 0 1) (endpointMeasure c₀ c₁) (O.readout () () B) p n ∧
      (p.mass : ℝ) = m ∧ (n.mass : ℝ) = m ∧
      momentDefect p n = 0 ∧ readoutDifference F p n = m * chordGap F q ∧
      IsGreatest (equalMomentValues F c₀ c₁ B) (m * chordGap F q)

private theorem existsMax_rejected_law : ¬ existsMaxArena.Law rejected := by
  intro law
  obtain ⟨q, _, _, h, _⟩ := law continuousOn_const const_concave
    (c₀ := 1) (c₁ := 1) (B := 1) (by norm_num) (by norm_num) (by norm_num)
  exact rejected_feasible h

def existsMaxFamily : Registration existsMaxArena (type_of% @exists_exact_max) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_exact_max, rejected, existsMax_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    existsMaxArena.Law actual rejected existsMax_rejected_law
  dependence := budget_dependence

def existsMaxAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_exact_max) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCappedTwoAtom.exists_exact_max.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedTwoAtom.existsMaxFamily
  realizationSource := none
  generated := false
  arena := .source ⟨existsMaxArena⟩
  objectArena := .source ⟨existsMaxArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source existsMaxArena ⟨existsMaxFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ B => 2 * B) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedTwoAtom
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "body", "body", "fn", "arg", "fn", "fn",
        "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev zeroArena : Arena where
  signature := BudgetSignature
  Law O := ∀ (F : ℝ → ℝ) {c₀ c₁ B : ℝ}
    (_ : 0 ≤ c₀) (_ : 0 ≤ c₁) (_ : 0 ≤ B) (_ : min B (c₀ + c₁) = 0),
    Feasible (Icc 0 1) (endpointMeasure c₀ c₁) (O.readout () () B) 0 0 ∧
      momentDefect 0 0 = 0 ∧ readoutDifference F 0 0 = 0 ∧
      IsGreatest (equalMomentValues F c₀ c₁ B) 0

private theorem zero_rejected_law : ¬ zeroArena.Law rejected := by
  intro law
  have h := law (fun _ => 0) (c₀ := 1) (c₁ := 1) (B := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact rejected_feasible h.1

def zeroFamily : Registration zeroArena (type_of% @exact_max_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_max_zero, rejected, zero_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    zeroArena.Law actual rejected zero_rejected_law
  dependence := budget_dependence

def zeroAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_max_zero) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.JointCappedTwoAtom.exact_max_zero.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedTwoAtom.zeroFamily
  realizationSource := none
  generated := false
  arena := .source ⟨zeroArena⟩
  objectArena := .source ⟨zeroArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source zeroArena ⟨zeroFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ B => 2 * B) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointCappedTwoAtom
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointCappedTwoAtom
