import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Analytic.Probability.AdaptiveTranscriptFisher

/-! The extension rule observes the conditional outcome law at the appended outcome. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Probability.AdaptiveTranscriptFisher

open _root_.D5.S3.Analytic.Probability.AdaptiveTranscriptFisher
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter
open scoped BigOperators Topology

universe u v w

private abbrev Parameters := Σ M : Type u, M → Type v

private abbrev Curve (p : Parameters.{u, v}) := (m : p.1) → ℝ → p.2 m → ℝ

private abbrev signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u, v} Curve Curve

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ _ law => law) (fun e => nomatch e)

private def zeroReadout : Realization signature.{u, v} :=
  realize signature (fun _ _ _ _ _ _ => 0) (fun e => nomatch e)

private def singletonPolicy : FeedbackPolicy.{u, v, w} PUnit.{u + 1} (fun _ => PUnit.{v + 1}) where
  History _ := PUnit
  historyFintype _ := inferInstance
  choose _ _ := .unit
  empty := Equiv.ofUnique _ _
  extend _ :=
    { toFun := fun _ => .unit
      invFun := fun _ => ⟨.unit, .unit⟩
      left_inv := by rintro ⟨⟨⟩, ⟨⟩⟩; rfl
      right_inv := by rintro ⟨⟩; rfl }

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {M : Type u} {O : M → Type v} (P : FeedbackPolicy.{u, v, w} M O)
    (law : (m : M) → ℝ → O m → ℝ) (n : ℕ) (t : ℝ) (h : P.History n)
    (x : O (P.choose n h)),
    prefixMass P law (n + 1) t (P.extend n ⟨h, x⟩) =
      prefixMass P law n t h * (R.readout () ⟨M, O⟩ law) (P.choose n h) t x

private theorem zeroReadout_breaks : ¬ arena.{u, v, w}.Law zeroReadout := by
  intro h
  have h' := h singletonPolicy.{u, v, w} (fun _ _ _ => 1) 0 0 PUnit.unit PUnit.unit
  change (1 : ℝ) * 1 = 1 * 0 at h'
  norm_num at h'

def extensionReadout : Registration arena.{u, v, w} (type_of% @prefixMass_extend.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prefixMass_extend.{u, v, w}, zeroReadout, zeroReadout_breaks⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zeroReadout
    zeroReadout_breaks
  dependence := by
    intro _
    let p : Parameters.{u, v} := ⟨PUnit.{u + 1}, fun _ => PUnit.{v + 1}⟩
    refine ⟨p, (fun _ _ _ => 0), (fun _ _ _ => 1), ?_⟩
    intro e
    have h := congrFun (congrFun (congrFun e PUnit.unit) 0) PUnit.unit
    change (0 : ℝ) = 1 at h
    norm_num at h

set_option linter.style.longLine false in
def extensionAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@prefixMass_extend.{u, v, w}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Analytic.Probability.AdaptiveTranscriptFisher.prefixMass_extend.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Probability.AdaptiveTranscriptFisher.extensionReadout
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨extensionReadout⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ law => law) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.AdaptiveTranscriptFisher
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "fn", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def oneLaw {M : Type u} {O : M → Type v} (m : M) (_ : ℝ)
    (_ : O m) : ℝ := 1

private theorem oneLaw_regular (θ : ℝ) :
    RegularAt (@oneLaw PUnit.{u + 1} (fun _ => PUnit.{v + 1})) θ where
  nonnegative _ _ := Eventually.of_forall fun _ => zero_le_one
  sum_one _ := Eventually.of_forall fun _ => by simp [oneLaw, Fintype.sum_unique]
  differentiable _ _ := differentiableAt_const _

private abbrev marginalArena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {M : Type u} {O : M → Type v} [∀ m, Fintype (O m)]
    (P : FeedbackPolicy.{u, v, w} M O) (law : (m : M) → ℝ → O m → ℝ) {θ : ℝ}
    (_reg : RegularAt law θ) (n : ℕ) (h : P.History n),
    (fun t => ∑ x, prefixMass P (R.readout () ⟨M, O⟩ law) (n + 1) t
      (P.extend n ⟨h, x⟩)) =ᶠ[𝓝 θ] fun t => prefixMass P law n t h

private theorem zeroReadout_breaks_marginal : ¬ marginalArena.{u, v, w}.Law zeroReadout := by
  intro law
  have h := (law singletonPolicy.{u, v, w} oneLaw (oneLaw_regular 0) 0 PUnit.unit).eq_of_nhds
  change (∑ _ : PUnit.{v + 1}, (1 : ℝ) * 0) = 1 at h
  norm_num [Fintype.sum_unique] at h

private theorem curve_dependence : ∀ i : signature.{u, v}.Role,
    ∃ (p : signature.{u, v}.Params) (x y : signature.{u, v}.State p),
      actual.readout i p x ≠ actual.readout i p y :=
  extensionReadout.{u, v, 0}.dependence

def marginalReadout :
    Registration marginalArena.{u, v, w} (type_of% @prefixMass_marginal.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prefixMass_marginal.{u, v, w}, zeroReadout, zeroReadout_breaks_marginal⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity marginalArena.Law actual zeroReadout
    zeroReadout_breaks_marginal
  dependence := curve_dependence

private def tiltedReadout : Realization signature.{u, v} :=
  realize signature (fun _ _ law m t x => law m t x + t) (fun e => nomatch e)

private abbrev fisherArena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {M : Type u} {O : M → Type v} [∀ m, Fintype (O m)]
    (P : FeedbackPolicy.{u, v, w} M O) (law : (m : M) → ℝ → O m → ℝ) {θ : ℝ}
    (_reg : RegularAt law θ) (n : ℕ),
    transcriptFisher P law n θ =
      ∑ i ∈ Finset.range n, stepFisher P (R.readout () ⟨M, O⟩ law) i θ

private theorem tiltedReadout_breaks_fisher : ¬ fisherArena.{u, v, w}.Law tiltedReadout := by
  intro law
  have h := law singletonPolicy.{u, v, w} oneLaw (oneLaw_regular 0) 1
  change (∑ _ : PUnit.{w + 1}, deriv (fun _ : ℝ => (1 : ℝ) * 1) 0 ^ 2 / (1 * 1)) =
    ∑ i ∈ Finset.range 1, stepFisher singletonPolicy
      (fun (_ : PUnit.{u + 1}) t (_ : PUnit.{v + 1}) => (1 : ℝ) + t) i 0 at h
  rw [Finset.sum_range_one] at h
  change (∑ _ : PUnit.{w + 1}, deriv (fun _ : ℝ => (1 : ℝ) * 1) 0 ^ 2 / (1 * 1)) =
    ∑ _ : PUnit.{w + 1}, (1 : ℝ) *
      ∑ _ : PUnit.{v + 1}, deriv (fun t : ℝ => 1 + t) 0 ^ 2 / (1 + 0) at h
  norm_num [Fintype.sum_unique, deriv_const_add_id] at h

def fisherReadout :
    Registration fisherArena.{u, v, w} (type_of% @fisher_chain_rule.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fisher_chain_rule.{u, v, w}, tiltedReadout, tiltedReadout_breaks_fisher⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity fisherArena.Law actual tiltedReadout
    tiltedReadout_breaks_fisher
  dependence := curve_dependence

private def doubledReadout : Realization signature.{u, v} :=
  realize signature (fun _ _ law m t x => 2 * law m t x) (fun e => nomatch e)

private abbrev deficitArena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {M : Type u} {O : M → Type v} [∀ m, Fintype (O m)]
    (P : FeedbackPolicy.{u, v, w} M O) (law : (m : M) → ℝ → O m → ℝ)
    {θ₁ θ₂ Q C : ℝ}
    (_first : RegularAt law θ₁) (_second : RegularAt law θ₂)
    (_bounds : OneCopyBounds law θ₁ θ₂ Q C) (n : ℕ),
    (transcriptFisher P law n θ₁ + transcriptFisher P law n θ₂) / 2 ≤
      (n : ℝ) * Q - (Q - C) *
        ∑ i ∈ Finset.range n, prefixOverlap P (R.readout () ⟨M, O⟩ law) i θ₁ θ₂

private theorem oneLaw_bounds (θ₁ θ₂ : ℝ) :
    OneCopyBounds (@oneLaw PUnit.{u + 1} (fun _ => PUnit.{v + 1})) θ₁ θ₂ 1 0 where
  first_le _ := by simp [fisher, oneLaw]
  second_le _ := by simp [fisher, oneLaw]
  average_le _ := by simp [fisher, oneLaw]

private theorem doubledReadout_breaks_deficit : ¬ deficitArena.{u, v, w}.Law doubledReadout := by
  intro law
  have h := law singletonPolicy.{u, v, w} oneLaw
    (oneLaw_regular 0) (oneLaw_regular 0) (oneLaw_bounds 0 0) 2
  let P := singletonPolicy.{u, v, w}
  have hleft : transcriptFisher P oneLaw 2 0 = 0 := by
    change (∑ _ : PUnit.{w + 1},
      deriv (fun _ : ℝ => (1 : ℝ) * 1 * 1) 0 ^ 2 / (1 * 1 * 1)) = 0
    simp
  let doubleLaw (_ : PUnit.{u + 1}) (_ : ℝ) (_ : PUnit.{v + 1}) : ℝ := 2 * 1
  change (transcriptFisher P oneLaw 2 0 + transcriptFisher P oneLaw 2 0) / 2 ≤
    (2 : ℝ) * 1 - (1 - 0) * ∑ i ∈ Finset.range 2, prefixOverlap P doubleLaw i 0 0 at h
  rw [hleft, Finset.sum_range_succ, Finset.sum_range_one] at h
  change (0 + 0 : ℝ) / 2 ≤ 2 * 1 - (1 - 0) *
    ((∑ _ : PUnit.{w + 1}, min (1 : ℝ) 1) +
     ∑ _ : PUnit.{w + 1}, min ((1 : ℝ) * (2 * 1)) (1 * (2 * 1))) at h
  norm_num [Fintype.sum_unique] at h

def deficitReadout :
    Registration deficitArena.{u, v, w} (type_of% @averageTranscriptFisher_le.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@averageTranscriptFisher_le.{u, v, w}, doubledReadout, doubledReadout_breaks_deficit⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity deficitArena.Law actual doubledReadout
    doubledReadout_breaks_deficit
  dependence := curve_dependence

set_option linter.style.longLine false in
def marginalAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@prefixMass_marginal.{u, v, w}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Analytic.Probability.AdaptiveTranscriptFisher.prefixMass_marginal.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Probability.AdaptiveTranscriptFisher.marginalReadout
  realizationSource := none
  generated := false
  arena := .source ⟨marginalArena⟩
  objectArena := .source ⟨marginalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source marginalArena ⟨marginalReadout⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ law => law) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.AdaptiveTranscriptFisher
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "body", "arg", "body", "fn", "fn",
        "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option linter.style.longLine false in
def fisherAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fisher_chain_rule.{u, v, w}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Analytic.Probability.AdaptiveTranscriptFisher.fisher_chain_rule.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Probability.AdaptiveTranscriptFisher.fisherReadout
  realizationSource := none
  generated := false
  arena := .source ⟨fisherArena⟩
  objectArena := .source ⟨fisherArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fisherArena ⟨fisherReadout⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ law => law) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.AdaptiveTranscriptFisher
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "fn", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option linter.style.longLine false in
def deficitAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@averageTranscriptFisher_le.{u, v, w}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Analytic.Probability.AdaptiveTranscriptFisher.averageTranscriptFisher_le.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Probability.AdaptiveTranscriptFisher.deficitReadout
  realizationSource := none
  generated := false
  arena := .source ⟨deficitArena⟩
  objectArena := .source ⟨deficitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source deficitArena ⟨deficitReadout⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ law => law) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.AdaptiveTranscriptFisher
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "arg", "arg",
        "arg", "body", "fn", "fn", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Probability.AdaptiveTranscriptFisher
