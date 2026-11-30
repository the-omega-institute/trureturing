import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Analytic.Probability.AdaptiveTranscriptFisher

/-! The extension rule observes the conditional outcome law at the appended outcome. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Probability.AdaptiveTranscriptFisher

open _root_.D5.S3.Analytic.Probability.AdaptiveTranscriptFisher
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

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

end Reg.D5.S3.Analytic.Probability.AdaptiveTranscriptFisher
