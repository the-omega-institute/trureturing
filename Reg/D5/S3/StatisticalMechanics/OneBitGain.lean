import D5.S3.StatisticalMechanics.OneBitGain
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Readouts for the parameter and actual stage estimates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S3.StatisticalMechanics.OneBitGain.FixedParameterGap

open _root_.D5.S3.StatisticalMechanics.OneBitGain
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ τ => τ) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ (r q τ : ℝ),
      0 < r →
      r ≤ 1 / 2 →
      1 ≤ q →
      τ = r / (1000 * q) →
      0 < R.readout () () τ ∧
      τ ≤ 1 / 2000 ∧
      τ * r / 300 ≤
        τ * r / 192 -
          3 * τ ^ 2 / 2 ∧
      3 * τ +
          τ * r / 300 ≤ 1 / (4 * q)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have he := h (1 / 2) 1 (1 / 2000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz : (0 : ℝ) < 0 := by
    exact he.1
  exact (lt_irrefl (0 : ℝ)) hz

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  change (1 : ℝ) ≠ 2
  norm_num

def sourceRegistration :
    Registration arena
      (type_of% @_root_.D5.S3.StatisticalMechanics.OneBitGain.fixed_parameter_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨
    @_root_.D5.S3.StatisticalMechanics.OneBitGain.fixed_parameter_gap,
    erased,
    erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.StatisticalMechanics.OneBitGain.fixed_parameter_gap)
      (Realization signature) Unit Unit where
  unitName := .str ``fixed_parameter_gap "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ τ => τ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitGain
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitGain.FixedParameterGap

namespace Reg.D5.S3.StatisticalMechanics.OneBitGain.ActualGainLower

open _root_.D5.S3.StatisticalMechanics.OneBitGain
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => r) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {B : Type u} [Fintype B] [DecidableEq B]
    (π : B → ℝ) (label : B → Bool)
    (_hπ : ∀ b, 0 < π b) (_hs : ∑ b, π b = 1)
    (r q t : ℝ) (_hr : 0 < r) (_hr' : r ≤ 1 / 2)
    (_hq : 1 ≤ q) (_ht : t = r / (1000 * q))
    (ht0 : 0 ≤ t)
    (_hm : ∀ i, r ≤ oppositeMass π label i)
    (i : Bool) (z : B × Bool),
    (if label z.1 = i then t * R.readout () () r / 300
      else -(3 * t)) ≤ gain π label t ht0 i z

private abbrev binaryMass : ULift.{u} Bool → ℝ :=
  fun _ => 1 / 2

private abbrev binaryLabel : ULift.{u} Bool → Bool :=
  fun b => b.down

private theorem binary_sum :
    ∑ b, binaryMass.{u} b = 1 := by
  let e : Bool ≃ ULift.{u} Bool := Equiv.ulift.symm
  rw [← Equiv.sum_comp e, Fintype.sum_bool]
  norm_num [binaryMass]

private theorem binary_opposite (i : Bool) :
    (1 : ℝ) / 2 ≤ oppositeMass binaryMass.{u} binaryLabel i := by
  let e : Bool ≃ ULift.{u} Bool := Equiv.ulift.symm
  unfold oppositeMass
  rw [← Equiv.sum_comp e, Fintype.sum_bool]
  cases i <;> norm_num [e, binaryMass, binaryLabel]

private theorem time_nonneg : (0 : ℝ) ≤ 1 / 2000 := by
  norm_num

private def witnessGain.{v} : ℝ :=
  gain binaryMass.{v} binaryLabel (1 / 2000) time_nonneg
    false (⟨false⟩, false)

private def erased.{v} : Realization signature :=
  realize signature
    (fun _ _ _ => 600000 * (witnessGain.{v} + 1))
    (fun e => nomatch e)

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have he := @h (ULift.{u} Bool) _ _
    binaryMass binaryLabel
    (by intro b; norm_num [binaryMass])
    binary_sum
    (1 / 2) 1 (1 / 2000)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) time_nonneg binary_opposite
    false (⟨false⟩, false)
  rw [if_pos (show binaryLabel (⟨false⟩ : ULift.{u} Bool) = false from rfl)] at he
  change (1 : ℝ) / 2000 * (600000 * (witnessGain.{u} + 1)) / 300
    ≤ witnessGain.{u} at he
  linarith only [he]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℝ) ≠ 1
  exact zero_ne_one

def sourceRegistration :
    Registration arena.{u} (type_of% @actual_gain_lower.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_gain_lower.{u}, erased.{u}, erased_fails.{u}⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual erased.{u} erased_fails.{u}
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@actual_gain_lower.{u}) (Realization signature) Unit Unit where
  unitName := .str ``actual_gain_lower "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => r)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitGain
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitGain.ActualGainLower

end
