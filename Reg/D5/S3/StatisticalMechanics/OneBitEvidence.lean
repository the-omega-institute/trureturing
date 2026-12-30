import D5.S3.StatisticalMechanics.OneBitEvidence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Source registrations for the public results of `OneBitEvidence`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S3.StatisticalMechanics.OneBitEvidence.EmpiricalSlack

open _root_.D5.S3.StatisticalMechanics.OneBitEvidence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit
open scoped BigOperators

universe u v

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ q => q) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {A : Type u} {B : Type v} {q : ℕ}
      [DecidableEq A] [Fintype A]
      (read : B → Fin q → A) (hq : 0 < q)
      (a : A) (J : ℕ) (hJ : 0 < J) (input : Fin J → B),
      let K := ∑ i, indicator read a (input i)
      (min K ((J : ℝ) - K) / (J : ℝ)) / (4 * (q : ℝ)) ≤
        (R.readout () () q : ℝ) * (targetEntropy read J input -
          (∑ i, targetEntropy read 1 (fun _ => input i)) / (J : ℝ))

private theorem erased_fails : ¬ arena.{u,v}.Law erased := by
  intro h
  let tape : ULift.{v} (Fin 2) → Fin 1 → ULift.{u} (Fin 2) :=
    fun b _ => ⟨b.down⟩
  let input : Fin 2 → ULift.{v} (Fin 2) :=
    fun i => ⟨i⟩
  let a : ULift.{u} (Fin 2) := ⟨0⟩
  have hf₀ : freq tape (input 0) a = 1 := by
    simp [freq, tape, input, a]
  have hf₁ : freq tape (input 1) a = 0 := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp [freq, tape, input, a, hne]
  have hi₀ : indicator tape a (input 0) = 1 := by
    simp [indicator, hf₀]
  have hi₁ : indicator tape a (input 1) = 0 := by
    simp [indicator, hf₁]
  have hK : (∑ i : Fin 2, indicator tape a (input i)) = 1 := by
    rw [Fin.sum_univ_two, hi₀, hi₁, add_zero]
  have he := @h (ULift.{u} (Fin 2)) (ULift.{v} (Fin 2))
    1 inferInstance inferInstance tape (by decide) a 2 (by decide) input
  have hz : erased.readout () () 1 = 0 := rfl
  dsimp only at he
  rw [hK, hz, Nat.cast_zero, zero_mul] at he
  norm_num at he

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  change (1 : ℕ) ≠ 2
  decide

def sourceRegistration :
    Registration arena.{u,v}
      (type_of%
        @_root_.D5.S3.StatisticalMechanics.OneBitEvidence.empirical_slack.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨
    @_root_.D5.S3.StatisticalMechanics.OneBitEvidence.empirical_slack.{u,v},
    erased,
    erased_fails.{u,v}⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u,v}.Law actual erased erased_fails.{u,v}
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.StatisticalMechanics.OneBitEvidence.empirical_slack.{u,v})
      (Realization signature) Unit Unit where
  unitName := .str ``empirical_slack "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceRegistration.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ q => q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitEvidence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "body",
        "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitEvidence.EmpiricalSlack

namespace Reg.D5.S3.StatisticalMechanics.OneBitEvidence.ExistsMajorityLabelGain

open _root_.D5.S3.StatisticalMechanics.OneBitEvidence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

universe u v

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ J => J) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {A : Type u} {B : Type v} {q J : ℕ} [DecidableEq A]
      (read : B → Fin q → A) (a : A) (input : Fin J → B),
      let K := ∑ j, indicator read a (input j)
      let k := min K ((J : ℝ) - K)
      ∃ i : Bool,
        (∑ j, if classBit read a (input j) ≠ i then (1 : ℝ) else 0) = k ∧
        ∀ gainMatch gainMismatch : ℝ,
          (∑ j, if classBit read a (input j) = i
            then gainMatch else gainMismatch) =
            ((R.readout () () J : ℝ) - k) * gainMatch +
              k * gainMismatch

private theorem erased_fails : ¬ arena.{u,v}.Law erased := by
  intro h
  let read : PUnit.{v+1} → Fin 1 → PUnit.{u+1} :=
    fun _ _ => PUnit.unit
  let a : PUnit.{u+1} := PUnit.unit
  let input : Fin 1 → PUnit.{v+1} := fun _ => PUnit.unit
  let K := ∑ j, indicator read a (input j)
  let k := min K (((1 : ℕ) : ℝ) - K)
  have he :=
    @h PUnit.{u+1} PUnit.{v+1} 1 1 _ read a input
  obtain ⟨i, _, hg⟩ := he
  have heq := hg 1 1
  change
    (∑ j : Fin 1, if classBit read a (input j) = i
      then (1 : ℝ) else 1) =
      (((0 : ℕ) : ℝ) - k) * 1 + k * 1 at heq
  have hl :
      (∑ j : Fin 1, if classBit read a (input j) = i
        then (1 : ℝ) else 1) = 1 := by
    simp
  have hr :
      (((0 : ℕ) : ℝ) - k) * 1 + k * 1 = 0 := by
    rw [Nat.cast_zero]
    ring
  exact one_ne_zero (hl.symm.trans (heq.trans hr))

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

def sourceRegistration :
    Registration arena.{u,v}
      (type_of%
        @_root_.D5.S3.StatisticalMechanics.OneBitEvidence.exists_majority_label_gain.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨
    @_root_.D5.S3.StatisticalMechanics.OneBitEvidence.exists_majority_label_gain.{u,v},
    erased,
    erased_fails.{u,v}⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u,v}.Law actual erased erased_fails.{u,v}
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.StatisticalMechanics.OneBitEvidence.exists_majority_label_gain.{u,v})
      (Realization signature) Unit Unit where
  unitName := .str ``exists_majority_label_gain "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceRegistration.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ J => J) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitEvidence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body",
        "body", "body", "body", "body",
        "body", "body",
        "arg", "body",
        "arg",
        "body", "body",
        "arg",
        "fn", "arg",
        "fn", "arg",
        "fn", "arg",
        "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitEvidence.ExistsMajorityLabelGain

namespace Reg.D5.S3.StatisticalMechanics.OneBitEvidence.AlignedLabelSurjective

open _root_.D5.S3.StatisticalMechanics.OneBitEvidence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ q => q) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {d p q : ℕ} (hd : 2 ≤ d) (_hp : 0 < p) (_hq : 0 < q),
      @Function.Surjective
        (Fin (R.readout () () q * p) → Fin d)
        Bool
        (alignedLabel hd p (R.readout () () q))

private theorem zero_label {d p : ℕ} (hd : 2 ≤ d)
    (b : Fin (0 * p) → Fin d) :
    alignedLabel hd p 0 b = false := by
  unfold alignedLabel
  have hf :
      freq (alignedRead d p 0) b (alignedZeroWord hd p) = 0 := by
    simp [freq]
  rw [hf]
  simp

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hs := @h 2 1 1 (by decide) (by decide) (by decide)
  change @Function.Surjective
    (Fin (0 * 1) → Fin 2) Bool
    (alignedLabel (d := 2) (by decide) 1 0) at hs
  obtain ⟨b, hb⟩ := hs true
  have hz := zero_label (d := 2) (p := 1) (by decide) b
  exact Bool.false_ne_true (hz.symm.trans hb)

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  change (1 : ℕ) ≠ 2
  decide

def sourceRegistration :
    Registration arena (type_of% @alignedLabel_surjective) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@alignedLabel_surjective, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@alignedLabel_surjective) (Realization signature) Unit Unit where
  unitName := .str ``alignedLabel_surjective "__information_unit"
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
  readout := some (realize signature (fun _ _ q => q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitEvidence
    definition := none
    coordinates := #[]
    readouts := #[
      {
        path := #[
          "body", "body", "body", "body", "body", "body",
          "fn", "fn", "arg", "domain", "arg", "fn", "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false
      },
      {
        path := #[
          "body", "body", "body", "body", "body", "body",
          "arg", "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false
      }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitEvidence.AlignedLabelSurjective

namespace Reg.D5.S3.StatisticalMechanics.OneBitEvidence.MinOppositemassBounds

open _root_.D5.S3.StatisticalMechanics.OneBitEvidence
open _root_.D5.S3.StatisticalMechanics.OneBitGain
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit
open scoped BigOperators

universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => r) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {B : Type u} [Fintype B] (π : B → ℝ) (label : B → Bool)
      (hπ : ∀ b, 0 < π b)
      (hs : ∑ b, π b = 1)
      (hl : Function.Surjective label),
      let r := min
        (_root_.D5.S3.StatisticalMechanics.OneBitGain.oppositeMass π label false)
        (_root_.D5.S3.StatisticalMechanics.OneBitGain.oppositeMass π label true)
      0 < R.readout () () r ∧
        r ≤ 1 / 2 ∧
        ∀ i : Bool,
          r ≤ _root_.D5.S3.StatisticalMechanics.OneBitGain.oppositeMass π label i

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  let π : ULift.{u} Bool → ℝ := fun _ => 1 / 2
  let label : ULift.{u} Bool → Bool := fun b => b.down
  have hπ : ∀ b, 0 < π b := by
    intro b
    norm_num [π]
  have hs : ∑ b, π b = 1 := by
    simp only [π, Finset.sum_const, Finset.card_univ,
      Fintype.card_ulift, Fintype.card_bool, nsmul_eq_mul]
    norm_num
  have hl : Function.Surjective label := by
    intro i
    exact ⟨⟨i⟩, rfl⟩
  have he := @h (ULift.{u} Bool) _ π label hπ hs hl
  have hz : (0 : ℝ) < 0 := he.1
  exact (lt_irrefl (0 : ℝ)) hz

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (1 / 4 : ℝ), (1 / 2 : ℝ), ?_⟩
  change (1 / 4 : ℝ) ≠ 1 / 2
  norm_num

def sourceRegistration :
    Registration arena.{u}
      (type_of% @_root_.D5.S3.StatisticalMechanics.OneBitEvidence.min_oppositeMass_bounds.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨
    @_root_.D5.S3.StatisticalMechanics.OneBitEvidence.min_oppositeMass_bounds.{u},
    erased,
    erased_fails.{u}⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual erased erased_fails.{u}
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.StatisticalMechanics.OneBitEvidence.min_oppositeMass_bounds.{u})
      (Realization signature) Unit Unit where
  unitName := .str ``min_oppositeMass_bounds "__information_unit"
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
  readout := some (realize signature
    (fun _ _ r => r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitEvidence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body",
        "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitEvidence.MinOppositemassBounds

end
