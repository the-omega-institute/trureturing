import D5.S3.StatisticalMechanics.OneBitImprovement
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source registrations for the one-segment bounds and the singleton converse. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S3.StatisticalMechanics.OneBitImprovement.NoSingleton

open _root_.D5.S3.StatisticalMechanics.OneBitImprovement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => d) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d p q : ℕ) (_hd : 2 ≤ d) (_hp : 0 < p) (_hq : 0 < q),
    ¬ singletonImprovement (R.readout () () d) p q

private theorem zero_alphabet : singletonImprovement 0 1 1 := by
  classical
  unfold singletonImprovement
  dsimp only
  refine ⟨1, fun _ => 1, Nat.zero_lt_one,
    fun _ => Nat.zero_lt_one, by simp, ?_⟩
  dsimp only
  refine ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r z z' _
    exact le_rfl
  · intro r z
    simp
  · intro r z z'
    simp
  · intro r
    exact le_rfl
  · intro u
    exact zero_le_one
  · simp [Fintype.sum_unique]
  · exact ⟨1, zero_lt_one, fun J hJ input =>
      Fin.elim0 (input ⟨0, hJ⟩ ⟨0, by decide⟩)⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact h 2 1 1 (by decide) (by decide) (by decide) zero_alphabet

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 2, 3, ?_⟩
  change (2 : ℕ) ≠ 3
  decide

def sourceRegistration :
    Registration arena (type_of% @no_singleton) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@no_singleton, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@no_singleton) (Realization signature) Unit Unit where
  unitName := .str ``no_singleton "__information_unit"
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
  readout := some (realize signature (fun _ _ d => d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitImprovement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body",
        "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitImprovement.NoSingleton

namespace Reg.D5.S3.StatisticalMechanics.OneBitImprovement.SingletonRegret

open _root_.D5.S3.StatisticalMechanics.OneBitImprovement
open _root_.D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators Matrix.Norms.Operator

universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => d) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {B : Type u} [Fintype B] [DecidableEq B] {L : ℕ}
    [Nonempty B] (d p q : ℕ)
    (_hp : 0 < p) (_hq : 0 < q)
    (_hcard : Fintype.card B = d ^ (q * p))
    (H : B → ℝ) (s : Fin L → ℕ)
    (_hs : ∀ r, 0 < s r) (_hprod : (∏ r, s r) ≤ 1)
    (g : ∀ r, Generator (B × Fin (s r)))
    (time : Fin L → ℝ) (_ht : ∀ r, 0 ≤ time r)
    (initial : Joint s → ℝ) (_hi : ∑ v, initial v = 1),
    ∃ b : B,
      Real.log (oneSegmentSum q H) / ((q * p : ℕ) : ℝ) ≤
        Real.log (R.readout () () d : ℝ) - H b / (p : ℝ) -
          actualMeanWork s g time initial 1 (fun _ => b) /
            (((q * p : ℕ) : ℝ) * ((1 : ℕ) : ℝ))

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  let B := ULift.{u} Bool
  let s : Fin 0 → ℕ := fun _ => 1
  let g : ∀ r, Generator (B × Fin (s r)) := fun r => Fin.elim0 r
  let time : Fin 0 → ℝ := fun _ => 0
  let initial : Joint s → ℝ := fun _ => 1
  let H : B → ℝ := fun _ => 0
  have hc : Fintype.card B = 2 := by
    simpa [B] using
      (Fintype.card_congr (Equiv.ulift : ULift.{u} Bool ≃ Bool))
  have hcard : Fintype.card B = 2 ^ (1 * 1) := by
    simpa using hc
  have hj : Fintype.card (Joint s) = 1 := by
    simp [Joint, s]
  obtain ⟨inst⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hj
  letI : Unique (Joint s) := inst
  have hi : ∑ v, initial v = 1 := by
    rw [Fintype.sum_unique]
  obtain ⟨b, hb⟩ := @h B _ _ 0 _ 2 1 1
    Nat.zero_lt_one Nat.zero_lt_one hcard H s
    (fun r => Fin.elim0 r) (by simp [s]) g time
    (fun r => Fin.elim0 r) initial hi
  have hsum : oneSegmentSum 1 H = (2 : ℝ) := by
    simp [oneSegmentSum, H, hc]
  have hw : actualMeanWork s g time initial 1 (fun _ => b) = 0 := by
    simp only [actualMeanWork, List.ofFn_succ, List.ofFn_zero,
      List.foldl_cons, List.foldl_nil]
    <;> rfl
  have hbad : Real.log (2 : ℝ) ≤ 0 := by
    rw [hsum, hw] at hb
    simpa [erased, realize, H, Real.log_zero] using hb
  exact (not_le_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))) hbad

def sourceRegistration :
    Registration arena.{u} (type_of% @singleton_one_segment_regret.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@singleton_one_segment_regret.{u}, erased, erased_fails.{u}⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual erased erased_fails.{u}
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@singleton_one_segment_regret.{u}) (Realization signature) Unit Unit where
  unitName := .str ``singleton_one_segment_regret "__information_unit"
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
  readout := some (realize signature (fun _ _ d => d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitImprovement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitImprovement.SingletonRegret

namespace Reg.D5.S3.StatisticalMechanics.OneBitImprovement.SingletonMargin

open _root_.D5.S3.StatisticalMechanics.OneBitImprovement
open _root_.D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => d) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {B : Type u} [Fintype B] [DecidableEq B] {L : ℕ} [Nonempty B]
    (d p q : ℕ) (_hp : 0 < p) (_hq : 0 < q)
    (_hcard : Fintype.card B = d ^ (q * p))
    (entropy : (J : ℕ) → (Fin J → B) → ℝ)
    (s : Fin L → ℕ) (_hs : ∀ r, 0 < s r) (_hprod : (∏ r, s r) ≤ 1)
    (g : ∀ r, Generator (B × Fin (s r)))
    (time : Fin L → ℝ) (_ht : ∀ r, 0 ≤ time r)
    (initial : Joint s → ℝ) (_hi : ∑ v, initial v = 1),
    ¬ ∃ margin : ℝ, 0 < margin ∧
      ∀ J : ℕ, 0 < J → ∀ input : Fin J → B,
        Real.log (R.readout () () d : ℝ) - entropy J input / (p : ℝ) -
          actualMeanWork s g time initial J input /
            (((q * p : ℕ) : ℝ) * (J : ℝ)) ≤
          Real.log (∑ b : B, Real.exp (-(q : ℝ) * entropy 1 (fun _ => b))) /
            ((q * p : ℕ) : ℝ) - margin

private theorem fold_snd {A X : Type*} (f : A × ℝ → X → A × ℝ)
    (hf : ∀ a x, (f a x).2 = a.2) (xs : List X) (a : A × ℝ) :
    (xs.foldl f a).2 = a.2 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, hf]

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  let B := ULift.{u} Bool
  let s : Fin 0 → ℕ := fun _ => 1
  let g : ∀ r, Generator (B × Fin (s r)) := fun r => Fin.elim0 r
  let t : Fin 0 → ℝ := fun _ => 0
  let initial : Joint s → ℝ := fun _ => 1
  let H : (J : ℕ) → (Fin J → B) → ℝ := fun _ _ => 0
  have hc : Fintype.card B = 2 ^ (1 * 1 : ℕ) := by simp [B]
  have hi : ∑ v, initial v = 1 := by
    simp [initial, Joint, Fintype.card_pi]
  have hw (J : ℕ) (input : Fin J → B) :
      actualMeanWork s g t initial J input = 0 := by
    unfold actualMeanWork
    dsimp only
    apply fold_snd
    intro a x
    simp only [List.ofFn_zero, List.foldl_nil]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply h (B := B) (L := 0) 2 1 1 Nat.zero_lt_one Nat.zero_lt_one hc H s
    (fun _ => Nat.zero_lt_one) (by simp [s]) g t (fun _ => le_rfl) initial hi
  refine ⟨Real.log 2 / 2, by linarith, ?_⟩
  intro J _ input
  rw [hw]
  have hz : (∑ b : B, Real.exp (-((1 : ℕ) : ℝ) * H 1 (fun _ => b))) = 2 := by
    simp [H, B]
  rw [hz]
  simp only [erased, realize, H, Nat.cast_zero, Real.log_zero, Nat.cast_one,
    one_mul, div_one, zero_div, sub_zero]
  <;> linarith

def sourceRegistration :
    Registration arena.{u} (type_of% @singleton_no_uniform_margin.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@singleton_no_uniform_margin.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 2, ?_⟩
    change (0 : ℕ) ≠ 2
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@singleton_no_uniform_margin.{u}) (Realization signature) Unit Unit where
  unitName := .str ``singleton_no_uniform_margin "__information_unit"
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
  readout := some (realize signature (fun _ _ d => d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitImprovement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitImprovement.SingletonMargin

namespace Reg.D5.S3.StatisticalMechanics.OneBitImprovement.OneSegmentLawPos

open _root_.D5.S3.StatisticalMechanics.OneBitImprovement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

universe u

private abbrev Params := Σ B : Type u, Fintype B × ℕ × (B → ℝ)

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Params.{u} (fun p => p.1) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature
    (fun _ p b => @oneSegmentLaw p.1 p.2.1 p.2.2.1 p.2.2.2 b)
    (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {B : Type u} [f : Fintype B] [DecidableEq B] [Nonempty B]
    (q : ℕ) (H : B → ℝ) (b : B),
    (0 : ℝ) < R.readout () ⟨B, f, q, H⟩ b

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have he := @h PUnit.{u+1} _ _ _ 1 (fun _ => 0) PUnit.unit
  change (0 : ℝ) < 0 at he
  exact (lt_irrefl (0 : ℝ)) he

private theorem dependence :
    ObservationalDependence signature.{u} actual := by
  intro _
  let H : ULift.{u} Bool → ℝ := fun b => if b.down then 1 else 0
  refine ⟨⟨ULift.{u} Bool, inferInstance, 1, H⟩,
    ⟨false⟩, ⟨true⟩, ?_⟩
  change oneSegmentLaw 1 H ⟨false⟩ ≠ oneSegmentLaw 1 H ⟨true⟩
  have hs : 0 < oneSegmentSum 1 H := by
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  intro he
  unfold oneSegmentLaw at he
  have hm := congrArg (fun x : ℝ => x * oneSegmentSum 1 H) he
  rw [div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne'] at hm
  have hexp := Real.exp_injective hm
  simp [H] at hexp

def sourceRegistration :
    Registration arena.{u} (type_of% @oneSegmentLaw_pos.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@oneSegmentLaw_pos.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@oneSegmentLaw_pos.{u}) (Realization signature.{u}) Unit Unit where
  unitName := .str ``oneSegmentLaw_pos "__information_unit"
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
  readout := some (realize signature
    (fun _ p b => @oneSegmentLaw p.1 p.2.1 p.2.2.1 p.2.2.2 b)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitImprovement
    definition := none
    coordinates := #[0, 1, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.StatisticalMechanics.OneBitImprovement.OneSegmentLawPos

noncomputable section

namespace Reg.D5.S3.StatisticalMechanics.OneBitImprovement.OneSegmentLawSum

open _root_.D5.S3.StatisticalMechanics.OneBitImprovement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

universe u

private abbrev Params :=
  Σ B : Type u, Σ _ : Fintype B, Σ _ : ℕ, B → ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Params.{u} (fun p => p.1) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature
    (fun _ p b => @oneSegmentLaw p.1 p.2.1 p.2.2.1 p.2.2.2 b)
    (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {B : Type u} [f : Fintype B] [DecidableEq B] [Nonempty B]
    (q : ℕ) (H : B → ℝ),
    (∑ b : B, R.readout () ⟨B, f, q, H⟩ b) = 1

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have he := @h PUnit.{u+1} _ _ _ 0 (fun _ => 0)
  change (∑ _b : PUnit.{u+1}, (0 : ℝ)) = 1 at he
  exact zero_ne_one (by simpa only [Finset.sum_const_zero] using he)

private theorem dependence :
    ObservationalDependence signature.{u} actual := by
  intro _
  let H : ULift.{u} Bool → ℝ := fun b => if b.down then 1 else 0
  refine ⟨⟨ULift.{u} Bool, inferInstance, 1, H⟩,
    ⟨false⟩, ⟨true⟩, ?_⟩
  change oneSegmentLaw 1 H ⟨false⟩ ≠ oneSegmentLaw 1 H ⟨true⟩
  have hz : 0 < oneSegmentSum 1 H :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  intro he
  unfold oneSegmentLaw at he
  have hm := congrArg (fun x : ℝ => x * oneSegmentSum 1 H) he
  simp only [div_mul_cancel₀ _ hz.ne'] at hm
  have ha := Real.exp_injective hm
  simp [H] at ha

def sourceRegistration :
    Registration arena.{u} (type_of% @oneSegmentLaw_sum.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@oneSegmentLaw_sum.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@oneSegmentLaw_sum.{u}) (Realization signature.{u}) Unit Unit where
  unitName := .str ``oneSegmentLaw_sum "__information_unit"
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
  readout := some (realize signature
    (fun _ p b => @oneSegmentLaw p.1 p.2.1 p.2.2.1 p.2.2.2 b)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitImprovement
    definition := none
    coordinates := #[0, 1, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitImprovement.OneSegmentLawSum

end

namespace Reg.D5.S3.StatisticalMechanics.OneBitImprovement.OneSegmentLogIdentity

open _root_.D5.S3.StatisticalMechanics.OneBitImprovement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ B : Type u, B → ℝ) (fun p => p.1) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p b => p.2 b) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {B : Type u} [Fintype B] [DecidableEq B] [Nonempty B] (d p q : ℕ)
    (_hcard : Fintype.card B = d ^ (q * p)) (H : B → ℝ) (b : B),
    Real.log (Fintype.card B : ℝ) + Real.log (oneSegmentLaw q H b) =
      ((q * p : ℕ) : ℝ) * Real.log (d : ℝ) -
        Real.log (oneSegmentSum q H) -
          (q : ℝ) * R.readout () ⟨B, H⟩ b

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  let B := ULift.{u} Bool
  let H : B → ℝ := fun x => if x.down then 1 else 0
  let b : B := ⟨true⟩
  have hc : Fintype.card B = 2 ^ (1 * 1 : ℕ) := by
    simp [B]
  have he := @h B _ _ _ 2 1 1 hc H b
  have ht := oneSegment_log_identity 2 1 1 hc H b
  have hb : H b = 1 := rfl
  have hz : erased.readout () ⟨B, H⟩ b = 0 := rfl
  rw [hz, mul_zero, sub_zero] at he
  rw [hb] at ht
  norm_num only [Nat.cast_mul, Nat.cast_one, one_mul] at he ht
  linarith only [he, ht]

private theorem dependence :
    ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} Bool, fun x => if x.down then 1 else 0⟩,
    ⟨false⟩, ⟨true⟩, ?_⟩
  change (0 : ℝ) ≠ 1
  exact zero_ne_one

def sourceRegistration :
    Registration arena.{u} (type_of% @oneSegment_log_identity.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@oneSegment_log_identity, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@oneSegment_log_identity.{u}) (Realization signature.{u}) Unit Unit where
  unitName := .str ``oneSegment_log_identity "__information_unit"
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
  readout := some (realize signature (fun _ p b => p.2 b)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitImprovement
    definition := none
    coordinates := #[0, 8]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body",
        "arg", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.StatisticalMechanics.OneBitImprovement.OneSegmentLogIdentity

namespace Reg.D5.S3.StatisticalMechanics.OneBitImprovement.ValueFold

open _root_.D5.S3.StatisticalMechanics.OneBitImprovement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

universe u v

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Type u)
    (fun S => (S → ℝ) × ℝ)
    (fun S => (S → ℝ) × ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ acc => acc) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => (fun _ => 0, 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R :=
    ∀ {State : Type u} {Stage : Type v} [Fintype State]
      (P : Stage → State → State → ℝ)
      (E : Stage → State → ℝ)
      (rs : List Stage) (acc : (State → ℝ) × ℝ) (V : State → ℝ),
      refreshValue V (rs.foldl (refreshStageStep P E) acc) =
        refreshValue (rs.foldr (beforeStage P E) V)
          (R.readout () State acc)

private theorem erased_fails : ¬ arena.{u, v}.Law erased := by
  intro h
  have he := @h PUnit.{u+1} PUnit.{v+1} _
    (fun _ _ _ => 0) (fun _ _ => 0) []
    ((fun _ => 0), 1) (fun _ => 0)
  have hbad : (1 : ℝ) = 0 := by
    simpa [refreshValue, erased, realize] using he
  exact one_ne_zero hbad

private theorem dependence :
    ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨PUnit.{u+1}, ((fun _ => 0), 0), ((fun _ => 0), 1), ?_⟩
  intro h
  have hbad : (0 : ℝ) = 1 := congrArg Prod.snd h
  exact zero_ne_one hbad

def sourceRegistration :
    Registration arena.{u, v} (type_of% @value_fold.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@value_fold.{u, v}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@value_fold.{u, v}) (Realization signature.{u}) Unit Unit where
  unitName := .str ``value_fold "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨sourceRegistration.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ _ acc => acc) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitImprovement
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #[
        "body", "body", "body", "body",
        "body", "body", "body", "body",
        "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.StatisticalMechanics.OneBitImprovement.ValueFold

end
