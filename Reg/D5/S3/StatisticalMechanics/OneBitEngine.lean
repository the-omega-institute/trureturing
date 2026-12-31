import D5.S3.StatisticalMechanics.OneBitEngine
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Source registrations for the public results of `OneBitEngine`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S3.StatisticalMechanics.OneBitEngine.MemorysizePos

open _root_.D5.S3.StatisticalMechanics.OneBitEngine
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    ℕ (fun n => Fin (n + 1)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature
    (fun _ n r => memorySize n r)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun _ _ _ => 0)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ (n : ℕ) (r : Fin (n + 1)),
      0 < R.readout () n r

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have he := h 1 (0 : Fin 2)
  change (0 : ℕ) < 0 at he
  exact (lt_irrefl (0 : ℕ)) he

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨1, (0 : Fin 2), (1 : Fin 2), ?_⟩
  change memorySize 1 0 ≠ memorySize 1 1
  change (2 : ℕ) ≠ 1
  decide

def sourceRegistration :
    Registration arena
      (type_of% @_root_.D5.S3.StatisticalMechanics.OneBitEngine.memorySize_pos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨
    @_root_.D5.S3.StatisticalMechanics.OneBitEngine.memorySize_pos,
    erased,
    erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.StatisticalMechanics.OneBitEngine.memorySize_pos)
      (Realization signature) Unit Unit where
  unitName := .str ``memorySize_pos "__information_unit"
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
    (fun _ n r => memorySize n r)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitEngine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitEngine.MemorysizePos

namespace Reg.D5.S3.StatisticalMechanics.OneBitEngine.MemorySizeProd

open _root_.D5.S3.StatisticalMechanics.OneBitEngine
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    ℕ (fun n => Fin (n + 1)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature
    (fun _ n r => memorySize n r)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun _ _ _ => 1)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ,
    (∏ r : Fin (n + 1), R.readout () n r) = 2

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have he := h 0
  change (∏ _r : Fin (0 + 1), (1 : ℕ)) = 2 at he
  rw [Finset.prod_const_one] at he
  exact (by decide : (1 : ℕ) ≠ 2) he

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨1, (0 : Fin 2), (1 : Fin 2), ?_⟩
  change memorySize 1 0 ≠ memorySize 1 1
  change (2 : ℕ) ≠ 1
  decide

def sourceRegistration :
    Registration arena (type_of% @memorySize_prod) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@memorySize_prod, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@memorySize_prod) (Realization signature) Unit Unit where
  unitName := .str ``memorySize_prod "__information_unit"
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
    (fun _ n r => memorySize n r)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitEngine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitEngine.MemorySizeProd

namespace Reg.D5.S3.StatisticalMechanics.OneBitEngine.ExistsFixedEngine

open _root_.D5.S3.StatisticalMechanics.OneBitEngine
open _root_.D5.S3.StatisticalMechanics.OneBitGain
open _root_.D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

universe u

private abbrev Params :=
  Σ n : ℕ, Fin (n + 1) → ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Params (fun p => Fin (p.1 + 1)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p j => p.2 j) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {B : Type u} [Fintype B] [DecidableEq B] [Nonempty B]
    (π : B → ℝ) (label : B → Bool)
    (hπ : ∀ b, 0 < π b) (hs : ∑ b, π b = 1)
    (r q τ : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 2) (hq : 1 ≤ q)
    (ht : τ = r / (1000 * q)) (hm : ∀ i, r ≤ oppositeMass π label i),
    ∃ (n : ℕ)
      (g : ∀ j, Generator (B × Fin (memorySize n j)))
      (time : Fin (n+1) → ℝ) (u : Memory n → ℝ),
      (∀ j, 0 ≤ R.readout () ⟨n, time⟩ j) ∧
      (∀ v, 0 ≤ u v) ∧ (∑ v, u v = 1) ∧
      ∀ (J : ℕ) (input : Fin J → B) (i : Bool),
        (∑ j, (Real.log (Fintype.card B : ℝ) +
          Real.log (π (input j)) - τ*r/600)) +
          (∑ j, bitBound label τ r i (input j)) ≤
          _root_.D5.S3.StatisticalMechanics.OneBitImprovement.actualMeanWork
            (memorySize n) g time u J input

private theorem uniform_sum :
    (∑ _b : ULift.{u} Bool, (1 / 2 : ℝ)) = 1 := by
  calc
    _ = ∑ _b : Bool, (1 / 2 : ℝ) :=
      Equiv.sum_comp
        (Equiv.ulift : ULift.{u} Bool ≃ Bool)
        (fun _ : Bool => (1 / 2 : ℝ))
    _ = 1 := by norm_num [Fintype.sum_bool]

private theorem uniform_mass (i : Bool) :
    (1 / 2 : ℝ) ≤ oppositeMass
      (fun _ : ULift.{u} Bool => (1 / 2 : ℝ))
      (fun b => b.down) i := by
  unfold oppositeMass
  have he :
      (∑ b : ULift.{u} Bool,
        if b.down = i then (0 : ℝ) else 1 / 2) =
      ∑ b : Bool, if b = i then (0 : ℝ) else 1 / 2 :=
    Equiv.sum_comp
      (Equiv.ulift : ULift.{u} Bool ≃ Bool)
      (fun b : Bool => if b = i then (0 : ℝ) else 1 / 2)
  rw [he]
  cases i <;> norm_num [Fintype.sum_bool]

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  let π : ULift.{u} Bool → ℝ := fun _ => 1 / 2
  let label : ULift.{u} Bool → Bool := fun b => b.down
  have hπ : ∀ b, 0 < π b := by
    intro b
    norm_num [π]
  have hs : ∑ b, π b = 1 := uniform_sum.{u}
  have hm : ∀ i, (1 / 2 : ℝ) ≤ oppositeMass π label i :=
    uniform_mass.{u}
  obtain ⟨n, g, time, u, htime, _, _, _⟩ :=
    @h (ULift.{u} Bool) _ _ _ π label hπ hs
      (1 / 2) 1 ((1 / 2) / (1000 * 1))
      (by norm_num) le_rfl le_rfl rfl hm
  have hzero := htime (0 : Fin (n + 1))
  change (0 : ℝ) ≤ -1 at hzero
  norm_num at hzero

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  let t : Fin 2 → ℝ := fun j => if j = 0 then 0 else 1
  refine ⟨⟨1, t⟩, 0, 1, ?_⟩
  change t 0 ≠ t 1
  norm_num [t]

def sourceRegistration :
    Registration arena.{u} (type_of% @exists_fixed_engine.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_fixed_engine.{u}, erased, erased_fails.{u}⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual erased erased_fails.{u}
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_fixed_engine.{u}) (Realization signature) Unit Unit where
  unitName := .str ``exists_fixed_engine "__information_unit"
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
    (fun _ p j => p.2 j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitEngine
    definition := none
    coordinates := #[16, 18]
    readouts := #[{
      path := #[
        "body", "body", "body", "body",
        "body", "body", "body", "body",
        "body", "body", "body", "body",
        "body", "body", "body", "body",
        "arg", "body", "arg", "body",
        "arg", "body", "arg", "body",
        "fn", "arg", "body", "arg"]
      stateBinder := 20
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitEngine.ExistsFixedEngine

namespace Reg.D5.S3.StatisticalMechanics.OneBitEngine.TwoStatesWorkExplicit

open _root_.D5.S3.StatisticalMechanics.OneBitImprovement
open _root_.D5.S3.StatisticalMechanics.OneBitGain
open _root_.D5.S3.StatisticalMechanics.OneBitEvidence
open _root_.D5.S3.StatisticalMechanics.OneBitTransport
open _root_.D5.S3.StatisticalMechanics.OneBitRefresh
open _root_.D5.S3.StatisticalMechanics.OneBitEngine
open _root_.D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => (p : ℝ)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d p q : ℕ)
      (hd : 2 ≤ d) (_hp : 0 < p) (_hq : 0 < q),
    let B := Fin (q * p) → Fin d
    let read := alignedRead d p q
    let a := alignedZeroWord hd p
    let H := targetEntropy read
    let h := fun b : B => H 1 (fun _ => b)
    let S := oneSegmentSum q h
    let π := oneSegmentLaw q h
    let cls := classBit read a
    let r := min (oppositeMass π cls false) (oppositeMass π cls true)
    let margin : ℝ :=
      r ^ 2 / (600000 * (q : ℝ) ^ 2 * R.readout () () p)
    ∃ (n : ℕ)
      (g : ∀ j, Generator (B × Fin (memorySize n j)))
      (time : Fin (n+1) → ℝ) (u : Memory n → ℝ),
      (∀ j, 0 ≤ time j) ∧ (∀ v, 0 ≤ u v) ∧ (∑ v, u v = 1) ∧
      0 < margin ∧ ∀ J : ℕ, 0 < J → ∀ input : Fin J → B,
        Real.log (d : ℝ) - H J input / (p : ℝ) -
          actualMeanWork (memorySize n) g time u J input /
            (((q * p : ℕ) : ℝ) * (J : ℝ)) ≤
          Real.log S / ((q * p : ℕ) : ℝ) - margin

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨n, g, time, u, ht, hu, hs, hpos, hw⟩ :=
    h 2 1 1 (by decide) (by decide) (by decide)
  have hz : erased.readout () () 1 = (0 : ℝ) := rfl
  rw [hz, mul_zero, div_zero] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  change ((1 : ℕ) : ℝ) ≠ ((2 : ℕ) : ℝ)
  norm_num

def sourceRegistration :
    Registration arena (type_of% @two_states_work_explicit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@two_states_work_explicit, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@two_states_work_explicit) (Realization signature) Unit Unit where
  unitName := .str ``two_states_work_explicit "__information_unit"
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
    (fun _ _ p => (p : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitEngine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body",
        "value", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitEngine.TwoStatesWorkExplicit

namespace Reg.D5.S3.StatisticalMechanics.OneBitEngine.TwoStatesWork

open _root_.D5.S3.StatisticalMechanics.OneBitEngine
open _root_.D5.S3.StatisticalMechanics.OneBitImprovement
open _root_.D5.S3.StatisticalMechanics.OneBitGain
open _root_.D5.S3.StatisticalMechanics.OneBitEvidence
open _root_.D5.S3.StatisticalMechanics.OneBitTransport
open _root_.D5.S3.StatisticalMechanics.OneBitRefresh
open _root_.D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

open scoped BigOperators

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => p) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ (d p q : ℕ) (hd : 2 ≤ d) (hp : 0 < p) (hq : 0 < q),
      let B := Fin (q * p) → Fin d
      let H := targetEntropy (alignedRead d p q)
      ∃ (n : ℕ)
        (g : ∀ j, Generator (B × Fin (memorySize n j)))
        (time : Fin (n+1) → ℝ) (u : Memory n → ℝ),
        (∀ j, 0 ≤ time j) ∧ (∀ v, 0 ≤ u v) ∧ (∑ v, u v = 1) ∧
        ∃ margin : ℝ, 0 < margin ∧ ∀ J : ℕ, 0 < J →
          ∀ input : Fin J → B,
          Real.log (d : ℝ) - H J input / (p : ℝ) -
            actualMeanWork (memorySize n) g time u J input /
              (((q * R.readout () () p : ℕ) : ℝ) * (J : ℝ)) ≤
            Real.log (oneSegmentSum q (fun b => H 1 (fun _ => b))) /
              ((q * p : ℕ) : ℝ) - margin

/-- A normalized finite law has a mass at least its uniform mass. -/
private theorem exists_large_mass
    {B : Type} [Fintype B] [Nonempty B]
    (π : B → ℝ) (hs : ∑ b, π b = 1) :
    ∃ b : B, 1 ≤ (Fintype.card B : ℝ) * π b := by
  by_contra! hbad
  have hlt :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun b _ => hbad b)
  rw [← Finset.mul_sum, hs, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at hlt
  exact (lt_irrefl _) hlt

/-- With unit segment parameters, some block reaches the baseline
    when the work term is erased. -/
private theorem unit_baseline
    {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (hc : Fintype.card B = 2 ^ (1 * 1))
    (H : B → ℝ) :
    ∃ b : B,
      Real.log (oneSegmentSum 1 H) ≤ Real.log (2 : ℝ) - H b := by
  obtain ⟨b, hb⟩ :=
    exists_large_mass (oneSegmentLaw 1 H) (oneSegmentLaw_sum 1 H)
  have hn : (0 : ℝ) < (Fintype.card B : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hp : 0 < oneSegmentLaw 1 H b :=
    oneSegmentLaw_pos 1 H b
  have hlog := Real.log_nonneg hb
  rw [Real.log_mul hn.ne' hp.ne'] at hlog
  have hid := oneSegment_log_identity 2 1 1 hc H b
  rw [hid] at hlog
  norm_num at hlog
  exact ⟨b, by linarith only [hlog]⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let B := Fin (1 * 1) → Fin 2
  let H := targetEntropy (alignedRead 2 1 1)
  have hc : Fintype.card B = 2 ^ (1 * 1) := by
    simp [B, Fintype.card_fun]
  obtain ⟨b, hb⟩ :=
    unit_baseline hc (fun b : B => H 1 (fun _ => b))
  obtain ⟨n, g, time, u, _, _, _, margin, hm, hwork⟩ :=
    h 2 1 1 (by decide) (by decide) (by decide)
  have hw := hwork 1 Nat.zero_lt_one (fun _ => b)
  change
    Real.log (2 : ℝ) - H 1 (fun _ => b) / ((1 : ℕ) : ℝ) -
      actualMeanWork (memorySize n) g time u 1 (fun _ => b) /
        (((1 * 0 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) ≤
      Real.log (oneSegmentSum 1 (fun x : B => H 1 (fun _ => x))) /
        ((1 * 1 : ℕ) : ℝ) - margin at hw
  simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, div_zero,
    sub_zero, Nat.mul_one, Nat.cast_one, div_one] at hw
  exact (not_le_of_gt (sub_lt_self _ hm)) (hb.trans hw)

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  change (1 : ℕ) ≠ 2
  decide

def sourceRegistration :
    Registration arena
      (type_of%
        @_root_.D5.S3.StatisticalMechanics.OneBitEngine.two_states_work) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨
    @_root_.D5.S3.StatisticalMechanics.OneBitEngine.two_states_work,
    erased,
    erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.StatisticalMechanics.OneBitEngine.two_states_work)
      (Realization signature) Unit Unit where
  unitName := .str ``two_states_work "__information_unit"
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
  readout := some (realize signature (fun _ _ p => p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitEngine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body",
        "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg",
        "arg", "body",
        "arg",
        "body", "body", "body",
        "fn", "arg",
        "arg",
        "arg",
        "fn", "arg",
        "arg",
        "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitEngine.TwoStatesWork

namespace Reg.D5.S3.StatisticalMechanics.OneBitEngine.AdmitsimprovementIff

open _root_.D5.S3.StatisticalMechanics.OneBitEngine
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ cap => cap) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ (d p q cap : ℕ)
      (hd : 2 ≤ d) (hp : 0 < p) (hq : 0 < q),
      admitsImprovement d p q cap ↔ 2 ≤ R.readout () () cap

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have he := h 2 1 1 2 (by decide) (by decide) (by decide)
  have hi : admitsImprovement 2 1 1 2 :=
    (_root_.D5.S3.StatisticalMechanics.OneBitEngine.admitsImprovement_iff
      2 1 1 2 (by decide) (by decide) (by decide)).mpr le_rfl
  have hz : (2 : ℕ) ≤ 0 := he.mp hi
  norm_num at hz

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 2, ?_⟩
  change (0 : ℕ) ≠ 2
  decide

def sourceRegistration :
    Registration arena
      (type_of% @_root_.D5.S3.StatisticalMechanics.OneBitEngine.admitsImprovement_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨
    @_root_.D5.S3.StatisticalMechanics.OneBitEngine.admitsImprovement_iff,
    erased,
    erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.StatisticalMechanics.OneBitEngine.admitsImprovement_iff)
      (Realization signature) Unit Unit where
  unitName := .str ``admitsImprovement_iff "__information_unit"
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
  readout := some (realize signature (fun _ _ cap => cap) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitEngine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitEngine.AdmitsimprovementIff

namespace Reg.D5.S3.StatisticalMechanics.OneBitEngine.MinimumBudget

open _root_.D5.S3.StatisticalMechanics.OneBitEngine
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ cap => cap) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ (d p q : ℕ) (hd : 2 ≤ d) (hp : 0 < p) (hq : 0 < q),
      IsLeast {cap | admitsImprovement d p q (R.readout () () cap)} 2

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hleast := h 2 1 1 (by decide) (by decide) (by decide)
  have hmem : admitsImprovement 2 1 1 0 := hleast.1
  have hlower : ∀ ⦃cap : ℕ⦄, admitsImprovement 2 1 1 0 → 2 ≤ cap :=
    hleast.2
  have hbad : (2 : ℕ) ≤ 1 := hlower (cap := 1) hmem
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hbad

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  change (1 : ℕ) ≠ 2
  decide

def sourceRegistration :
    Registration arena
      (type_of% @_root_.D5.S3.StatisticalMechanics.OneBitEngine.minimum_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨
    @_root_.D5.S3.StatisticalMechanics.OneBitEngine.minimum_budget,
    erased,
    erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.StatisticalMechanics.OneBitEngine.minimum_budget)
      (Realization signature) Unit Unit where
  unitName := .str ``minimum_budget "__information_unit"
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
  readout := some (realize signature (fun _ _ cap => cap) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitEngine
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitEngine.MinimumBudget

end
