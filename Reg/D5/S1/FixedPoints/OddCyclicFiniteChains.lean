import Reg.D5.S1.FixedPoints.CyclicFiniteChains
import D5.S1.FixedPoints.OddCyclicFiniteChains

/-! Source-bound observations for odd-sign synchronous cyclic rank dynamics. -/

namespace Reg.D5.S1.FixedPoints.OddCyclicFiniteChains

open LeanInformationAudit Function
open Fin.NatCast
open _root_.D5.S1.FixedPoints.CyclicFiniteChains hiding synchronous_acceptance period_spectrum periodicWord
open _root_.D5.S1.FixedPoints.OddCyclicFiniteChains
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
noncomputable section

private abbrev Ranks (k : ℕ) := Fin k → ℕ
private abbrev Edges (k : ℕ) := Fin k → ℕ → ℕ
private abbrev System := Σ k : ℕ, Edges k
private abbrev Run := Σ k : ℕ, Σ _ : Ranks k, Σ _ : Edges k, Σ _ : Fin k, Σ _ : ℕ, ℕ

private theorem seam_single (f : Edges 1) (h : Antitone (f 0)) : SingleSeam f 0 :=
  ⟨h, fun i hi => (hi (Subsingleton.elim i 0)).elim⟩

private theorem seam_zero : SingleSeam (fun _ : Fin 1 => fun _ => 0) 0 :=
  seam_single _ antitone_const

private abbrev flipBit : Edges 1 := fun _ a => 1 - a

private theorem round_flip (x : Ranks 1) (i : Fin 1) : (tick flipBit)^[2] x i = 1 - (1 - x i) := by
  simp [iterate_succ_apply', tick, flipBit]

private theorem zero_ranks_card :
    (periodicRanks (fun _ : Fin 1 => 1) (fun _ _ => 0) (0 + 1)).card = 1 := by
  classical
  simp [periodicRanks, fixedRanks, round, travel, Finset.filter_singleton]


namespace Rounds

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature System (fun p => Ranks p.1) (fun p => Ranks p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => (tick p.2)^[2 * p.1] x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k) (f : Edges k)
    (seam : Fin k) (_hf : SingleSeam f seam) (x : Ranks k) (_hx : Valid n x),
    (x ∈ periodicPts (tick f) ↔ R.readout () ⟨k, f⟩ x = x) ∧
      ((tick f)^[2 * k] x = x ↔ ∀ i, x i ∈ periodicRanks n f i)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let x : Ranks 1 := fun _ => 1
  have hper : x ∈ periodicPts (tick flipBit) := mk_mem_periodicPts (n := 2) (by decide) (by
    funext i
    rw [round_flip]
    rfl)
  have bad := (@h 1 inferInstance (fun _ => 2) flipBit 0
    (seam_single _ (by intro a b h; exact Nat.sub_le_sub_left h 1)) x
    (fun _ => Nat.lt_succ_self 1)).1.mp hper
  exact _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.one_ne_zero_ranks bad.symm

def family : Registration arena (type_of% @periodic_iff_two_rounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@periodic_iff_two_rounds, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, flipBit⟩, (fun _ => 1), (fun _ => 0), ?_⟩
    intro h
    have he := congrFun h (0 : Fin 1)
    change (tick flipBit)^[2] (fun _ : Fin 1 => 1) 0 =
      (tick flipBit)^[2] (fun _ : Fin 1 => 0) 0 at he
    rw [round_flip, round_flip] at he
    omega

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@periodic_iff_two_rounds) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.OddCyclicFiniteChains.periodic_iff_two_rounds.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.OddCyclicFiniteChains.Rounds.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.OddCyclicFiniteChains
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rounds

namespace Rotation

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature System (fun p => Ranks p.1) (fun p => Ranks p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => tick p.2 x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k) (f : Edges k)
    (seam : Fin k) (hf : SingleSeam f seam)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (_hn : ∀ i, 0 < n i),
    (∀ w, R.readout () ⟨k, f⟩ (periodicWord n f seam hf hb w).val =
      (periodicWord n f seam hf hb (wordTick seam w)).val) ∧
    ∀ i, (periodicRanks n f i).card = (periodicRanks n f (seam + 1)).card ∧
      1 ≤ (periodicRanks n f i).card ∧ (periodicRanks n f i).card ≤ n i

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let n : Ranks 1 := fun _ => 1
  let f : Edges 1 := fun _ _ => 0
  let w : Fin 1 → Fin (periodicRanks n f (0 + 1)).card :=
    fun _ => ⟨0, by rw [zero_ranks_card]; decide⟩
  have he := (@h 1 inferInstance n f 0 seam_zero _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.zero_bounds (fun _ => Nat.one_pos)).1 w
  have hv := congrFun he (0 : Fin 1)
  change 1 = _ at hv
  have hvalid := (periodicWord n f 0 seam_zero _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.zero_bounds (wordTick 0 w)).property.1 0
  change _ < 1 at hvalid
  rw [← hv] at hvalid
  exact Nat.lt_irrefl 1 hvalid

def family : Registration arena (type_of% @periodic_word_tick) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@periodic_word_tick, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, fun _ => id⟩, (fun _ => 1), (fun _ => 0), ?_⟩
    change tick (fun _ : Fin 1 => id) (fun _ => 1) ≠
      tick (fun _ : Fin 1 => id) (fun _ => 0)
    simpa [_root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.tick_identity] using _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.one_ne_zero_ranks

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@periodic_word_tick) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.OddCyclicFiniteChains.periodic_word_tick.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.OddCyclicFiniteChains.Rotation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.OddCyclicFiniteChains
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rotation

namespace Acceptance

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Run (fun p => Ranks p.1) (fun p => Ranks p.1)

def actual : Realization signature :=
  realize signature (fun _ p x =>
    (tick p.2.2.1)^[p.1 * (p.2.2.2.2.1 -
      (periodicRanks p.2.1 p.2.2.1 p.2.2.2.1).card) + p.2.2.2.2.2] x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k) (f : Edges k)
    (seam : Fin k) (_hf : SingleSeam f seam)
    (_hb : ∀ i a, a < n i → f i a < n (i + 1))
    (m L : ℕ) (_hnear : ∀ i, ∃ j, n j = m ∧ distance i j ≤ L)
    (x : Ranks k) (_hx : Valid n x),
    R.readout () ⟨k, n, f, seam, m, L⟩ x ∈ periodicPts (tick f)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.zero_not_periodic_one
    (@h 1 inferInstance (fun _ => 1) (fun _ _ => 0) 0 seam_zero
      _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.zero_bounds 1 0 (fun i => ⟨i, rfl, by simp [distance]⟩) (fun _ => 0) _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.zero_valid)

def family : Registration arena (type_of% @synchronous_acceptance) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@synchronous_acceptance, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, fun _ => 1, fun _ => id, 0, 0, 0⟩, (fun _ => 1), (fun _ => 0), ?_⟩
    simpa only [actual, realize, Nat.zero_sub, Nat.mul_zero, Nat.zero_add, iterate_zero_apply]
      using _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.one_ne_zero_ranks

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@synchronous_acceptance) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.OddCyclicFiniteChains.synchronous_acceptance.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.OddCyclicFiniteChains.Acceptance.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.OddCyclicFiniteChains
    definition := none
    coordinates := #[0, 2, 3, 4, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Acceptance

namespace Periods

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature System (fun p => Ranks p.1) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p x => minimalPeriod (tick p.2) x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k) (f : Edges k)
    (seam : Fin k) (_hf : SingleSeam f seam)
    (_hb : ∀ i a, a < n i → f i a < n (i + 1)) (_hn : ∀ i, 0 < n i)
    (d : ℕ) (_hd : 0 < d),
    (∃ x : Ranks k, Valid n x ∧ R.readout () ⟨k, f⟩ x = d) ↔
      (d = 1 ∧ Odd (periodicRanks n f (seam + 1)).card) ∨
      (2 ≤ (periodicRanks n f (seam + 1)).card ∧ d ∣ 2 * k ∧ ¬ d ∣ k)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, bad⟩ := (@h 1 inferInstance (fun _ => 1) (fun _ _ => 0) 0 seam_zero
    _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.zero_bounds (fun _ => Nat.one_pos) 1 Nat.one_pos).mpr
    (Or.inl ⟨rfl, by rw [zero_ranks_card]; decide⟩)
  exact Nat.zero_ne_one bad

def family : Registration arena (type_of% @period_spectrum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@period_spectrum, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, fun _ _ => 0⟩, (fun _ => 0), (fun _ => 1), ?_⟩
    change minimalPeriod (tick (fun _ : Fin 1 => fun _ => 0)) (fun _ => 0) ≠
      minimalPeriod (tick (fun _ => fun _ => 0)) (fun _ => 1)
    rw [minimalPeriod_eq_zero_of_notMem_periodicPts _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.zero_not_periodic_one]
    exact (minimalPeriod_pos_of_mem_periodicPts
      (mk_mem_periodicPts Nat.one_pos (by rfl : IsPeriodicPt (tick _) 1 _))).ne'

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@period_spectrum) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.OddCyclicFiniteChains.period_spectrum.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.OddCyclicFiniteChains.Periods.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.OddCyclicFiniteChains
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Periods

namespace Equilibrium

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ k : ℕ, Ranks k)
    (fun p => Edges p.1) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p f => Nat.card (Equilibria p.2 f)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k) (f : Edges k)
    (seam : Fin k) (_hf : SingleSeam f seam)
    (_hb : ∀ i a, a < n i → f i a < n (i + 1)) (_hn : ∀ i, 0 < n i),
    R.readout () ⟨k, n⟩ f = if Odd (periodicRanks n f (seam + 1)).card then 1 else 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := @h 1 inferInstance (fun _ => 1) (fun _ _ => 0) 0 seam_zero
    _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.zero_bounds (fun _ => Nat.one_pos)
  have hr : Odd (periodicRanks (fun _ : Fin 1 => 1) (fun _ _ => 0) (0 + 1)).card := by
    rw [zero_ranks_card]
    decide
  exact Nat.zero_ne_one (he.trans (ite_eq_left hr))

def family : Registration arena (type_of% @equilibrium_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@equilibrium_count, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, fun _ => 1⟩, (fun _ _ => 0), flipBit, ?_⟩
    change Nat.card (Equilibria (fun _ : Fin 1 => 1) (fun _ _ => 0)) ≠
      Nat.card (Equilibria (fun _ : Fin 1 => 1) flipBit)
    have he : IsEmpty (Equilibria (fun _ : Fin 1 => 1) flipBit) := ⟨fun x => by
      have hv := x.property.1 0
      have hx := congrFun x.property.2 0
      change x.val 0 < 1 at hv
      change 1 - x.val 0 = x.val 0 at hx
      omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl he),
      equilibrium_count _ _ 0 seam_zero _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.zero_bounds (fun _ => Nat.one_pos), zero_ranks_card]
    decide


def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@equilibrium_count) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.OddCyclicFiniteChains.equilibrium_count.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.OddCyclicFiniteChains.Equilibrium.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.OddCyclicFiniteChains
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Equilibrium

namespace Orientation

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ k : ℕ, Σ _ : Ranks k, Fin k → Prop)
    (fun p => Ranks p.1) (fun p => Ranks p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => reflect p.2.1 p.2.2 x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k) (_hn : ∀ i, 0 < n i)
    (rev : Fin k → Bool)
    (seam : Fin k) (_he : Odd (∑ d ∈ Finset.range k, if rev (d : Fin k) then (1 : ℕ) else 0)),
    ∃ flip : Fin k → Prop,
      (∀ x, Valid n x → Valid n (R.readout () ⟨k, n, flip⟩ x) ∧
        reflect n flip (reflect n flip x) = x) ∧
      (∀ g : Edges k,
        SignedEdges n rev g →
        (∀ i a, a < n i → g i a < n (i + 1)) →
        ∃ f : Edges k,
          SingleSeam f seam ∧
          (∀ i a, a < n i → f i a < n (i + 1)) ∧
          ∀ x, Valid n x → tick f (reflect n flip x) = reflect n flip (tick g x)) ∧
      (∀ f : Edges k, SingleSeam f seam →
        (∀ i a, a < n i → f i a < n (i + 1)) →
        ∃ g : Edges k,
          SignedEdges n rev g ∧
          (∀ i a, a < n i → g i a < n (i + 1)) ∧
          ∀ x, Valid n x → tick g (reflect n flip x) = reflect n flip (tick f x))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨flip, hv, _, _⟩ := @h 1 inferInstance (fun _ => 1) (fun _ => Nat.one_pos)
    (fun _ => true) 0 (by simp)
  exact Nat.lt_irrefl 1 ((hv (fun _ => 0) _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.zero_valid).1 0)

def family : Registration arena (type_of% @odd_sign_reorientation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@odd_sign_reorientation, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, fun _ => 2, fun _ => False⟩, (fun _ => 1), (fun _ => 0), ?_⟩
    change reflect (fun _ => 2) (fun _ => False) _ ≠ reflect (fun _ => 2) (fun _ => False) _
    intro h
    have he := congrFun h 0
    simp [reflect] at he

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@odd_sign_reorientation) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.OddCyclicFiniteChains.odd_sign_reorientation.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.OddCyclicFiniteChains.Orientation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.OddCyclicFiniteChains
    definition := none
    coordinates := #[0, 2, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Orientation

namespace RankMembership

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ k : ℕ, Σ _ : Ranks k, Edges k)
    (fun p => Fin p.1) (fun _ => Finset ℕ)

def actual : Realization signature :=
  realize signature (fun _ p i => periodicRanks p.2.1 p.2.2 i) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] {n : Ranks k} {f : Edges k} {i : Fin k} {a : ℕ},
    a ∈ R.readout () ⟨k, n, f⟩ i ↔ a < n i ∧ (round f i)^[2] a = a

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have ha := (@h 1 inferInstance (fun _ => 1) (fun _ _ => 0) 0 0).mpr ⟨Nat.one_pos, rfl⟩
  simpa [rejected, realize] using ha

def family : Registration arena (type_of% @mem_periodicRanks) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_periodicRanks, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    let n : Ranks 2 := Fin.val
    let f : Edges 2 := fun _ => id
    refine ⟨⟨2, n, f⟩, 0, 1, ?_⟩
    change periodicRanks n f 0 ≠ periodicRanks n f 1
    intro he
    have ha : 0 ∈ periodicRanks n f 1 := mem_periodicRanks.mpr ⟨Nat.one_pos, rfl⟩
    rw [← he] at ha
    exact Nat.lt_irrefl 0 (mem_periodicRanks.mp ha).1

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@mem_periodicRanks) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.OddCyclicFiniteChains.mem_periodicRanks.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.OddCyclicFiniteChains.RankMembership.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.OddCyclicFiniteChains
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RankMembership

namespace CoordinateRounds

abbrev signature : Signature := Rounds.signature

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (f : Edges k) (x : Ranks k) (i : Fin k),
    R.readout () ⟨k, f⟩ x i = (round f i)^[2] (x i)

private theorem rejected_law : ¬ arena.Law Rounds.rejected := by
  intro h
  exact Nat.zero_ne_one (@h 1 inferInstance (fun _ => id) (fun _ => 1) 0)

def family : Registration arena (type_of% @two_rounds) where
  actual := Rounds.actual
  bridge := Iff.rfl
  variation := ⟨@two_rounds, Rounds.rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law Rounds.actual Rounds.rejected rejected_law
  dependence := Rounds.family.dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@two_rounds) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.OddCyclicFiniteChains.two_rounds.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.OddCyclicFiniteChains.CoordinateRounds.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature Rounds.actual.readout Rounds.actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.OddCyclicFiniteChains
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoordinateRounds

namespace AlphabetCardinality

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ k : ℕ, Σ _ : Ranks k, Fin k)
    (fun p => Edges p.1) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p f => (periodicRanks p.2.1 f p.2.2).card) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] {n : Ranks k} {f : Edges k}
    (_hb : ∀ i a, a < n i → f i a < n (i + 1)) (i j : Fin k),
    R.readout () ⟨k, n, i⟩ f = (periodicRanks n f j).card

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := @h 1 inferInstance (fun _ => 1) (fun _ _ => 0)
    _root_.Reg.D5.S1.FixedPoints.CyclicFiniteChains.zero_bounds 0 (0 + 1)
  exact Nat.zero_ne_one (he.trans zero_ranks_card)

def family : Registration arena (type_of% @card_at) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_at, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, fun _ => 2, 0⟩, (fun _ => id), (fun _ _ => 0), ?_⟩
    change (periodicRanks (fun _ : Fin 1 => 2) (fun _ => id) 0).card ≠
      (periodicRanks (fun _ : Fin 1 => 2) (fun _ _ => 0) 0).card
    have hsingle : (Finset.range 2).filter (fun a => 0 = a) = {0} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    simp [periodicRanks, fixedRanks, round, travel, hsingle]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@card_at) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.OddCyclicFiniteChains.card_at.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.OddCyclicFiniteChains.AlphabetCardinality.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.OddCyclicFiniteChains
    definition := none
    coordinates := #[0, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AlphabetCardinality

namespace WordRound

private abbrev Frame := Σ _ : ℕ, ℕ
private abbrev Word (p : Frame) := Fin p.1 → Fin p.2

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Frame Word Word

def actual : Realization signature :=
  realize signature (fun _ _ w i => (w i).rev) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ w => w) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] {r : ℕ} (seam : Fin k) (w : Fin k → Fin r),
    (wordTick seam)^[k] w = R.readout () ⟨k, r⟩ w

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := @h 1 inferInstance 2 0 (fun _ => 0)
  rw [word_round] at he
  exact (by decide : (0 : Fin 2).rev ≠ 0) (congrFun he (0 : Fin 1))

def family : Registration arena (type_of% @word_round) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@word_round, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, 2⟩, (fun _ => 0), (fun _ => 1), ?_⟩
    intro h
    exact (by decide : (0 : Fin 2).rev ≠ (1 : Fin 2).rev) (congrFun h (0 : Fin 1))

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@word_round) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.OddCyclicFiniteChains.word_round.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.OddCyclicFiniteChains.WordRound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.FixedPoints.OddCyclicFiniteChains
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WordRound

end
end Reg.D5.S1.FixedPoints.OddCyclicFiniteChains
