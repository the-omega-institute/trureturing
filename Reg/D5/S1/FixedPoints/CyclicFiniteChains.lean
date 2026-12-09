import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.FixedPoints.CyclicFiniteChains

/-! Source-bound observations for synchronous cyclic rank dynamics. -/

namespace Reg.D5.S1.FixedPoints.CyclicFiniteChains

open LeanInformationAudit Function
open Fin.NatCast
open _root_.D5.S1.FixedPoints.CyclicFiniteChains
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Ranks (k : ℕ) := Fin k → ℕ
private abbrev Edges (k : ℕ) := Fin k → ℕ → ℕ
private abbrev System := Σ k : ℕ, Edges k
private abbrev Run := Σ k : ℕ, Σ _ : Ranks k, Σ _ : Edges k, Σ _ : ℕ, ℕ

private theorem tick_identity : tick (fun _ : Fin 1 => id) = id := by
  funext x i
  change x (i - 1) = x i
  exact congrArg x (Subsingleton.elim _ _)

private theorem tick_zero (x : Ranks 1) : tick (fun _ : Fin 1 => fun _ => 0) x = fun _ => 0 :=
  rfl

private theorem identity_bounds : ∀ (_i : Fin 1) (a : ℕ), a < 2 → id a < (2 : ℕ) :=
  fun _ _ h => h

private theorem zero_bounds : ∀ (_i : Fin 1) (a : ℕ), a < 1 → (0 : ℕ) < 1 :=
  fun _ _ _ => Nat.one_pos

private theorem zero_valid : Valid (fun _ : Fin 1 => 1) (fun _ => 0) :=
  fun _ => Nat.one_pos

private def zeroEquilibrium : Equilibria (fun _ : Fin 1 => 1) (fun _ _ => 0) :=
  ⟨fun _ => 0, zero_valid, rfl⟩

private theorem zero_unique (e : Equilibria (fun _ : Fin 1 => 1) (fun _ _ => 0)) :
    e = zeroEquilibrium :=
  Subtype.ext (e.property.2.symm)

private theorem one_ne_zero_ranks : (fun _ : Fin 1 => (1 : ℕ)) ≠ fun _ => 0 :=
  fun h => Nat.one_ne_zero (congrFun h 0)

private theorem zero_not_periodic_one :
    (fun _ : Fin 1 => (1 : ℕ)) ∉ periodicPts (tick (fun _ _ => 0)) := by
  intro h
  have he := (periodic_iff_round_fixed (fun _ _ => 0) (fun _ => monotone_const) _).mp h
  exact one_ne_zero_ranks he.symm

namespace Round

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature System
    (fun p => Ranks p.1) (fun p => Ranks p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => (tick p.2)^[p.1] x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (f : Edges k) (_hf : ∀ i, Monotone (f i))
    (x : Ranks k),
    x ∈ periodicPts (tick f) ↔ R.readout () ⟨k, f⟩ x = x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := (@h 1 inferInstance (fun _ => id) (fun _ => monotone_id) (fun _ => 1)).mp
    (mk_mem_periodicPts Nat.one_pos (by rw [tick_identity]; rfl))
  exact one_ne_zero_ranks bad.symm

def family : Registration arena (type_of% @periodic_iff_round_fixed) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@periodic_iff_round_fixed,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, fun _ => id⟩, (fun _ => 1), (fun _ => 0), ?_⟩
    change (tick (fun _ : Fin 1 => id))^[1] (fun _ => 1) ≠
      (tick (fun _ : Fin 1 => id))^[1] (fun _ => 0)
    simpa [tick_identity] using one_ne_zero_ranks

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@periodic_iff_round_fixed) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.CyclicFiniteChains.periodic_iff_round_fixed.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.CyclicFiniteChains.Round.family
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
    owner := `D5.S1.FixedPoints.CyclicFiniteChains
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Round

namespace Rotation

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature System
    (fun p => Ranks p.1) (fun p => Ranks p.1)

def actual : Realization signature :=
  realize signature (fun _ p x => tick p.2 x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k) (f : Edges k)
    (hf : ∀ i, Monotone (f i)) (hb : ∀ i a, a < n i → f i a < n (i + 1))
    (w : Fin k → Equilibria n f),
    R.readout () ⟨k, f⟩ ((periodicWord n f hf hb).symm w).val =
      ((periodicWord n f hf hb).symm (fun i => w (i - 1))).val

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let one : Equilibria (fun _ : Fin 1 => 2) (fun _ => id) :=
    ⟨fun _ => 1, fun _ => Nat.lt_succ_self 1, by rw [tick_identity]; rfl⟩
  have bad := @h 1 inferInstance (fun _ => 2) (fun _ => id) (fun _ => monotone_id)
    identity_bounds (fun _ => one)
  exact one_ne_zero_ranks bad.symm

def family : Registration arena (type_of% @periodicWord_tick) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@periodicWord_tick,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, fun _ => id⟩, (fun _ => 1), (fun _ => 0), ?_⟩
    change tick (fun _ : Fin 1 => id) (fun _ => 1) ≠
      tick (fun _ : Fin 1 => id) (fun _ => 0)
    simpa [tick_identity] using one_ne_zero_ranks

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@periodicWord_tick) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.CyclicFiniteChains.periodicWord_tick.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.CyclicFiniteChains.Rotation.family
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
    owner := `D5.S1.FixedPoints.CyclicFiniteChains
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rotation

namespace Count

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
    (_hf : ∀ i, Monotone (f i)) (_hb : ∀ i a, a < n i → f i a < n (i + 1))
    (i : Fin k) (_hn : 0 < n i),
    1 ≤ R.readout () ⟨k, n⟩ f ∧ Nat.card (Equilibria n f) ≤ n i

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Nat.not_succ_le_zero 0
    (@h 1 inferInstance (fun _ => 1) (fun _ _ => 0) (fun _ => monotone_const)
      zero_bounds 0 Nat.one_pos).1

def family : Registration arena (type_of% @equilibrium_card_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@equilibrium_card_bounds,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, fun _ => 2⟩, (fun _ => id), (fun _ _ => 0), ?_⟩
    let e : Equilibria (fun _ : Fin 1 => 2) (fun _ => id) ≃ Fin 2 :=
      { toFun := fun x => ⟨x.val 0, x.property.1 0⟩
        invFun := fun a => ⟨fun _ => a.val, fun _ => a.isLt, by rw [tick_identity]; rfl⟩
        left_inv := fun x => Subtype.ext (funext fun i =>
          congrArg x.val (Subsingleton.elim _ _))
        right_inv := fun a => Fin.ext rfl }
    let z : Equilibria (fun _ : Fin 1 => 2) (fun _ _ => 0) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨fun _ => 0, fun _ => Nat.zero_lt_succ 1, rfl⟩
        left_inv := fun x => Subtype.ext x.property.2
        right_inv := fun _ => rfl }
    change Nat.card (Equilibria _ _) ≠ Nat.card (Equilibria _ _)
    rw [Nat.card_congr e, Nat.card_congr z]
    simp

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@equilibrium_card_bounds) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.CyclicFiniteChains.equilibrium_card_bounds.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.CyclicFiniteChains.Count.family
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
    owner := `D5.S1.FixedPoints.CyclicFiniteChains
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Count

namespace Acceptance

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Run (fun p => Ranks p.1) (fun p => Ranks p.1)

def actual : Realization signature :=
  realize signature (fun _ p x =>
    (tick p.2.2.1)^[p.1 * (p.2.2.2.1 - Nat.card (Equilibria p.2.1 p.2.2.1)) +
      p.2.2.2.2] x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k) (f : Edges k)
    (_hf : ∀ i, Monotone (f i)) (_hb : ∀ i a, a < n i → f i a < n (i + 1))
    (m L : ℕ) (_hnear : ∀ i, ∃ j, n j = m ∧ distance i j ≤ L)
    (x : Ranks k) (_hx : Valid n x),
    R.readout () ⟨k, n, f, m, L⟩ x ∈ periodicPts (tick f)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact zero_not_periodic_one
    (@h 1 inferInstance (fun _ => 1) (fun _ _ => 0) (fun _ => monotone_const)
      zero_bounds 1 0 (fun i => ⟨i, rfl, by simp [distance]⟩) (fun _ => 0) zero_valid)

def family : Registration arena (type_of% @synchronous_acceptance) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@synchronous_acceptance,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, fun _ => 1, fun _ => id, 0, 0⟩, (fun _ => 1), (fun _ => 0), ?_⟩
    simpa only [actual, realize, Nat.zero_sub, Nat.mul_zero, Nat.zero_add, iterate_zero_apply]
      using one_ne_zero_ranks

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@synchronous_acceptance) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.CyclicFiniteChains.synchronous_acceptance.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.CyclicFiniteChains.Acceptance.family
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
    owner := `D5.S1.FixedPoints.CyclicFiniteChains
    definition := none
    coordinates := #[0, 2, 3, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg"]
      stateBinder := 9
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
    (_hf : ∀ i, Monotone (f i)) (_hb : ∀ i a, a < n i → f i a < n (i + 1))
    (e₀ e₁ : Equilibria n f) (_hne : e₀ ≠ e₁) (d : ℕ) (_hd : 0 < d),
    (∃ x : Ranks k, Valid n x ∧ R.readout () ⟨k, f⟩ x = d) ↔ d ∣ k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let label (a : Fin 2) : Equilibria (fun _ : Fin 1 => 2) (fun _ => id) :=
    ⟨fun _ => a.val, fun _ => a.isLt, by rw [tick_identity]; rfl⟩
  have hne : label 0 ≠ label 1 :=
    fun he => Nat.zero_ne_one (congrArg (fun e => e.val 0) he)
  obtain ⟨_, _, bad⟩ := (@h 1 inferInstance (fun _ => 2) (fun _ => id) (fun _ => monotone_id)
    identity_bounds (label 0) (label 1) hne 1 Nat.one_pos).mpr (dvd_refl 1)
  exact Nat.zero_ne_one bad

def family : Registration arena (type_of% @period_spectrum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@period_spectrum,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, fun _ _ => 0⟩, (fun _ => 0), (fun _ => 1), ?_⟩
    change minimalPeriod (tick (fun _ : Fin 1 => fun _ => 0)) (fun _ => 0) ≠
      minimalPeriod (tick (fun _ => fun _ => 0)) (fun _ => 1)
    rw [minimalPeriod_eq_zero_of_notMem_periodicPts zero_not_periodic_one]
    exact (minimalPeriod_pos_of_mem_periodicPts
      (mk_mem_periodicPts Nat.one_pos (by rfl : IsPeriodicPt (tick _) 1 _))).ne'

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@period_spectrum) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.CyclicFiniteChains.period_spectrum.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.CyclicFiniteChains.Periods.family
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
    owner := `D5.S1.FixedPoints.CyclicFiniteChains
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Periods

namespace Settlement

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Run (fun p => Ranks p.1) (fun p => Ranks p.1)

def actual : Realization signature :=
  realize signature (fun _ p x =>
    (tick p.2.2.1)^[p.1 * (p.2.2.2.1 - Nat.card (Equilibria p.2.1 p.2.2.1)) +
      p.2.2.2.2] x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k) (f : Edges k)
    (_hf : ∀ i, Monotone (f i)) (_hb : ∀ i a, a < n i → f i a < n (i + 1))
    (e : Equilibria n f) (_hu : ∀ e' : Equilibria n f, e' = e)
    (m L : ℕ) (_hnear : ∀ i, ∃ j, n j = m ∧ distance i j ≤ L)
    (x : Ranks k) (_hx : Valid n x),
    R.readout () ⟨k, n, f, m, L⟩ x = e.val

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact one_ne_zero_ranks
    (@h 1 inferInstance (fun _ => 1) (fun _ _ => 0) (fun _ => monotone_const)
      zero_bounds zeroEquilibrium zero_unique 1 0
      (fun i => ⟨i, rfl, by simp [distance]⟩) (fun _ => 0) zero_valid)

def family : Registration arena (type_of% @unique_equilibrium_settles) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unique_equilibrium_settles,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, fun _ => 1, fun _ => id, 0, 0⟩, (fun _ => 1), (fun _ => 0), ?_⟩
    simpa only [actual, realize, Nat.zero_sub, Nat.mul_zero, Nat.zero_add, iterate_zero_apply]
      using one_ne_zero_ranks

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@unique_equilibrium_settles) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.CyclicFiniteChains.unique_equilibrium_settles.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.CyclicFiniteChains.Settlement.family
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
    owner := `D5.S1.FixedPoints.CyclicFiniteChains
    definition := none
    coordinates := #[0, 2, 3, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Settlement

namespace Sharpness

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun k => Edges k) (fun k => Set (Ranks k))

def actual : Realization signature :=
  realize signature (fun _ _ f => periodicPts (tick f)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k),
    ∃ (m L : ℕ) (start : Fin k),
      (∀ i, m ≤ n i) ∧
      (∀ i, ∃ j, n j = m ∧ distance i j ≤ L) ∧
      L < k ∧ (∀ d < L, m < n (start+(d : Fin k))) ∧
      n (start+(L : Fin k)) = m ∧
      ∀ r : ℕ, 0 < r → r ≤ m →
        ∃ (f : Edges k) (x : Ranks k),
          (∀ i, Monotone (f i)) ∧
          (∀ i a, a < n i → f i a < n (i+1)) ∧ Valid n x ∧
          Nat.card (Equilibria n f) = r ∧
          (tick f)^[k*(m-r)+L] x ∈ R.readout () k f ∧
          ∀ t < k*(m-r)+L, (tick f)^[t] x ∉ periodicPts (tick f)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨m, L, start, _, _, _, _, hmin, witness⟩ := @h 1 inferInstance (fun _ => 1)
  have hm : m = 1 := hmin.symm
  obtain ⟨f, x, _, _, _, _, bad, _⟩ := witness 1 Nat.one_pos (by omega)
  exact bad

def family : Registration arena (type_of% @synchronous_sharpness) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@synchronous_sharpness, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨1, (fun _ => id), (fun _ _ => 0), ?_⟩
    intro h
    change periodicPts (tick (fun _ : Fin 1 => id)) =
      periodicPts (tick (fun _ _ => 0)) at h
    apply zero_not_periodic_one
    rw [← h, tick_identity]
    exact mk_mem_periodicPts Nat.one_pos (by rfl)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@synchronous_sharpness) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.CyclicFiniteChains.synchronous_sharpness.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.CyclicFiniteChains.Sharpness.family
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
    owner := `D5.S1.FixedPoints.CyclicFiniteChains
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "body", "body", "body", "arg",
        "body", "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sharpness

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
    (_he : Even (∑ d ∈ Finset.range k, if rev (d : Fin k) then (1 : ℕ) else 0)),
    ∃ flip : Fin k → Prop,
      (∀ x, Valid n x → Valid n (R.readout () ⟨k, n, flip⟩ x) ∧
        reflect n flip (reflect n flip x) = x) ∧
      (∀ g : Edges k,
        (∀ i a b, a ≤ b → b < n i →
          if rev i then g i b ≤ g i a else g i a ≤ g i b) →
        (∀ i a, a < n i → g i a < n (i+1)) →
        ∃ f : Edges k,
          (∀ i, Monotone (f i)) ∧
          (∀ i a, a < n i → f i a < n (i+1)) ∧
          ∀ x, Valid n x → tick f (reflect n flip x) = reflect n flip (tick g x)) ∧
      (∀ f : Edges k, (∀ i, Monotone (f i)) →
        (∀ i a, a < n i → f i a < n (i+1)) →
        ∃ g : Edges k,
          (∀ i a b, a ≤ b → b < n i →
            if rev i then g i b ≤ g i a else g i a ≤ g i b) ∧
          (∀ i a, a < n i → g i a < n (i+1)) ∧
          ∀ x, Valid n x → tick g (reflect n flip x) = reflect n flip (tick f x))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨flip, hv, _, _⟩ := @h 1 inferInstance (fun _ => 1) (fun _ => Nat.one_pos)
    (fun _ => false) (by simp)
  exact Nat.lt_irrefl 1 ((hv (fun _ => 0) zero_valid).1 0)

def family : Registration arena (type_of% @even_sign_reorientation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@even_sign_reorientation,
    rejected, rejected_law⟩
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
    (@even_sign_reorientation) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.CyclicFiniteChains.even_sign_reorientation.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.CyclicFiniteChains.Orientation.family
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
    owner := `D5.S1.FixedPoints.CyclicFiniteChains
    definition := none
    coordinates := #[0, 2, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "fn",
        "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Orientation

end
end Reg.D5.S1.FixedPoints.CyclicFiniteChains
