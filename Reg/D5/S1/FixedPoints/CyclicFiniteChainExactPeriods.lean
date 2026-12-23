import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.FixedPoints.CyclicFiniteChainExactPeriods

/-! Source-equivalent observations of exact-period counts in both chain models. -/

namespace Reg.D5.S1.FixedPoints.CyclicFiniteChainExactPeriods

open LeanInformationAudit Function
open _root_.D5.S1.FixedPoints.CyclicFiniteChains
open _root_.D5.S1.FixedPoints.CyclicFiniteChainExactPeriods
open _root_.D5.S1.FixedPoints.OddCyclicFiniteChains (SingleSeam periodicRanks)
open _root_.D5.S1.Dynamics.PeriodicOrbits.OrbitCounting (delta)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Ranks (k : ℕ) := Fin k → ℕ
private abbrev Edges (k : ℕ) := Fin k → ℕ → ℕ
private abbrev Parameters := Σ k : ℕ, Σ _ : Ranks k, ℕ

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun p => Edges p.1) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ p f => (Nat.card (ExactStates p.2.1 f p.2.2) : ℤ)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev n₂ : Ranks 1 := fun _ => 2
private abbrev zeroEdge : Edges 1 := fun _ _ => 0
private abbrev idEdge : Edges 1 := fun _ a => a
private abbrev flipEdge : Edges 1 := fun _ a => 1 - a

private theorem zeroBounds : ∀ i a, a < n₂ i → zeroEdge i a < n₂ (i + 1) :=
  fun _ _ _ => Nat.zero_lt_succ 1

private theorem idBounds : ∀ i a, a < n₂ i → idEdge i a < n₂ (i + 1) := fun _ _ h => h

private theorem flipBounds : ∀ i a, a < n₂ i → flipEdge i a < n₂ (i + 1) := by
  intro i a _
  change 1 - a < 2
  omega

private theorem delta_one (counts : ℕ → ℕ) : delta counts 1 = (counts 1 : ℤ) := by
  simp [delta, Nat.divisorsAntidiagonal_one]

namespace Ordinary

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k) (h : ℕ) (f : Edges k)
    (_hf : ∀ i, Monotone (f i)) (hb : ∀ i a, a < n i → f i a < n (i + 1)) (_hh : 0 < h),
    R.readout () ⟨k, n, h⟩ f = delta (fun t => Nat.card (Equilibria n f) ^ gcd k t) h ∧
    delta (fun t => Nat.card (Equilibria n f) ^ gcd k t) h =
      (h : ℤ) * (Nat.card (OrbitClasses (periodicTick n f hb) h) : ℤ)

private theorem zeroEquilibria : Nat.card (Equilibria n₂ zeroEdge) = 1 := by
  let : Nonempty (Equilibria n₂ zeroEdge) := ⟨⟨fun _ => 0, fun _ => Nat.zero_lt_succ 1, rfl⟩⟩
  let : Subsingleton (Equilibria n₂ zeroEdge) := ⟨fun x y =>
    Subtype.ext (x.property.2.symm.trans y.property.2)⟩
  exact Nat.card_unique

private theorem idEquilibria : Nat.card (Equilibria n₂ idEdge) = 2 := by
  let e : Equilibria n₂ idEdge ≃ Fin 2 :=
    { toFun := fun x => ⟨x.val 0, x.property.1 0⟩
      invFun := fun a => ⟨fun _ => a, fun _ => a.isLt, rfl⟩
      left_inv := fun x => Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0])
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fin]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro H
  have he := (@H 1 inferInstance n₂ 1 zeroEdge (fun _ => monotone_const) zeroBounds Nat.one_pos).1
  change (0 : ℤ) = delta (fun t => Nat.card (Equilibria n₂ zeroEdge) ^ gcd 1 t) 1 at he
  simp [delta_one, zeroEquilibria] at he

def family : Registration arena (type_of% @even_exact_period_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@even_exact_period_count, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, n₂, 1⟩, zeroEdge, idEdge, ?_⟩
    have h₀ := (even_exact_period_count n₂ 1 zeroEdge
      (fun _ => monotone_const) zeroBounds Nat.one_pos).1
    have h₁ := (even_exact_period_count n₂ 1 idEdge (fun _ => monotone_id) idBounds Nat.one_pos).1
    intro he
    have hh := h₀.symm.trans (he.trans h₁)
    simp [delta_one, zeroEquilibria, idEquilibria] at hh

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@even_exact_period_count) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.CyclicFiniteChainExactPeriods.even_exact_period_count.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.CyclicFiniteChainExactPeriods.Ordinary.family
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
    owner := `D5.S1.FixedPoints.CyclicFiniteChainExactPeriods
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Ordinary

namespace Twisted

private theorem oneSiteSeam (f : Edges 1) (h : Antitone (f 0)) : SingleSeam f 0 :=
  ⟨h, fun i hi => (hi (Subsingleton.elim i 0)).elim⟩

private theorem zeroRanks : (periodicRanks n₂ zeroEdge (0 + 1)).card = 1 := by
  classical
  have h : periodicRanks n₂ zeroEdge (0 + 1) = {0} := by
    ext a
    simp [periodicRanks, fixedRanks, round, travel, eq_comm]
  rw [h, Finset.card_singleton]

private theorem flipRanks : (periodicRanks n₂ flipEdge (0 + 1)).card = 2 := by
  classical
  have h : periodicRanks n₂ flipEdge (0 + 1) = Finset.range 2 := by
    ext a
    simp only [periodicRanks, fixedRanks, Finset.mem_filter, Finset.mem_range]
    refine ⟨And.left, fun ha => ⟨ha, ?_⟩⟩
    change 1 - (1 - a) = a
    omega
  rw [h, Finset.card_range]

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k) (h : ℕ) (f : Edges k)
    (seam : Fin k) (_hf : SingleSeam f seam)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (_hn : ∀ i, 0 < n i) (_hh : 0 < h),
    R.readout () ⟨k, n, h⟩ f = delta (twistedFixedCounts k (periodicRanks n f (seam + 1)).card) h ∧
    delta (twistedFixedCounts k (periodicRanks n f (seam + 1)).card) h =
      (h : ℤ) * (Nat.card (OrbitClasses (periodicTick n f hb) h) : ℤ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro H
  have he := (@H 1 inferInstance n₂ 1 zeroEdge 0 (oneSiteSeam _ antitone_const)
    zeroBounds (fun _ => Nat.zero_lt_succ 1) Nat.one_pos).1
  change (0 : ℤ) = delta (twistedFixedCounts 1 (periodicRanks n₂ zeroEdge (0 + 1)).card) 1 at he
  rw [zeroRanks] at he
  simp [delta_one, twistedFixedCounts] at he

def family : Registration arena (type_of% @odd_exact_period_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@odd_exact_period_count, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, n₂, 1⟩, zeroEdge, flipEdge, ?_⟩
    have h₀ := (odd_exact_period_count n₂ 1 zeroEdge 0 (oneSiteSeam _ antitone_const)
      zeroBounds (fun _ => Nat.zero_lt_succ 1) Nat.one_pos).1
    have h₁ := (odd_exact_period_count n₂ 1 flipEdge 0 (oneSiteSeam _
      (fun _ _ h => Nat.sub_le_sub_left h 1)) flipBounds (fun _ => Nat.zero_lt_succ 1) Nat.one_pos).1
    intro he
    have hh := h₀.symm.trans (he.trans h₁)
    rw [zeroRanks, flipRanks] at hh
    simp [delta_one, twistedFixedCounts] at hh

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@odd_exact_period_count) (Realization signature) Unit Unit where
  unitName :=
    `D5.S1.FixedPoints.CyclicFiniteChainExactPeriods.odd_exact_period_count.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.CyclicFiniteChainExactPeriods.Twisted.family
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
    owner := `D5.S1.FixedPoints.CyclicFiniteChainExactPeriods
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Twisted

end

end Reg.D5.S1.FixedPoints.CyclicFiniteChainExactPeriods
