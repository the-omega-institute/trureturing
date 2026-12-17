import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts

/-! Source-equivalent count observations for the two periodic word dynamics. -/

namespace Reg.D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts

open LeanInformationAudit Function
open _root_.D5.S1.FixedPoints.CyclicFiniteChains
open _root_.D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Ranks (k : ℕ) := Fin k → ℕ
private abbrev Edges (k : ℕ) := Fin k → ℕ → ℕ
private abbrev Parameters := Σ k : ℕ, Σ _ : Ranks k, ℕ

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun p => Edges p.1) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p f =>
    Nat.card {x : {x : Ranks p.1 // Valid p.2.1 x ∧ x ∈ periodicPts (tick f)} //
      IsPeriodicPt (tick f) p.2.2 x.val}) (fun e => nomatch e)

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

private theorem zeroEquilibria : Nat.card (Equilibria n₂ zeroEdge) = 1 := by
  let : Nonempty (Equilibria n₂ zeroEdge) := ⟨⟨fun _ => 0, fun _ => Nat.zero_lt_succ 1, rfl⟩⟩
  let : Subsingleton (Equilibria n₂ zeroEdge) := ⟨fun x y =>
    Subtype.ext (x.property.2.symm.trans y.property.2)⟩
  exact Nat.card_unique

private theorem idEquilibria : Nat.card (Equilibria n₂ idEdge) = 2 := by
  let e : Equilibria n₂ idEdge ≃ Fin 2 := {
    toFun := fun x => ⟨x.val 0, x.property.1 0⟩
    invFun := fun a => ⟨fun _ => a.val, fun _ => a.isLt, rfl⟩
    left_inv := fun x => Subtype.ext (funext fun i => congrArg x.val (Subsingleton.elim 0 i))
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fin]

namespace Ordinary

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k) (t : ℕ) (f : Edges k)
    (_hf : ∀ i, Monotone (f i)) (_hb : ∀ i a, a < n i → f i a < n (i + 1)),
    R.readout () ⟨k, n, t⟩ f = Nat.card (Equilibria n f) ^ gcd k t

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := @h 1 inferInstance n₂ 0 zeroEdge (fun _ => monotone_const) zeroBounds
  change 0 = Nat.card (Equilibria n₂ zeroEdge) ^ (Nat.gcd 1 0) at hh
  simp [zeroEquilibria] at hh

def family : Registration arena (type_of% @even_fixed_iterate_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@even_fixed_iterate_count, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, n₂, 0⟩, zeroEdge, idEdge, ?_⟩
    have h₀ := even_fixed_iterate_count n₂ 0 zeroEdge (fun _ => monotone_const) zeroBounds
    have h₁ := even_fixed_iterate_count n₂ 0 idEdge (fun _ => monotone_id) idBounds
    intro he
    have h : Nat.card (Equilibria n₂ zeroEdge) ^ (Nat.gcd 1 0) =
        Nat.card (Equilibria n₂ idEdge) ^ (Nat.gcd 1 0) := h₀.symm.trans (he.trans h₁)
    simp [zeroEquilibria, idEquilibria] at h

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@even_fixed_iterate_count) (Realization signature) Unit Unit where
  unitName := `D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts.even_fixed_iterate_count.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts.Ordinary.family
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
    owner := `D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Ordinary

namespace Twisted

open _root_.D5.S1.FixedPoints.OddCyclicFiniteChains (SingleSeam periodicRanks)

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
  Law R := ∀ {k : ℕ} [NeZero k] (n : Ranks k) (t : ℕ) (f : Edges k)
    (seam : Fin k) (_hf : SingleSeam f seam)
    (_hb : ∀ i a, a < n i → f i a < n (i + 1)) (_hn : ∀ i, 0 < n i),
    (R.readout () ⟨k, n, t⟩ f =
      if gcd (2 * k) t ∣ k then (if Odd (periodicRanks n f (seam + 1)).card then 1 else 0)
      else (periodicRanks n f (seam + 1)).card ^ (gcd (2 * k) t / 2)) ∧
    ((if gcd (2 * k) t ∣ k then (if Odd (periodicRanks n f (seam + 1)).card then 1 else 0)
      else (periodicRanks n f (seam + 1)).card ^ (gcd (2 * k) t / 2)) =
      if Even (t / gcd k t) then (periodicRanks n f (seam + 1)).card ^ gcd k t
      else if Odd (periodicRanks n f (seam + 1)).card then 1 else 0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := (@h 1 inferInstance n₂ 0 zeroEdge 0 (oneSiteSeam _ antitone_const)
    zeroBounds (fun _ => Nat.zero_lt_succ 1)).1
  change 0 = (if gcd (2 * 1 : ℕ) 0 ∣ 1 then
    (if Odd (periodicRanks n₂ zeroEdge (0 + 1)).card then 1 else 0)
    else (periodicRanks n₂ zeroEdge (0 + 1)).card ^ (gcd (2 * 1 : ℕ) 0 / 2)) at hh
  rw [zeroRanks] at hh
  simp [gcd_eq_nat_gcd] at hh

def family : Registration arena (type_of% @odd_fixed_iterate_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@odd_fixed_iterate_count, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, n₂, 0⟩, zeroEdge, flipEdge, ?_⟩
    have h₀ := (odd_fixed_iterate_count n₂ 0 zeroEdge 0 (oneSiteSeam _ antitone_const)
      zeroBounds (fun _ => Nat.zero_lt_succ 1)).1
    have h₁ := (odd_fixed_iterate_count n₂ 0 flipEdge 0 (oneSiteSeam _
      (fun _ _ h => Nat.sub_le_sub_left h 1)) flipBounds (fun _ => Nat.zero_lt_succ 1)).1
    rw [zeroRanks] at h₀
    rw [flipRanks] at h₁
    intro he
    have hh := h₀.symm.trans (he.trans h₁)
    simp [gcd_eq_nat_gcd] at hh

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@odd_fixed_iterate_count) (Realization signature) Unit Unit where
  unitName := `D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts.odd_fixed_iterate_count.__information_unit
  realizationName := `Reg.D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts.Twisted.family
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
    owner := `D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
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

end Reg.D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts
