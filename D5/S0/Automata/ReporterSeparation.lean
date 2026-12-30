/- GID: D5/S0/Automata/ReporterSeparation
   generality: G
   mirror-B: D5/B/S0/Automata/ReporterSeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equal state counts and pairwise delays allow linear or quadratic identification depth. -/

import D5.S0.Automata.SingleMarkerDepth
import D5.S0.Automata.ReporterPairDelay
import Mathlib.Data.Fintype.EquivFin

/-! State complexity and worst pair delay do not determine identification depth. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Automata.ReporterSeparation

open D5.S0.Automata.SingleMarkerDepth

open D5.S0.Automata.PeriodicReport
open D5.S0.Automata.ReporterPairDelay
open D5.S0.Automata.ReporterHitSchedule

variable {Y : Type} {q p : ℕ} {A : ℕ → Y} {blank : Y}

/-- The adaptive and preset budgets have the same least feasible value. -/
def DepthLeast (w : Word) (A : ℕ → Y) (blank : Y) (k : ℕ) : Prop :=
  IsLeast {N | AdaptiveCost w A blank N} k ∧
    IsLeast {N | FixedCost w A blank N} k

private theorem least_of_threshold {w : Word} {k : ℕ}
    (h : ∀ N, (AdaptiveCost w A blank N ↔ k ≤ N) ∧
      (FixedCost w A blank N ↔ k ≤ N)) :
    DepthLeast w A blank k := by
  constructor
  · refine ⟨(h k).1.mpr le_rfl, ?_⟩
    intro N hN
    exact (h N).1.mp hN
  · refine ⟨(h k).2.mpr le_rfl, ?_⟩
    intro N hN
    exact (h N).2.mp hN

open Classical in
/-- The minimum reachable state count and maximum pairwise delay are both attained. -/
def StateDelay (w : Word) (A : ℕ → Y) (blank : Y) (s h : ℕ) : Prop :=
  IsLeast {m : ℕ | ∃ (τ : Type) (_inst : Fintype τ) (M : Machine τ Y),
    TraceCorrectNat w A blank M ∧ Fintype.card (Reachable M) = m} s ∧
    IsGreatest (Delays w A blank) h

private theorem least_of_marker (hs : Single q p A blank)
    (k : ℕ) (hk : 0 < k) (he : ∀ n, A (n + k) = A n) : q ≤ k := by
  have hmark : A p ≠ blank := (hs.2 p).mpr rfl
  have hm : p + k ≡ p + 0 [MOD q] := by
    rw [Nat.add_zero]
    exact (hs.2 (p + k)).mp (by rw [he]; exact hmark)
  exact Nat.le_of_dvd hk
    (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' p hm))

private theorem active_card [NeZero q] (hs : Single q p A blank)
    [Fintype {a : ZMod q // A a.val ≠ blank}] :
    Fintype.card {a : ZMod q // A a.val ≠ blank} = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨(p : ZMod q), (hs.2 ((p : ZMod q).val)).mpr ?_⟩, ?_⟩
  · rw [ZMod.val_natCast, Nat.mod_mod]
  · intro x
    apply Subtype.ext
    apply ZMod.val_injective q
    change x.val.val = (p : ZMod q).val
    rw [ZMod.val_natCast]
    have h := (hs.2 x.val.val).mp x.property
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt x.val)] at h

private theorem same_parameters (hs : Single q p A blank) (hq : 2 ≤ q)
    (w : Word) (hw : w.length = q) :
    StateDelay w A blank (2 * q - 1) (2 * q - 2) := by
  classical
  letI : NeZero q := ⟨by omega⟩
  constructor
  · have e := exact_minimum_nat (q := q) w A blank hs.1 (least_of_marker hs)
    rw [hw, active_card hs, Nat.mul_one,
      show q + (q - 1) = 2 * q - 1 by omega] at e
    exact e
  · have e := (single_marker_delay w A blank q (p % q) hq
      (Nat.mod_lt p (by omega)) hs.1 hs.2).2
    rw [hw, show max 1 q + (q - 2) = 2 * q - 2 by omega] at e
    exact e

/-- A single change to the leading bit leaves the other two parameters
unchanged and separates linear from quadratic identification depth. -/
theorem separation (hs : Single q p A blank) (hq : 2 ≤ q) :
    StateDelay (List.replicate q false) A blank (2 * q - 1) (2 * q - 2) ∧
    StateDelay (needle true false (q - 1)) A blank (2 * q - 1) (2 * q - 2) ∧
    DepthLeast (List.replicate q false) A blank (2 * q - 2) ∧
    DepthLeast (needle true false (q - 1)) A blank (q * q + q - 3) ∧
    2 * q - 2 < q * q + q - 3 := by
  have h : q - 1 + 1 = q := by omega
  have hmul := Nat.mul_le_mul_right q hq
  refine ⟨same_parameters hs hq _ (List.length_replicate ..),
    same_parameters hs hq _ ?_, ?_, ?_, by omega⟩
  · simp only [needle, List.length_cons, List.length_replicate, h]
  · have e := least_of_threshold (constant_depth hs hq q false)
    rwa [show max 1 q + q - 2 = 2 * q - 2 by omega] at e
  · have ho : orbit q q = 1 := by
      rw [orbit, Nat.gcd_self, Nat.div_self (by omega)]
    have ht : q * (q - 1 + 1) - 1 + (q - 2) / orbit q (q - 1 + 1) =
        q * q + q - 3 := by
      rw [h, ho, Nat.div_one]
      omega
    have e := least_of_threshold (needle_depth hs hq (by decide : true ≠ false)
      (q - 1) (by omega))
    rwa [ht] at e

end D5.S0.Automata.ReporterSeparation
