/- GID: D5/S3/Observer/Budget/EqualityQueryTargetBudget
   generality: G
   mirror-B: D5/B/S3/Observer/Budget/EqualityQueryTargetBudget
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact adaptive and fixed equality-query budgets for recovery of a target. -/

import D5.S3.Observer.Budget.EqualityQueryScheduleNormalForm
import Mathlib.Data.Finset.Lattice.Fold

/-! Omega original.

One target fiber can be left unqueried. Actual equality-query paths cannot
leave more surviving candidates than the largest target fiber.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Budget.EqualityQueryTargetBudget

open D5.S3.Observer.Budget.EqualityQueryScheduleNormalForm (equalityReadout)
open D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
  (PassiveProtocol runPassiveProtocol)

universe u v

variable {α : Type u} {β : Type v} [DecidableEq α]

private abbrev Protocol (α : Type u) := PassiveProtocol α (fun _ => Bool)

private abbrev observe (P : Protocol α) (x : α) :=
  runPassiveProtocol equalityReadout P x

/-- The candidates attaining the given target value. -/
noncomputable def fiber (S : Finset α) (f : α → β) (b : β) : Finset α := by
  classical exact S.filter (fun x => f x = b)

/-- Largest cardinality of a realized target fiber, with value zero on the empty set. -/
noncomputable def largestFiber (S : Finset α) (f : α → β) : ℕ :=
  S.sup (fun x => (fiber S f (f x)).card)

omit [DecidableEq α] in
private theorem mem_fiber {S : Finset α} {f : α → β} {b : β} {x : α} :
    x ∈ fiber S f b ↔ x ∈ S ∧ f x = b := by
  classical simp [fiber]

/-- A common realized transcript loses at most one candidate per query along the
negative branches. If the next negative branch is empty, the remaining set is a singleton. -/
private theorem common_run (P : Protocol α) (S : Finset α) (hS : S.Nonempty) :
    ∃ R ⊆ S, R.Nonempty ∧
      (∀ x ∈ R, ∀ y ∈ R, observe P x = observe P y) ∧
      ∀ x ∈ R, S.card ≤ R.card + (observe P x).length := by
  induction P generalizing S with
  | stop =>
    exact ⟨S, Finset.Subset.rfl, hS, fun _ _ _ _ => rfl, fun x _ => by
      simp [observe, runPassiveProtocol]⟩
  | query q next ih =>
    by_cases h : (S.erase q).Nonempty
    · obtain ⟨R, hR, hr, same, count⟩ := ih false (S.erase q) h
      have neg (x : α) (hx : x ∈ R) : equalityReadout q x = false := by
        simp [equalityReadout, (Finset.mem_erase.mp (hR hx)).1]
      refine ⟨R, hR.trans (Finset.erase_subset _ _), hr, ?_, ?_⟩
      · intro x hx y hy
        simp only [observe, runPassiveProtocol, neg x hx, neg y hy, List.cons.injEq,
          true_and]
        exact same x hx y hy
      · intro x hx
        have hcnt := count x hx
        have hcard := Finset.pred_card_le_card_erase (s := S) (a := q)
        simp only [observe, runPassiveProtocol, neg x hx, List.length_cons]
        change S.card ≤ R.card + ((observe (next false) x).length + 1)
        omega
    · have only (x : α) (hx : x ∈ S) : x = q := by
        by_contra hn
        exact h ⟨x, Finset.mem_erase.mpr ⟨hn, hx⟩⟩
      exact ⟨S, Finset.Subset.rfl, hS, fun x hx y hy =>
        congrArg (observe (.query q next)) ((only x hx).trans (only y hy).symm),
        fun x _ => Nat.le_add_right _ _⟩

omit [DecidableEq α] in
private theorem fiber_size_bound {S R : Finset α} {f : α → β}
    (hR : R ⊆ S) (hN : R.Nonempty)
    (same : ∀ x ∈ R, ∀ y ∈ R, f x = f y) : R.card ≤ largestFiber S f := by
  obtain ⟨r, hr⟩ := hN
  calc
    R.card ≤ (fiber S f (f r)).card :=
      Finset.card_le_card (fun x hx => mem_fiber.mpr ⟨hR hx, same x hx r hr⟩)
    _ ≤ largestFiber S f := Finset.le_sup (f := fun x => (fiber S f (f x)).card) (hR hr)

private def fixed (qs : List α) : Protocol α :=
  qs.foldr (fun q P => .query q (fun _ => P)) .stop

private theorem fixed_readout (qs : List α) (x : α) :
    observe (fixed qs) x = qs.map (fun q => (⟨q, equalityReadout q x⟩ : Σ _ : α, Bool)) := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    simpa only [fixed, List.foldr_cons, observe, runPassiveProtocol, List.map_cons,
      List.cons.injEq, true_and] using ih

private theorem fixed_same (qs : List α) (x y : α) :
    observe (fixed qs) x = observe (fixed qs) y ↔
      ∀ q ∈ qs, equalityReadout q x = equalityReadout q y := by
  rw [fixed_readout, fixed_readout, List.map_inj_left]
  constructor
  · intro h q hq
    exact congrArg (fun a : Σ _ : α, Bool => a.2) (h q hq)
  · intro h q hq
    rw [h q hq]

/-- An adaptive equality-query budget suffices exactly when a fixed subset of
centers of that budget suffices, and both are characterized by leaving a largest
target fiber unqueried. -/
theorem budget_iff (S : Finset α) (f : α → β) (k : ℕ) :
    ((∃ P : Protocol α,
      (∀ x ∈ S, (observe P x).length ≤ k) ∧
      (∀ x ∈ S, ∀ y ∈ S, observe P x = observe P y → f x = f y)) ↔
      S.card - largestFiber S f ≤ k) ∧
    ((∃ Q ⊆ S, Q.card ≤ k ∧
      ∀ x ∈ S, ∀ y ∈ S, (∀ q ∈ Q, equalityReadout q x = equalityReadout q y) →
        f x = f y) ↔ S.card - largestFiber S f ≤ k) := by
  classical
  by_cases hS : S.Nonempty
  swap
  · have empty := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simp [largestFiber]
    exact ⟨.stop⟩
  have lower (P : Protocol α) (hb : ∀ x ∈ S, (observe P x).length ≤ k)
      (hf : ∀ x ∈ S, ∀ y ∈ S, observe P x = observe P y → f x = f y) :
      S.card - largestFiber S f ≤ k := by
    obtain ⟨R, sub, ne, same, count⟩ := common_run P S hS
    have hc := fiber_size_bound sub ne (fun x hx y hy => hf x (sub hx) y (sub hy) (same x hx y hy))
    obtain ⟨x, hx⟩ := ne
    have n := count x hx
    have d := hb x (sub hx)
    omega
  have upper (hk : S.card - largestFiber S f ≤ k) :
      ∃ Q ⊆ S, Q.card ≤ k ∧
        ∀ x ∈ S, ∀ y ∈ S, (∀ q ∈ Q, equalityReadout q x = equalityReadout q y) →
          f x = f y := by
    obtain ⟨r, hr, hmax⟩ := Finset.exists_mem_eq_sup S hS (fun x => (fiber S f (f x)).card)
    let R := fiber S f (f r)
    let Q := S \ R
    have subR : R ⊆ S := fun x hx => (mem_fiber.mp hx).1
    have cardQ : Q.card = S.card - largestFiber S f := by
      rw [Finset.card_sdiff_of_subset subR]
      exact congrArg (fun n => S.card - n) hmax.symm
    refine ⟨Q, Finset.sdiff_subset, cardQ ▸ hk, ?_⟩
    intro x hx y hy agree
    by_cases he : x = y
    · exact congrArg f he
    · have hR (z w : α) (hz : z ∈ S) (hn : w ≠ z)
          (ag : ∀ q ∈ Q, equalityReadout q z = equalityReadout q w) : z ∈ R := by
        by_contra hnR
        have hq := ag z (Finset.mem_sdiff.mpr ⟨hz, hnR⟩)
        simp [equalityReadout, hn] at hq
      have hxR := hR x y hx (Ne.symm he) agree
      have hyR := hR y x hy he (fun q hq => (agree q hq).symm)
      exact (mem_fiber.mp hxR).2.trans (mem_fiber.mp hyR).2.symm
  have toAdaptive (Q : Finset α) (hQ : Q.card ≤ k)
      (h : ∀ x ∈ S, ∀ y ∈ S, (∀ q ∈ Q, equalityReadout q x = equalityReadout q y) →
        f x = f y) :
      ∃ P : Protocol α, (∀ x ∈ S, (observe P x).length ≤ k) ∧
        (∀ x ∈ S, ∀ y ∈ S, observe P x = observe P y → f x = f y) := by
    refine ⟨fixed Q.toList, ?_, ?_⟩
    · intro x _
      rwa [fixed_readout, List.length_map, Finset.length_toList]
    · intro x hx y hy he
      exact h x hx y hy (fun q hq =>
        (fixed_same Q.toList x y).mp he q (Finset.mem_toList.mpr hq))
  exact ⟨⟨fun ⟨P,hb,hf⟩ => lower P hb hf,
      fun hk => let ⟨Q,_,hQ,h⟩ := upper hk; toAdaptive Q hQ h⟩,
    ⟨fun ⟨Q,_,hQ,h⟩ => let ⟨P,hb,hf⟩ := toAdaptive Q hQ h; lower P hb hf, upper⟩⟩

end D5.S3.Observer.Budget.EqualityQueryTargetBudget
