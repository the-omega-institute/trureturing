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

open D5.S3.Observer.Budget.EqualityQueryScheduleNormalForm (equalityReadout scan scan_identifies_with_exact_depth)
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

/-- A scan ignores the last entry, so two states outside its queried prefix
have the same transcript even if only one appears in the order. -/
private theorem scan_miss (qs : List α) (r x : α) (hx : x ∉ qs) (hr : r ∉ qs) :
    observe (scan (qs ++ [r])) x = observe (scan (qs ++ [r])) r := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hxq : x ≠ q := fun h => hx (List.mem_cons.mpr (Or.inl h))
    have hrq : r ≠ q := fun h => hr (List.mem_cons.mpr (Or.inl h))
    have tail := ih (fun h => hx (List.mem_cons_of_mem _ h))
      (fun h => hr (List.mem_cons_of_mem _ h))
    cases qs <;> simp [observe, scan, runPassiveProtocol, equalityReadout, hxq, hrq] at tail ⊢
    exact tail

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
  obtain ⟨r, hr, hmax⟩ := Finset.exists_mem_eq_sup S hS (fun x => (fiber S f (f x)).card)
  let R := fiber S f (f r)
  let Q := S \ R
  have subR : R ⊆ S := fun x hx => (mem_fiber.mp hx).1
  have cardQ : Q.card = S.card - largestFiber S f := by
    rw [Finset.card_sdiff_of_subset subR]
    exact congrArg (fun n => S.card - n) hmax.symm
  have hrR : r ∈ R := mem_fiber.mpr ⟨hr, rfl⟩
  have upperFixed :
      ∀ x ∈ S, ∀ y ∈ S, (∀ q ∈ Q, equalityReadout q x = equalityReadout q y) →
        f x = f y := by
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
  have upperAdaptive (hk : S.card - largestFiber S f ≤ k) :
      ∃ P : Protocol α, (∀ x ∈ S, (observe P x).length ≤ k) ∧
        (∀ x ∈ S, ∀ y ∈ S, observe P x = observe P y → f x = f y) := by
    let order := Q.toList ++ [r]
    have outside : r ∉ Q.toList := by simp [Q, hrR]
    have distinct : order.Nodup := by
      simpa [order, List.nodup_append] using
        And.intro (Finset.nodup_toList Q) (show r ∉ Q by simpa using outside)
    obtain ⟨ident, depth⟩ := scan_identifies_with_exact_depth order distinct
    have represent (x : α) (hx : x ∈ S) :
        ∃ z ∈ order, f x = f z ∧ observe (scan order) x = observe (scan order) z := by
      by_cases hq : x ∈ Q
      · exact ⟨x, List.mem_append_left _ (Finset.mem_toList.mpr hq), rfl, rfl⟩
      · have hxR : x ∈ R := by
          by_contra hn
          exact hq (Finset.mem_sdiff.mpr ⟨hx, hn⟩)
        exact ⟨r, by simp [order], (mem_fiber.mp hxR).2,
          scan_miss Q.toList r x (by simpa using hq) outside⟩
    refine ⟨scan order, ?_, ?_⟩
    · intro x hx
      obtain ⟨z, hz, _, he⟩ := represent x hx
      rw [he, show observe (scan order) z = runPassiveProtocol equalityReadout (scan order) z
        from rfl, depth z hz]
      exact (min_le_right _ _).trans (by simpa [order, cardQ] using hk)
    · intro x hx y hy same
      obtain ⟨z, hz, fx, tx⟩ := represent x hx
      obtain ⟨w, hw, fy, ty⟩ := represent y hy
      have eq := ident z hz w hw (tx.symm.trans (same.trans ty))
      exact fx.trans ((congrArg f eq).trans fy.symm)
  have lowerFixed (T : Finset α) (sub : T ⊆ S) (cardT : T.card ≤ k)
      (same : ∀ x ∈ S, ∀ y ∈ S, (∀ q ∈ T, equalityReadout q x = equalityReadout q y) →
        f x = f y) : S.card - largestFiber S f ≤ k := by
    let U := S \ T
    have cardU : U.card = S.card - T.card := Finset.card_sdiff_of_subset sub
    have cap : U.card ≤ largestFiber S f := by
      by_cases ne : U.Nonempty
      · refine fiber_size_bound Finset.sdiff_subset ne ?_
        intro x hx y hy
        obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hyS, hyT⟩ := Finset.mem_sdiff.mp hy
        apply same x hxS y hyS
        intro q hq
        have hxq : x ≠ q := fun e => hxT (e.symm ▸ hq)
        have hyq : y ≠ q := fun e => hyT (e.symm ▸ hq)
        simp [equalityReadout, hxq, hyq]
      · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
    omega
  exact ⟨⟨fun ⟨P, hb, hf⟩ => lower P hb hf, upperAdaptive⟩,
    ⟨fun ⟨T, sub, cardT, same⟩ => lowerFixed T sub cardT same,
      fun hk => ⟨Q, Finset.sdiff_subset, cardQ ▸ hk, upperFixed⟩⟩⟩

end D5.S3.Observer.Budget.EqualityQueryTargetBudget
