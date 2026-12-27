/- GID: D5/S1/Dynamics/Symbolic/BlockInflation/MaxMinRules
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/BlockInflation/MaxMinRules
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Infinitely many rules exact at every scale are neither OR nor AND over shifts. -/

import D5.S1.Dynamics.Symbolic.BlockInflation.NestedExtrema
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic.Linarith

/-!
# Rules that satisfy the scale law at every scale without being an OR or an AND

For two different axes `i` and `j` consider the binary rules
`max_{0 ≤ s ≤ h} min_{0 ≤ t ≤ 1} x (v + s e_i + t e_j)` with `h = 1, 2, 3, …`.

* `maxMinRule_exact`: they are pairwise different, satisfy the scale law at every `b ≥ 1`, and none
  of them is an OR or an AND over a finite set of shifts. So in every dimension `d ≥ 2` there are
  infinitely many nonlinear rules with all scales.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Dynamics.Symbolic.BlockInflation.MaxMinRules

open D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open D5.S1.Dynamics.Symbolic.BlockInflation.NestedExtrema

variable {ι : Type*} [DecidableEq ι]

private theorem false_lt_iff (a : Bool) : false < a ↔ a = true := by
  cases a <;> decide

private theorem step_isMax_eq_true {q : Quantifier ι} (h : q.isMax = true) {x : (ι → ℤ) → Bool}
    {v : ι → ℤ} : quantifierStep q x v = true ↔
      ∃ i, q.lo ≤ i ∧ i ≤ q.hi ∧ x (v + Pi.single q.axis i) = true := by
  rw [quantifierStep, ite_eq_left h, ← false_lt_iff, Finset.lt_sup'_iff]
  simp only [false_lt_iff, Finset.mem_Icc, and_assoc]

private theorem step_isMin_eq_true {q : Quantifier ι} (h : q.isMax = false) {x : (ι → ℤ) → Bool}
    {v : ι → ℤ} : quantifierStep q x v = true ↔
      ∀ i, q.lo ≤ i → i ≤ q.hi → x (v + Pi.single q.axis i) = true := by
  rw [quantifierStep, ite_eq_right (by simp [h]), ← false_lt_iff, Finset.lt_inf'_iff]
  simp only [false_lt_iff, Finset.mem_Icc, and_imp]

private theorem forall_two {p : (ι → ℤ) → Prop} {v : ι → ℤ} {k : ι} :
    (∀ i : ℤ, 0 ≤ i → i ≤ 1 → p (v + Pi.single k i)) ↔ p v ∧ p (v + Pi.single k 1) := by
  constructor
  · intro h
    have h0 := h 0 le_rfl zero_le_one
    rw [Pi.single_zero, add_zero] at h0
    exact ⟨h0, h 1 zero_le_one le_rfl⟩
  · rintro ⟨h0, h1⟩ i hi0 hi1
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rwa [Pi.single_zero, add_zero]
    · exact h1

/-- The rule `max_{0 ≤ s ≤ h} min_{0 ≤ t ≤ 1} x (v + s e_i + t e_j)`. -/
noncomputable def maxMinRule (i j : ι) (h : ℕ) : ((ι → ℤ) → Bool) → (ι → ℤ) → Bool :=
  nestedRule [⟨i, true, 0, h, Int.natCast_nonneg h⟩, ⟨j, false, 0, 1, zero_le_one⟩]

private theorem maxMinRule_eq_true {i j : ι} {h : ℕ} {x : (ι → ℤ) → Bool} {v : ι → ℤ} :
    maxMinRule i j h x v = true ↔ ∃ s : ℤ, 0 ≤ s ∧ s ≤ h ∧ x (v + Pi.single i s) = true ∧
      x (v + Pi.single i s + Pi.single j 1) = true := by
  refine (step_isMax_eq_true (q := ⟨i, true, 0, h, Int.natCast_nonneg h⟩) rfl).trans
    (exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => ?_)
  exact (step_isMin_eq_true (q := ⟨j, false, 0, 1, zero_le_one⟩) rfl).trans
    (forall_two (p := fun w => x w = true))

private theorem maxMinRule_injective {i j : ι} (hij : i ≠ j) :
    Function.Injective (maxMinRule i j) := by
  have key : ∀ h h' : ℕ, h < h' → maxMinRule i j h ≠ maxMinRule i j h' := by
    intro h h' hlt heq
    have h1 : maxMinRule i j h' (fun w => decide (w i = h')) 0 = true := by
      rw [maxMinRule_eq_true]
      exact ⟨h', Int.natCast_nonneg _, le_rfl, by simp, by simp [Pi.single_eq_of_ne hij]⟩
    rw [← heq, maxMinRule_eq_true] at h1
    obtain ⟨s, -, h2, h3, -⟩ := h1
    have h4 : s = h' := by simpa using h3
    have h5 : (h : ℤ) < h' := by exact_mod_cast hlt
    linarith
  intro h h' heq
  rcases lt_trichotomy h h' with hlt | h1 | hlt
  · exact absurd heq (key _ _ hlt)
  · exact h1
  · exact absurd heq.symm (key _ _ hlt)

/-- **Exact rules beyond OR and AND.** For two different axes `i ≠ j` the rules
`max_{0 ≤ s ≤ h} min_{0 ≤ t ≤ 1} x (v + s e_i + t e_j)` are pairwise different. For `h ≥ 1` such a
rule satisfies the scale law at every `b ≥ 1`, and it is neither the OR nor the AND over any finite
set of shifts. -/
theorem maxMinRule_exact {i j : ι} (hij : i ≠ j) :
    Function.Injective (maxMinRule i j) ∧
      ∀ h : ℕ, 1 ≤ h → (∀ b : ℕ, 1 ≤ b → ScaleLaw (maxMinRule i j h) b) ∧
        ∀ N : Finset (ι → ℤ), (maxMinRule i j h ≠ fun x v => N.sup fun n => x (v + n)) ∧
          maxMinRule i j h ≠ fun x v => N.inf fun n => x (v + n) := by
  classical
  refine ⟨maxMinRule_injective hij, fun h hh => ?_⟩
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  refine ⟨fun b hb => ?_, fun N => ⟨fun heq => ?_, fun heq => ?_⟩⟩
  · rcases hb.lt_or_eq with hb | rfl
    · refine (scaleLaw_nestedRule_iff hb _ (by simpa using hij)).2 ?_
      rw [outsideFirstBlock, List.filter_eq_self.2]
      · intro q hq
        change q ∈ [(⟨j, false, 0, 1, zero_le_one⟩ : Quantifier ι)] at hq
        rw [List.mem_singleton] at hq
        rw [hq]
        rfl
      · intro q hq
        rw [List.mem_cons, List.mem_singleton] at hq
        rw [decide_eq_true_eq]
        rcases hq with rfl | rfl
        · change (0 : ℤ) < h
          linarith
        · exact zero_lt_one
    · exact (one_mem (scaleSet _)).2
  · -- a single one is erased by the rule and kept by OR
    by_cases hN : N.Nonempty
    · obtain ⟨n, hn⟩ := hN
      have h1 : N.sup (fun m => decide (0 + m = n)) = true := by
        refine le_antisymm (Bool.le_true _) ?_
        have h2 := Finset.le_sup (f := fun m : ι → ℤ => decide (0 + m = n)) hn
        simpa using h2
      have h2 : maxMinRule i j h (fun w => decide (w = n)) 0 = true :=
        (congrFun (congrFun heq fun w => decide (w = n)) 0).trans h1
      obtain ⟨s, -, -, h3, h4⟩ := maxMinRule_eq_true.1 h2
      have h5 := congrFun ((of_decide_eq_true h4).trans (of_decide_eq_true h3).symm) j
      simp at h5
    · rw [Finset.not_nonempty_iff_eq_empty] at hN
      have h2 := congrFun (congrFun heq fun _ => true) 0
      rw [hN] at h2
      have h3 : maxMinRule i j h (fun _ => true) 0 = true :=
        maxMinRule_eq_true.2 ⟨0, le_rfl, by linarith, rfl, rfl⟩
      rw [h3] at h2
      exact absurd h2 (by simp)
  · -- a single zero is erased by the rule and kept by AND
    by_cases hN : N.Nonempty
    · obtain ⟨n, hn⟩ := hN
      have h1 : N.inf (fun m => decide (0 + m ≠ n)) = false := by
        refine le_antisymm ?_ (Bool.false_le _)
        have h2 := Finset.inf_le (f := fun m : ι → ℤ => decide (0 + m ≠ n)) hn
        simpa using h2
      have h2 : maxMinRule i j h (fun w => decide (w ≠ n)) 0 = false :=
        (congrFun (congrFun heq fun w => decide (w ≠ n)) 0).trans h1
      have h3 : maxMinRule i j h (fun w => decide (w ≠ n)) 0 = true := by
        rw [maxMinRule_eq_true]
        simp only [decide_eq_true_eq]
        have hval : ∀ s : ℤ, (0 + Pi.single i s : ι → ℤ) i = s ∧
            (0 + Pi.single i s + Pi.single j 1 : ι → ℤ) i = s := fun s => by
          simp [Pi.single_eq_of_ne hij]
        by_cases h4 : n i = 0
        · refine ⟨1, zero_le_one, hh', fun h5 => ?_, fun h5 => ?_⟩
          · have := (hval 1).1; rw [h5, h4] at this; exact zero_ne_one this
          · have := (hval 1).2; rw [h5, h4] at this; exact zero_ne_one this
        · refine ⟨0, le_rfl, by linarith, fun h5 => h4 ?_, fun h5 => h4 ?_⟩
          · have := (hval 0).1; rwa [h5] at this
          · have := (hval 0).2; rwa [h5] at this
      rw [h3] at h2
      exact absurd h2 (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty] at hN
      have h2 := congrFun (congrFun heq fun _ => false) 0
      rw [hN] at h2
      have h3 : maxMinRule i j h (fun _ => false) 0 = true := h2
      rw [maxMinRule_eq_true] at h3
      obtain ⟨s, -, -, h4, -⟩ := h3
      exact absurd h4 (by simp)

end D5.S1.Dynamics.Symbolic.BlockInflation.MaxMinRules
