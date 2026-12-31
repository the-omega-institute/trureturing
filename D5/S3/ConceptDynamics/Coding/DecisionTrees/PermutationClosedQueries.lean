/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationClosedQueries
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/PermutationClosedQueries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Adaptive and fixed point queries have equal recovery budgets under coordinate permutation closure. -/

import D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic

/-! Omega original.

Deterministic point queries for targets preserved by coordinate permutations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationClosedQueries

open D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
  (PassiveProtocol runPassiveProtocol passive_adaptive_transcript_upper_bound)

universe u v w z

variable {I : Type u} {X : Type v} {A : Type w} {Y : Type z}

private abbrev Run (f : X → I → A) :=
  runPassiveProtocol (fun i x => f x i)

private def scan : List I → PassiveProtocol I (fun _ => A)
  | [] => .stop
  | i :: rest => .query i (fun _ => scan rest)

private theorem scan_run (f : X → I → A) (s : List I) (x : X) :
    Run f (scan s) x = s.map (fun i => (⟨i, f x i⟩ : Σ _ : I, A)) := by
  induction s with
  | nil => rfl
  | cons i rest ih => simp only [scan, runPassiveProtocol, List.map_cons, ih]

private theorem scan_agrees (f : X → I → A) (s : List I) (x y : X)
    (h : Run f (scan s) x = Run f (scan s) y) :
    ∀ i ∈ s, f x i = f y i := by
  intro i hi
  rw [scan_run, scan_run, List.map_inj_left] at h
  exact congrArg (fun entry : Σ _ : I, A => entry.2) (h i hi)

/-- Extend the fixed assignments so the new queried coordinate also lands in the
common set. A query already assigned inside that set needs no update. -/
private theorem extend_assignment {D S : Finset I} {σ : Equiv.Perm I}
    (h : ∀ i ∈ D, σ i ∈ S) (room : D.card < S.card) (q : I) :
    ∃ τ : Equiv.Perm I, (∀ i ∈ D, τ i = σ i) ∧ τ q ∈ S := by
  classical
  by_cases hq : σ q ∈ S
  · exact ⟨σ, fun _ _ => rfl, hq⟩
  obtain ⟨j, hj, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := D.map σ.toEmbedding) (t := S) (by simpa only [Finset.card_map] using room)
  refine ⟨σ.setValue q j, ?_, by simpa only [Equiv.setValue_eq] using hj⟩
  intro i hi
  have hiq : i ≠ q := fun e => hq (e ▸ h i hi)
  have hij : i ≠ σ.symm j := by
    intro e
    apply fresh
    exact Finset.mem_map.mpr ⟨i, hi, by simp [e]⟩
  simp only [Equiv.setValue, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hiq hij]

/-- A common fixed-set readout can be propagated along a realized protocol branch
while preserving the previously assigned answers, the two targets and the budget. -/
private theorem matching_runs (f : X → I → A) (g : X → Y)
    (closed : ∀ x (σ : Equiv.Perm I), ∃ x', f x' = f x ∘ σ ∧ g x' = g x)
    (S : Finset I) (x y : X) (agree : ∀ i ∈ S, f x i = f y i)
    (P : PassiveProtocol I (fun _ => A)) (d : ℕ)
    (D : Finset I) (σ : Equiv.Perm I)
    (assigned : ∀ i ∈ D, σ i ∈ S) (room : D.card + d ≤ S.card)
    (budget : ∀ a, (∀ i ∈ D, f a i = f x (σ i)) → (Run f P a).length ≤ d) :
    ∃ a b, g a = g x ∧ g b = g y ∧
      (∀ i ∈ D, f a i = f x (σ i)) ∧ (∀ i ∈ D, f b i = f y (σ i)) ∧
      Run f P a = Run f P b := by
  classical
  induction P generalizing d D σ with
  | stop =>
    obtain ⟨a, ha, hga⟩ := closed x σ
    obtain ⟨b, hb, hgb⟩ := closed y σ
    exact ⟨a, b, hga, hgb, fun i _ => congrFun ha i, fun i _ => congrFun hb i, rfl⟩
  | query q next ih =>
    obtain ⟨a, ha, _⟩ := closed x σ
    have hab := budget a (fun i _ => congrFun ha i)
    simp only [Run, runPassiveProtocol, List.length_cons] at hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    obtain ⟨τ, hτ, hq⟩ := extend_assignment assigned (by omega) q
    let D' := insert q D
    have hD' : ∀ i ∈ D', τ i ∈ S := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hq
      · rw [hτ i hi]
        exact assigned i hi
    have room' : D'.card + d ≤ S.card := by
      have hi := Finset.card_insert_le q D
      change (insert q D).card + d ≤ S.card
      omega
    let answer := f x (τ q)
    have budget' (b : X) (hb : ∀ i ∈ D', f b i = f x (τ i)) :
        (Run f (next answer) b).length ≤ d := by
      have hfull := budget b (fun i hi =>
        (hb i (Finset.mem_insert_of_mem hi)).trans (congrArg (f x) (hτ i hi)))
      have hbq := hb q (Finset.mem_insert_self q D)
      simp only [Run, runPassiveProtocol, hbq, List.length_cons] at hfull
      exact Nat.le_of_succ_le_succ hfull
    obtain ⟨a', b', hga', hgb', ha', hb', ht⟩ :=
      ih answer d D' τ hD' room' budget'
    refine ⟨a', b', hga', hgb', ?_, ?_, ?_⟩
    · intro i hi
      exact (ha' i (Finset.mem_insert_of_mem hi)).trans (congrArg (f x) (hτ i hi))
    · intro i hi
      exact (hb' i (Finset.mem_insert_of_mem hi)).trans (congrArg (f y) (hτ i hi))
    · have ha'q := ha' q (Finset.mem_insert_self q D)
      have hb'q := (hb' q (Finset.mem_insert_self q D)).trans (agree (τ q) hq).symm
      simpa only [Run, runPassiveProtocol, ha'q, hb'q] using
        congrArg (List.cons ⟨q, answer⟩) ht

/-- Permutation closure of each target fiber makes an actual-path budget equivalent
to separation by any fixed set of the same size, capped at the number of coordinates. -/
theorem adaptive_iff_fixed [Fintype I]
    (f : X → I → A) (g : X → Y) (k : ℕ) (S : Finset I)
    (closed : ∀ x (σ : Equiv.Perm I), ∃ x', f x' = f x ∘ σ ∧ g x' = g x)
    (hS : S.card = min k (Fintype.card I)) :
    (∃ P : PassiveProtocol I (fun _ => A),
      (∀ x, (runPassiveProtocol (fun i x => f x i) P x).length ≤ k) ∧
      ∀ x y, runPassiveProtocol (fun i z => f z i) P x =
        runPassiveProtocol (fun i z => f z i) P y → g x = g y) ↔
    ∀ x y, (∀ i ∈ S, f x i = f y i) → g x = g y := by
  classical
  constructor
  · rintro ⟨P, budget, separates⟩ x y agree
    by_cases hk : k ≤ Fintype.card I
    · have room : (∅ : Finset I).card + k ≤ S.card := by
        simp only [Finset.card_empty, Nat.zero_add, hS, min_eq_left hk, le_refl]
      obtain ⟨a, b, ha, hb, _, _, ht⟩ := matching_runs f g closed S x y agree P k ∅
        (Equiv.refl I) (by simp) room (fun a _ => budget a)
      exact ha.symm.trans ((separates a b ht).trans hb)
    · have hall : S = Finset.univ :=
        Finset.eq_univ_of_card _ (hS.trans (min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hk))))
      have hxy : f x = f y := funext fun i => agree i (by simp [hall])
      obtain ⟨factor, hf⟩ :=
        passive_adaptive_transcript_upper_bound (fun i x => f x i) P
      apply separates x y
      rw [hf]
      exact congrArg factor hxy
  · intro separates
    refine ⟨scan S.toList, ?_, ?_⟩
    · intro x
      change (Run f (scan S.toList) x).length ≤ k
      rw [scan_run, List.length_map, Finset.length_toList, hS]
      exact min_le_left _ _
    · intro x y ht
      apply separates x y
      intro i hi
      exact scan_agrees f S.toList x y ht i (Finset.mem_toList.mpr hi)

end D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationClosedQueries
