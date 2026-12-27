/- GID: D5/S0/Computability/GuardedRules/ScheduleIndependence
   generality: G
   mirror-B: D5/B/S0/Computability/GuardedRules/ScheduleIndependence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Agreement of all schedules does not force guarded rules to commute. -/

import D5.S0.Computability.GuardedRules.ComputedFunctions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Schedules can agree although the rules do not commute

For reduced rules, commuting is equivalent to a closed formula for the final state. The formula
cannot be weakened to the statement that all schedules agree: small programs whose rules do not
commute have the same final state, the same firing counts, or the predicted length under every
schedule. Such programs also compute more functions than commuting ones.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.GuardedRules.ScheduleIndependence

open D5.S0.Computability.GuardedRules.Commutation
open D5.S0.Computability.GuardedRules.Commutation.Rule
open D5.S0.Computability.GuardedRules.FiringSequences
open D5.S0.Computability.GuardedRules.ReducedSchedules
open D5.S0.Computability.GuardedRules.ComputedFunctions

variable {I J : Type*} {r : J → Rule I}

/-- A weight that drops at every firing bounds the length of firable words. -/
private theorem weight_run (V : (I →₀ ℕ) → ℕ) (hV : ∀ j s, (r j).d ≤ s → V ((r j).T s) + 1 ≤ V s)
    (w : List J) (s : I →₀ ℕ) (hw : Firable r w s) : V (run r w s) + w.length ≤ V s := by
  induction w generalizing s with
  | nil => simp [run]
  | cons j w ih =>
    have h1 := ih _ hw.2
    have h2 := hV j s hw.1
    change V (run r w ((r j).T s)) + (w.length + 1) ≤ V s
    omega

private theorem not_infinite_of_weight (V : (I →₀ ℕ) → ℕ)
    (hV : ∀ j s, (r j).d ≤ s → V ((r j).T s) + 1 ≤ V s) (s : I →₀ ℕ) :
    ¬ ∃ σ, IsInfiniteFiring r s σ := by
  rintro ⟨σ, hσ⟩
  have h := weight_run V hV _ s (hσ (V s + 1))
  simp only [List.length_map, List.length_range] at h
  omega

/-- The rule on `Fin n` with given coordinates. -/
private noncomputable def mk {n : ℕ} (a d : Fin n → ℕ) : Rule (Fin n) :=
  ⟨Finsupp.equivFunOnFinite.symm a, Finsupp.equivFunOnFinite.symm d⟩

private theorem run_fin {n : ℕ} {r : Fin n → Rule I} {w : List (Fin n)} {s : I →₀ ℕ}
    (hw : Firable r w s) (i : I) :
    (run r w s i : ℤ) = s i + ∑ j, (w.count j : ℤ) * ((r j).a i - (r j).d i) := by
  rw [run_of_firable hw i, finsum_eq_sum_of_fintype]
  rfl

private theorem T_fin {n : ℕ} {r : Rule (Fin n)} {s : Fin n →₀ ℕ} (h : r.d ≤ s) (i : Fin n) :
    r.T s i = s i - r.d i + r.a i := by simp [T, h]

private theorem le_fin {n : ℕ} {f g : Fin n →₀ ℕ} : f ≤ g ↔ ∀ i, f i ≤ g i := Iff.rfl

/-- Two rules of a reduced family with a common conflict register do not commute. -/
private theorem not_pairwise_commute (hred : ∀ j, (r j).Reduced) {j t : J}
    (hjt : r j ≠ r t) {i : I} (hi : i ∈ conflictSet (r j) (r t)) :
    ¬ Pairwise fun j t => Function.Commute (r j).T (r t).T := by
  intro h
  rcases (commute_iff_of_reduced (hred j) (hred t)).1.1 (h fun h' => hjt (h' ▸ rfl)) with h1 | h1
  · exact hjt h1
  · rw [h1] at hi
    exact hi

/-- `A → B`, `B → C`. -/
private noncomputable def chain : Fin 2 → Rule (Fin 3) :=
  ![mk ![0, 1, 0] ![1, 0, 0], mk ![0, 0, 1] ![0, 1, 0]]

/-- `A → B`, `A → C`, `B → ∅`, `C → ∅`. -/
private noncomputable def fork : Fin 4 → Rule (Fin 3) :=
  ![mk ![0, 1, 0] ![1, 0, 0], mk ![0, 0, 1] ![1, 0, 0], mk ![0, 0, 0] ![0, 1, 0],
    mk ![0, 0, 0] ![0, 0, 1]]

private theorem chain_agrees :
    (∀ j, (chain j).Reduced) ∧ (∀ j, (chain j).d ≠ 0) ∧
      (∀ s, (¬ ∃ σ, IsInfiniteFiring chain s σ) ∧ ∃ (t : Fin 3 →₀ ℕ) (c : Fin 2 → ℕ),
        ∀ w, IsMaximalWord chain s w → run chain w s = t ∧ ∀ j, w.count j = c j) ∧
      ¬ Pairwise fun j t => Function.Commute (chain j).T (chain t).T := by
  have hred : ∀ j, (chain j).Reduced := by
    intro j i
    fin_cases j <;> fin_cases i <;> simp [chain, mk]
  refine ⟨hred, ?_, fun s => ⟨?_, ?_⟩, ?_⟩
  · intro j h
    fin_cases j
    · simpa [chain, mk] using DFunLike.congr_fun h 0
    · simpa [chain, mk] using DFunLike.congr_fun h 1
  · refine not_infinite_of_weight (fun s => 2 * s 0 + s 1) (fun j s hs => ?_) s
    have h0 := hs 0
    have h1 := hs 1
    simp only [T_fin hs]
    fin_cases j <;> simp [chain, mk] at h0 h1 ⊢ <;> omega
  · refine ⟨Finsupp.equivFunOnFinite.symm ![0, 0, s 0 + s 1 + s 2], ![s 0, s 0 + s 1],
      fun w hw => ?_⟩
    have h1 := run_fin hw.1
    have h2 := hw.2 0
    have h3 := hw.2 1
    generalize run chain w s = e at h1 h2 h3 ⊢
    simp only [le_fin, Fin.forall_fin_succ, Fin.sum_univ_succ] at h1 h2 h3
    simp [chain, mk] at h1 h2 h3
    constructor
    · ext i
      fin_cases i <;> simp <;> omega
    · intro j
      fin_cases j <;> simp <;> omega
  · refine not_pairwise_commute hred (j := 0) (t := 1) (i := 1) (fun h => ?_) ?_
    · simpa [chain, mk] using DFunLike.congr_fun (congrArg Rule.d h) 0
    · simp [conflictSet, chain, mk]

private theorem fork_length :
    (∀ j, (fork j).Reduced) ∧ (∀ j, (fork j).d ≠ 0) ∧
      (∀ s, (¬ ∃ σ, IsInfiniteFiring fork s σ) ∧
        ∀ w, IsMaximalWord fork s w → w.length = ∑ j, firingCount (fork j) s) ∧
      ¬ Pairwise fun j t => Function.Commute (fork j).T (fork t).T := by
  have hred : ∀ j, (fork j).Reduced := by
    intro j i
    fin_cases j <;> fin_cases i <;> simp [fork, mk]
  have hd : ∀ j, (fork j).d ≠ 0 := by
    intro j h
    fin_cases j
    · simpa [fork, mk] using DFunLike.congr_fun h 0
    · simpa [fork, mk] using DFunLike.congr_fun h 0
    · simpa [fork, mk] using DFunLike.congr_fun h 1
    · simpa [fork, mk] using DFunLike.congr_fun h 2
  refine ⟨hred, hd, fun s => ⟨?_, fun w hw => ?_⟩, ?_⟩
  · refine not_infinite_of_weight (fun s => 2 * s 0 + s 1 + s 2) (fun j s hs => ?_) s
    have h0 := hs 0
    have h1 := hs 1
    have h2 := hs 2
    simp only [T_fin hs]
    fin_cases j <;> simp [fork, mk] at h0 h1 h2 ⊢ <;> omega
  · have h1 := run_fin hw.1
    have h2 := hw.2 0
    have h3 := hw.2 2
    have h4 := hw.2 3
    have h5 : w.length = ∑ j, w.count j := by
      rw [← List.sum_toFinset_count_eq_length]
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
        List.count_eq_zero_of_not_mem fun h => hj (List.mem_toFinset.2 h)
    have e0 : firingCount (fork 0) s = s 0 := le_antisymm
      (by simpa [fork, mk] using (le_firingCount (hd 0)).1 (le_refl (firingCount _ s)) 0)
      ((le_firingCount (hd 0)).2 fun i => by fin_cases i <;> simp [fork, mk])
    have e1 : firingCount (fork 1) s = s 0 := le_antisymm
      (by simpa [fork, mk] using (le_firingCount (hd 1)).1 (le_refl (firingCount _ s)) 0)
      ((le_firingCount (hd 1)).2 fun i => by fin_cases i <;> simp [fork, mk])
    have e2 : firingCount (fork 2) s = s 1 := le_antisymm
      (by simpa [fork, mk] using (le_firingCount (hd 2)).1 (le_refl (firingCount _ s)) 1)
      ((le_firingCount (hd 2)).2 fun i => by fin_cases i <;> simp [fork, mk])
    have e3 : firingCount (fork 3) s = s 2 := le_antisymm
      (by simpa [fork, mk] using (le_firingCount (hd 3)).1 (le_refl (firingCount _ s)) 2)
      ((le_firingCount (hd 3)).2 fun i => by fin_cases i <;> simp [fork, mk])
    rw [h5]
    simp only [Fin.sum_univ_four, e0, e1, e2, e3]
    simp only [le_fin, Fin.forall_fin_succ, Fin.sum_univ_four] at h1 h2 h3 h4
    simp [fork, mk] at h1 h2 h3 h4
    omega
  · refine not_pairwise_commute hred (j := 0) (t := 1) (i := 0) (fun h => ?_) ?_
    · simpa [fork, mk] using DFunLike.congr_fun (congrArg Rule.a h) 1
    · simp [conflictSet, fork, mk]

/-- All schedules of a program can agree although its rules do not commute, even for reduced rules
with nonzero guards and no infinite firing sequence.

* The two rules `A → B` and `B → C` reach the same final state with the same number of firings of
  each rule under every schedule.
* The four rules `A → B`, `A → C`, `B → ∅` and `C → ∅` give every maximal firing sequence the length
  `∑ k_j`, the value it has for commuting rules, where `k_j = firingCount (r j) s`.

In both cases two of the rules do not commute. -/
theorem agreement_without_commuting :
    (∃ r : Fin 2 → Rule (Fin 3), (∀ j, (r j).Reduced) ∧ (∀ j, (r j).d ≠ 0) ∧
      (∀ s, (¬ ∃ σ, IsInfiniteFiring r s σ) ∧ ∃ (t : Fin 3 →₀ ℕ) (c : Fin 2 → ℕ),
        ∀ w, IsMaximalWord r s w → run r w s = t ∧ ∀ j, w.count j = c j) ∧
      ¬ Pairwise fun j t => Function.Commute (r j).T (r t).T) ∧
    ∃ r : Fin 4 → Rule (Fin 3), (∀ j, (r j).Reduced) ∧ (∀ j, (r j).d ≠ 0) ∧
      (∀ s, (¬ ∃ σ, IsInfiniteFiring r s σ) ∧
        ∀ w, IsMaximalWord r s w → w.length = ∑ j, firingCount (r j) s) ∧
      ¬ Pairwise fun j t => Function.Commute (r j).T (r t).T :=
  ⟨⟨chain, chain_agrees⟩, fork, fork_length⟩

/-- `X → Y + Z`, `Y → O`, `2 Z → O` on the registers `X, Y, Z, O`. -/
private noncomputable def halfRule : Fin 3 → Rule (Fin 4) :=
  ![mk ![0, 1, 1, 0] ![1, 0, 0, 0], mk ![0, 0, 0, 1] ![0, 1, 0, 0], mk ![0, 0, 0, 1] ![0, 0, 2, 0]]

private theorem floorMin_le {p : ℕ} {C : ℕ∞} {S : Finset (Fin p)} {m x : Fin p → ℕ} {i : Fin p}
    (hi : i ∈ S) : floorMin C S m x ≤ x i := by
  refine ENat.toNat_le_of_le_natCast ((min_le_right _ _).trans ((Finset.inf_le hi).trans ?_))
  exact Nat.cast_le.2 (Nat.div_le_self _ _)

private theorem not_computed_by_commuting : ¬ (IsFloorSum (fun x : Fin 1 → ℕ => x 0 + x 0 / 2) ∨
    IsInputRemainder (fun x : Fin 1 → ℕ => x 0 + x 0 / 2) ∨
    IsConstantRemainder fun x : Fin 1 → ℕ => x 0 + x 0 / 2) := by
  rintro (h | h | h)
  · obtain ⟨n, S, b, m, C, g, hSne, hSd, -, -, hg, hf⟩ := h
    have hS0 : ∀ j, (0 : Fin 1) ∈ S j := fun j => by
      obtain ⟨k, hk⟩ := hSne j
      rwa [Subsingleton.elim k 0] at hk
    have hf' : ∀ t : ℕ, t + t / 2 = g (fun _ => t) +
        ∑ j, b j * floorMin (C j) (S j) m (fun _ => t) := fun t => hf fun _ => t
    have h0 := hf' 0
    have h1 := hf' 1
    have h2 := hf' 2
    rcases hg with ⟨c, hc⟩ | ⟨o, c, ho, hc⟩
    · have : Subsingleton (Fin n) := ⟨fun j t => by
        by_contra hjt
        exact Finset.disjoint_left.1 (hSd hjt) (hS0 j) (hS0 t)⟩
      rw [hc] at h0 h1 h2
      rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨j⟩⟩
      · simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0 h1
        omega
      · rw [Fintype.sum_subsingleton _ j] at h0 h1 h2
        have h3 : b j * floorMin (C j) (S j) m (fun _ => 1) = 1 := by omega
        rw [Nat.eq_one_of_mul_eq_one_right h3] at h2
        have h4 : floorMin (C j) (S j) m (fun _ => 2) ≤ 2 := floorMin_le (hS0 j)
        omega
    · have : IsEmpty (Fin n) := ⟨fun j => ho j (Subsingleton.elim 0 o ▸ hS0 j)⟩
      rw [hc] at h0 h2
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0 h2
      omega
  · obtain ⟨o, m₀, C, S, m, -, -, -, hf⟩ := h
    have h1 := hf fun _ => 2
    have h2 : (0 : ℤ) ≤ m₀ * floorMin (min ((2 / m₀ : ℕ) : ℕ∞) C) S m (fun _ => 2) := by
      positivity
    simp only at h1
    omega
  · obtain ⟨c, m₀, C, S, m, -, -, -, hf⟩ := h
    have hf' : ∀ t : ℕ, ((t + t / 2 : ℕ) : ℤ) = c - m₀ * floorMin C S m (fun _ => t) :=
      fun t => hf fun _ => t
    have h0 := hf' 0
    have h2 := hf' 2
    have h3 : floorMin (C : ℕ∞) S m (fun _ => 0) ≤ floorMin (C : ℕ∞) S m (fun _ => 2) := by
      refine ENat.toNat_le_toNat (min_le_min le_rfl (Finset.inf_mono_fun fun k _ => ?_)) ?_
      · exact Nat.cast_le.2 (Nat.div_le_div_right (Nat.zero_le 2))
      · exact ne_top_of_le_ne_top (ENat.natCast_ne_top C) (min_le_left _ _)
    have h4 : (m₀ : ℤ) * floorMin (C : ℕ∞) S m (fun _ => 0) ≤
        m₀ * floorMin (C : ℕ∞) S m (fun _ => 2) := by exact_mod_cast Nat.mul_le_mul_left m₀ h3
    omega

/-- The function `x + ⌊x / 2⌋` is computed under every schedule by a program with reduced, pairwise
distinct rules and nonzero guards, namely `X → Y + Z`, `Y → O`, `2 Z → O`. No commuting program
computes it. -/
theorem commuting_class_strict :
    (∃ P : Program 1, (∀ j, (P.rule j).Reduced) ∧ (∀ j, (P.rule j).d ≠ 0) ∧
      Function.Injective P.rule ∧ P.Computes fun x => x 0 + x 0 / 2) ∧
    ¬ ∃ P : Program 1, P.Commuting ∧ P.Computes fun x => x 0 + x 0 / 2 := by
  refine ⟨?_, mt (computed_by_commuting_iff _).1.1 not_computed_by_commuting⟩
  let inp : Fin 1 ↪ Fin 4 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  let P : Program 1 := ⟨Fin 4, Fin 3, inferInstance, inferInstance, halfRule, inp, fun _ => 0, 3⟩
  have h0 : ∀ x, P.start x (0 : Fin 4) = x 0 := fun x =>
    inp.injective.extend_apply x (fun _ => 0) 0
  have hc : ∀ x (i : Fin 4), i ≠ 0 → P.start x i = 0 := fun x i hi =>
    Function.extend_apply' x (fun _ => 0) i (by rintro ⟨k, hk⟩; exact hi hk.symm)
  refine ⟨P, ?_, ?_, ?_, fun x => ⟨?_, fun w hw => ?_⟩⟩
  · change ∀ j : Fin 3, (halfRule j).Reduced
    intro j i
    fin_cases j <;> fin_cases i <;> simp [halfRule, mk]
  · change ∀ j : Fin 3, (halfRule j).d ≠ 0
    intro j h
    fin_cases j
    · simpa [halfRule, mk] using DFunLike.congr_fun h 0
    · simpa [halfRule, mk] using DFunLike.congr_fun h 1
    · simpa [halfRule, mk] using DFunLike.congr_fun h 2
  · change Function.Injective halfRule
    intro j t h
    have h1 := DFunLike.congr_fun (congrArg Rule.d h) 0
    have h2 := DFunLike.congr_fun (congrArg Rule.d h) 1
    fin_cases j <;> fin_cases t <;> simp [halfRule, mk] at h1 h2 ⊢
  · refine not_infinite_of_weight (r := halfRule) (fun s => 3 * s 0 + s 1 + s 2)
      (fun j s hs => ?_) _
    have h0 := hs 0
    have h1 := hs 1
    have h2 := hs 2
    simp only [T_fin hs]
    fin_cases j <;> simp [halfRule, mk] at h0 h1 h2 ⊢ <;> omega
  · have h1 := run_fin (r := halfRule) hw.1
    have h2 := hw.2 (0 : Fin 3)
    have h3 := hw.2 (1 : Fin 3)
    have h4 := hw.2 (2 : Fin 3)
    have e0 := h0 x
    have e1 := hc x 1 (by decide)
    have e2 := hc x 2 (by decide)
    have e3 := hc x 3 (by decide)
    change ¬ (halfRule 0).d ≤ run halfRule w (P.start x) at h2
    change ¬ (halfRule 1).d ≤ run halfRule w (P.start x) at h3
    change ¬ (halfRule 2).d ≤ run halfRule w (P.start x) at h4
    change run halfRule w (P.start x) 3 = x 0 + x 0 / 2
    generalize run halfRule w (P.start x) = e at h1 h2 h3 h4 ⊢
    generalize P.start x = s at h1 e0 e1 e2 e3
    simp only [le_fin, Fin.forall_fin_succ, Fin.sum_univ_three] at h1 h2 h3 h4
    simp [halfRule, mk] at h1 h2 h3 h4
    omega

end D5.S0.Computability.GuardedRules.ScheduleIndependence
