/- GID: D5/S3/Combinatorics/Permutations/SharedScoreCycleBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutations/SharedScoreCycleBound
   mirror-E: none(waiver:symbolic-finite-cycle-bound)
   anchors: [mathlib/module/Mathlib.GroupTheory.Perm.Cycle.Factors]
   utility: none
   digest: Sharp simultaneous success count for two least-maximizer selections with a shared score shift. -/

import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic.Linarith

/-! Simultaneous least-maximizer selections with a common increment. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutations.SharedScoreCycleBound

open Equiv Equiv.Perm

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The selected label maximizes the score and precedes every other maximizer. -/
def Wins (b : I → ℝ) (i : I) : Prop :=
  (∀ k, b k ≤ b i) ∧ ∀ k < i, b k < b i

/-- The nontrivial permutation cycles with support entirely in the given set. -/
def fullCycles (σ : Perm I) (S : Finset I) : Finset (Perm I) :=
  σ.cycleFactorsFinset.filter fun c => c.support ⊆ S

/-- The rows with both prescribed selections under the shared increment. -/
noncomputable def successes (σ : Perm I) (S : Finset I) (b : I → I → ℝ)
    (v : I → ℝ) : Finset I := by
  classical
  exact S.filter fun i => Wins (b i) (σ i) ∧ Wins (fun k => b i k + v k) i

omit [Fintype I] in
private theorem strict_shift_of_wins {b v : I → ℝ} {i j : I} (hij : i ≠ j)
    (before : Wins b j) (after : Wins (fun k => b k + v k) i) : v j < v i := by
  rcases lt_or_gt_of_ne hij with h | h
  · have h₁ := before.2 i h
    have h₂ := after.1 j
    linarith
  · have h₁ := before.1 i
    have h₂ := after.2 j h
    linarith

omit [Fintype I] in
private theorem wins_of_strict_shift {v : I → ℝ} {i j : I} (h : v j < v i) :
    ∃ b : I → ℝ, Wins b j ∧ Wins (fun k => b k + v k) i := by
  let m := (v j - v i) / 2
  have hm : m < 0 := by dsimp [m]; linarith
  have hmv : v j < m + v i := by dsimp [m]; linarith
  have hij : i ≠ j := fun e => (lt_irrefl (v j)) (e ▸ h)
  let b : I → ℝ := fun k =>
    if k = j then 0 else if k = i then m else min (-1) (m + v i - v k - 1)
  have hbj : b j = 0 := by simp [b]
  have hbi : b i = m := by simp [b, hij]
  have before (k : I) (hk : k ≠ j) : b k < b j := by
    by_cases hki : k = i
    · simpa [hki, hbi, hbj] using hm
    · rw [hbj]
      simp only [b, ite_eq_right hk, ite_eq_right hki]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have after (k : I) (hk : k ≠ i) : b k + v k < b i + v i := by
    by_cases hkj : k = j
    · simpa [hkj, hbj, hbi] using hmv
    · rw [hbi]
      simp only [b, ite_eq_right hk, ite_eq_right hkj]
      have hm' := min_le_right (-1 : ℝ) (m + v i - v k - 1)
      linarith
  refine ⟨b, ⟨fun k => ?_, fun k hk => before k (ne_of_lt hk)⟩,
    ⟨fun k => ?_, fun k hk => after k (ne_of_lt hk)⟩⟩
  · rcases eq_or_ne k j with rfl | hk
    · rfl
    · exact (before k hk).le
  · rcases eq_or_ne k i with rfl | hk
    · rfl
    · exact (after k hk).le

private theorem no_full_cycle_of_potential (σ : Perm I) (T : Finset I) (v : I → ℝ)
    (h : ∀ i ∈ T, v (σ i) < v i) : fullCycles σ T = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hcf, hcT⟩ := Finset.mem_filter.mp hc
  have hn := IsCycle.nonempty_support (mem_cycleFactorsFinset_iff.mp hcf).1
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image c.support v hn
  have hc' := isCycleOn_support_of_mem_cycleFactorsFinset hcf
  exact (not_lt_of_ge (hmin (σ i) (hc'.1.1 hi))) (h i (hcT hi))

private theorem potential_of_no_full_cycle (σ : Perm I) (T : Finset I)
    (hm : T ⊆ σ.support) (hn : fullCycles σ T = ∅) :
    ∃ v : I → ℝ, ∀ i ∈ T, v (σ i) < v i := by
  classical
  have hex (i : I) : ∃ n : ℕ, (σ ^ n) i ∉ T := by
    by_cases hi : i ∈ T
    · have hm' := hm hi
      have hc := cycleOf_mem_cycleFactorsFinset_iff.mpr hm'
      have hns : ¬ (σ.cycleOf i).support ⊆ T := by
        intro hsub
        have hc' : σ.cycleOf i ∈ fullCycles σ T := Finset.mem_filter.mpr ⟨hc, hsub⟩
        simp [hn] at hc'
      obtain ⟨j, hj, hjT⟩ := Finset.not_subset.mp hns
      have hsame := (mem_support_cycleOf_iff' (mem_support.mp hm')).mp hj
      obtain ⟨k, _, hk⟩ := hsame.exists_pow_eq_of_mem_support hm'
      exact ⟨k, hk ▸ hjT⟩
    · exact ⟨0, by simpa using hi⟩
  let rank := fun i => Nat.find (hex i)
  have hpos (i : I) (hi : i ∈ T) : 0 < rank i := by
    have hs := Nat.find_spec (hex i)
    by_contra! hz
    have hzero : rank i = 0 := Nat.eq_zero_of_le_zero hz
    change (σ ^ rank i) i ∉ T at hs
    rw [hzero, pow_zero] at hs
    exact hs hi
  refine ⟨fun i => (rank i : ℝ), fun i hi => ?_⟩
  have hr : rank i = rank i - 1 + 1 := by have := hpos i hi; omega
  have ht := Nat.find_spec (hex i)
  change (σ ^ rank i) i ∉ T at ht
  nth_rw 1 [hr] at ht
  rw [pow_succ, mul_apply] at ht
  have hle : rank (σ i) ≤ rank i - 1 := Nat.find_min' _ ht
  change (rank (σ i) : ℝ) < (rank i : ℝ)
  exact_mod_cast (show rank (σ i) < rank i by have := hpos i hi; omega)

private theorem representative_count (σ : Perm I) (S T : Finset I)
    (h : ∀ c ∈ fullCycles σ S, ∃ i ∈ c.support, i ∈ T) :
    ∃ R ⊆ T, R.card = (fullCycles σ S).card ∧
      ∀ c ∈ fullCycles σ S, (c.support ∩ R).Nonempty := by
  classical
  let C := fullCycles σ S
  let pick (c : C) := Classical.choose (h c.val c.property)
  have hp (c : C) : pick c ∈ c.val.support ∧ pick c ∈ T :=
    Classical.choose_spec (h c.val c.property)
  have hinj : Function.Injective pick := by
    intro c d he
    by_contra hn
    have hf (a : C) : a.val ∈ σ.cycleFactorsFinset := (Finset.mem_filter.mp a.property).1
    have hd := σ.cycleFactorsFinset_pairwise_disjoint (hf c) (hf d)
      (fun e => hn (Subtype.ext e))
    exact Finset.disjoint_left.mp hd.disjoint_support (hp c).1 (he ▸ (hp d).1)
  refine ⟨C.attach.image pick, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hi
    exact (hp c).2
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  · intro c hc
    let d : C := ⟨c, hc⟩
    exact ⟨pick d, Finset.mem_inter.mpr ⟨(hp d).1, Finset.mem_image_of_mem _ (by simp)⟩⟩

/-- A prescribed set succeeds exactly when no permutation cycle is intact in it. -/
theorem feasible_iff (σ : Perm I) (T : Finset I) (hm : T ⊆ σ.support) :
    (∃ b : I → I → ℝ, ∃ v : I → ℝ, successes σ T b v = T) ↔
      fullCycles σ T = ∅ := by
  classical
  constructor
  · rintro ⟨b, v, h⟩
    apply no_full_cycle_of_potential σ T v
    intro i hi
    have ⟨_, hbefore, hafter⟩ := Finset.mem_filter.mp (h.symm ▸ hi : i ∈ successes σ T b v)
    exact strict_shift_of_wins (mem_support.mp (hm hi)).symm hbefore hafter
  · intro hn
    obtain ⟨v, hv⟩ := potential_of_no_full_cycle σ T hm hn
    have hrow (i : I) (hi : i ∈ T) := wins_of_strict_shift (hv i hi)
    let b : I → I → ℝ := fun i => if hi : i ∈ T then Classical.choose (hrow i hi) else 0
    refine ⟨b, v, Finset.Subset.antisymm (Finset.filter_subset _ _) ?_⟩
    intro i hi
    refine Finset.mem_filter.mpr ⟨hi, ?_⟩
    simpa only [b, dite_eq_left hi] using (Classical.choose_spec (hrow i hi))

/-- The sharp upper bound is the row count minus one for each intact cycle. -/
theorem sharp_success_bound (σ : Perm I) (S : Finset I) (hm : S ⊆ σ.support) :
    (∀ b : I → I → ℝ, ∀ v : I → ℝ,
      (successes σ S b v).card ≤ S.card - (fullCycles σ S).card) ∧
    ∃ b : I → I → ℝ, ∃ v : I → ℝ,
      (successes σ S b v).card = S.card - (fullCycles σ S).card := by
  classical
  have bound (b : I → I → ℝ) (v : I → ℝ) :
      (successes σ S b v).card ≤ S.card - (fullCycles σ S).card := by
    let T := successes σ S b v
    have hT : T ⊆ S := Finset.filter_subset _ _
    have hpot (i : I) (hi : i ∈ T) : v (σ i) < v i := by
      obtain ⟨_, hbefore, hafter⟩ := Finset.mem_filter.mp hi
      exact strict_shift_of_wins (mem_support.mp (hm (hT hi))).symm hbefore hafter
    have hn := no_full_cycle_of_potential σ T v hpot
    have hhit (c : Perm I) (hc : c ∈ fullCycles σ S) :
        ∃ i ∈ c.support, i ∈ S \ T := by
      obtain ⟨hcf, hcS⟩ := Finset.mem_filter.mp hc
      have hns : ¬ c.support ⊆ T := by
        intro hh
        have hmem : c ∈ fullCycles σ T := Finset.mem_filter.mpr ⟨hcf, hh⟩
        simp [hn] at hmem
      obtain ⟨i, hi, hiT⟩ := Finset.not_subset.mp hns
      exact ⟨i, hi, Finset.mem_sdiff.mpr ⟨hcS hi, hiT⟩⟩
    obtain ⟨R, hR, hcard, _⟩ := representative_count σ S (S \ T) hhit
    have hc := Finset.card_le_card hR
    rw [hcard, Finset.card_sdiff_of_subset hT] at hc
    change T.card ≤ S.card - (fullCycles σ S).card
    have hTS := Finset.card_le_card hT
    omega
  refine ⟨bound, ?_⟩
  have hmember (c : Perm I) (hc : c ∈ fullCycles σ S) : ∃ i ∈ c.support, i ∈ S := by
    obtain ⟨hcf, hcS⟩ := Finset.mem_filter.mp hc
    obtain ⟨i, hi⟩ := IsCycle.nonempty_support (mem_cycleFactorsFinset_iff.mp hcf).1
    exact ⟨i, hi, hcS hi⟩
  obtain ⟨R, hR, hcard, hhit⟩ := representative_count σ S S hmember
  let T := S \ R
  have hT : T ⊆ S := Finset.sdiff_subset
  have hn : fullCycles σ T = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨hcf, hcT⟩ := Finset.mem_filter.mp hc
    have hcS : c ∈ fullCycles σ S := Finset.mem_filter.mpr ⟨hcf, hcT.trans hT⟩
    obtain ⟨i, hi⟩ := hhit c hcS
    obtain ⟨hic, hiR⟩ := Finset.mem_inter.mp hi
    exact (Finset.mem_sdiff.mp (hcT hic)).2 hiR
  obtain ⟨b, v, hbv⟩ := (feasible_iff σ T (hT.trans hm)).mpr hn
  have ht : T ⊆ successes σ S b v := by
    intro i hi
    have hrow := (Finset.mem_filter.mp (hbv.symm ▸ hi : i ∈ successes σ T b v)).2
    exact Finset.mem_filter.mpr ⟨hT hi, hrow⟩
  refine ⟨b, v, le_antisymm (bound b v) ?_⟩
  have hle := Finset.card_le_card ht
  rwa [show T.card = S.card - (fullCycles σ S).card by
    rw [Finset.card_sdiff_of_subset hR, hcard]] at hle

end D5.S3.Combinatorics.Permutations.SharedScoreCycleBound
