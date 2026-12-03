/- GID: D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarKernel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Steiner/LinWeightedStarKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A strictly increasing palette with at most twice the number of leaves minus two identifies signed mixtures from the first-pair sum and ordered tail. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The finite observation law for weighted stars

The `r + 2` labelled leaves are ordered by a uniform permutation. A type is
the nondecreasing tuple of palette indices. The observation keeps the sum of
the first two lengths and the ordered remaining lengths. The separation argument uses the maximal base-three score of a type
on which two input masses differ.

The length-sequence experiment is from Fangyuan Lin, *What Random Subtree
Lengths Reveal About a Tree*, arXiv:2612.02091v1, §§1.1 and 6.1(4).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace LinWeightedStar

/-- An unordered multiset of palette indices, represented by its sorted tuple. -/
abbrev Profile (n m : ℕ) := {c : Fin n → Fin m // Monotone c}

/-- Sort any labelled tuple into its canonical profile. -/
def sortProfile {n m : ℕ} (c : Fin n → Fin m) : Profile n m :=
  ⟨c ∘ Tuple.sort c, Tuple.monotone_sort c⟩

/-- A pair sum together with the ordered remaining pendant lengths. -/
abbrev Reading (r : ℕ) := ℝ × (Fin r → ℝ)

/-- A uniform ordering of the `r + 2` leaves produces this reading. -/
def read {r m : ℕ} (palette : Fin m → ℝ) (c : Fin (r + 2) → Fin m)
    (σ : Equiv.Perm (Fin (r + 2))) : Reading r :=
  (palette (c (σ 0)) + palette (c (σ 1)), fun i => palette (c (σ i.succ.succ)))

/-- Mass of an output when the finite input is sampled uniformly. -/
noncomputable def uniformMass {α β : Type*} [Fintype α] (f : α → β) (z : β) : ℝ := by
  classical
  exact (∑ x, if f x = z then 1 else 0) / Fintype.card α

/-- The mass of a single reading under uniform ordering of the distinct leaves. -/
noncomputable def kernel {r m : ℕ} (palette : Fin m → ℝ) (c : Fin (r + 2) → Fin m)
    (z : Reading r) : ℝ :=
  uniformMass (read palette c) z

/-- Output masses of a mixture. The definition also acts on signed input masses. -/
noncomputable def law {r m : ℕ} (palette : Fin m → ℝ) (μ : Profile (r + 2) m → ℝ)
    (z : Reading r) : ℝ :=
  ∑ c, μ c * kernel palette c.1 z

/-- A finite probability mass on the profile space. -/
def IsProbability {n m : ℕ} (μ : Profile n m → ℝ) : Prop :=
  (∀ c, 0 ≤ μ c) ∧ ∑ c, μ c = 1

/-- An output attained by a uniform finite sample has positive mass. -/
theorem uniformMass_pos {α β : Type*} [Fintype α] (f : α → β)
    (x : α) : 0 < uniformMass f (f x) := by
  classical
  let : Nonempty α := ⟨x⟩
  unfold uniformMass
  apply div_pos _ (by exact_mod_cast Fintype.card_pos)
  have h := Finset.single_le_sum
    (f := fun y : α => if f y = f x then (1 : ℝ) else 0)
    (s := Finset.univ) (fun y _ => by split <;> norm_num) (Finset.mem_univ x)
  rw [ite_eq_left rfl] at h
  exact lt_of_lt_of_le zero_lt_one h

private def score {n m : ℕ} (c : Fin n → Fin m) : ℕ :=
  ∑ i, 3 ^ (c i).val

private theorem score_perm {n m : ℕ} (c : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) :
    score (c ∘ σ) = score c :=
  Equiv.sum_comp σ (fun i => 3 ^ (c i).val)

private theorem close_pair {r m : ℕ} (bound : m ≤ 2 * (r + 2) - 2)
    (c : Profile (r + 2) m) :
    ∃ a b : Fin (r + 2), a ≠ b ∧ c.1 a ≤ c.1 b ∧ (c.1 b).val ≤ (c.1 a).val + 1 := by
  by_contra! h
  have gap (i : Fin (r + 1)) : (c.1 i.castSucc).val + 2 ≤ (c.1 i.succ).val := by
    have hlt : i.castSucc < i.succ := by simp [Fin.lt_def]
    have := h i.castSucc i.succ hlt.ne (c.2 hlt.le)
    omega
  have lower (i : Fin (r + 2)) : 2 * i.val ≤ (c.1 i).val := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have := gap i
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      omega
  have := lower (Fin.last (r + 1))
  have := (c.1 (Fin.last (r + 1))).isLt
  simp only [Fin.val_last] at *
  omega

/-- Realize any ordered pair of distinct leaf labels in the first two slots. -/
private theorem first_two {r : ℕ} (a b : Fin (r + 2)) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin (r + 2)), σ 0 = a ∧ σ 1 = b := by
  let σ := Equiv.swap 0 a
  let k := σ.symm b
  have hk : k ≠ 0 := by
    intro h
    apply hab
    rw [← Equiv.swap_apply_left 0 a, ← σ.apply_symm_apply b]
    exact congrArg σ h.symm
  have h01 : (0 : Fin (r + 2)) ≠ 1 := by simp
  refine ⟨σ * Equiv.swap 1 k, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 hk.symm]
    exact Equiv.swap_apply_left 0 a
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact σ.apply_symm_apply b

private theorem pair_eq_of_close {m : ℕ} {palette : Fin m → ℝ}
    (hpal : StrictMono palette) {i j x y : Fin m}
    (hclose : j.val ≤ i.val + 1) (hxy : x ≤ y) (hy : y ≤ j)
    (hsum : palette x + palette y = palette i + palette j) :
    x = i ∧ y = j := by
  have hyj : y = j := by
    by_contra hne
    have hyj : y < j := lt_of_le_of_ne hy hne
    have hyi : y ≤ i := by omega
    have hx := hpal.monotone (hxy.trans hyi)
    have hy' := hpal hyj
    linarith
  subst y
  exact ⟨hpal.injective (by linarith), rfl⟩

private theorem sorted_eq_of_perm {n m : ℕ} {c d : Profile n m}
    (h : (List.ofFn c.1).Perm (List.ofFn d.1)) : c = d := by
  apply Subtype.ext
  apply List.ofFn_injective
  exact List.Perm.eq_of_pairwise'
    (List.pairwise_ofFn.mpr fun _ _ hij => c.2 hij.le)
    (List.pairwise_ofFn.mpr fun _ _ hij => d.2 hij.le) h

/-- Relabelling the leaves before sorting preserves the canonical profile. -/
theorem sortProfile_comp_perm {n m : ℕ} (c : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) :
    sortProfile (c ∘ σ) = sortProfile c := by
  apply sorted_eq_of_perm
  exact ((Tuple.sort (c ∘ σ)).ofFn_comp_perm (c ∘ σ)).trans
    ((σ.ofFn_comp_perm c).trans ((Tuple.sort c).ofFn_comp_perm c).symm)

private theorem score_decompose {r m : ℕ} (c : Fin (r + 2) → Fin m)
    (σ : Equiv.Perm (Fin (r + 2))) :
    score c = 3 ^ (c (σ 0)).val + (3 ^ (c (σ 1)).val +
      ∑ l : Fin r, 3 ^ (c (σ l.succ.succ)).val) := by
  rw [← score_perm c σ]
  simp only [score, Fin.sum_univ_succ, Function.comp_apply, Fin.succ_zero_eq_one]

private theorem profile_eq_of_pair_tail {r m : ℕ} {c d : Profile (r + 2) m}
    {σ τ : Equiv.Perm (Fin (r + 2))}
    (hp : (d.1 (τ 0) = c.1 (σ 0) ∧ d.1 (τ 1) = c.1 (σ 1)) ∨
          (d.1 (τ 0) = c.1 (σ 1) ∧ d.1 (τ 1) = c.1 (σ 0)))
    (ht : ∀ l : Fin r, d.1 (τ l.succ.succ) = c.1 (σ l.succ.succ)) : d = c := by
  apply sorted_eq_of_perm
  refine (τ.ofFn_comp_perm d.1).symm.trans (List.Perm.trans ?_ (σ.ofFn_comp_perm c.1))
  have htail : (fun l : Fin r => d.1 (τ l.succ.succ)) =
      (fun l : Fin r => c.1 (σ l.succ.succ)) := funext ht
  simp only [List.ofFn_succ (n := r + 1), List.ofFn_succ (n := r), Function.comp_apply,
    Fin.succ_zero_eq_one, htail]
  rcases hp with h | h
  · rw [h.1, h.2]
  · rw [h.1, h.2]
    exact List.Perm.swap ..

private theorem higher_score {r m : ℕ} {palette : Fin m → ℝ}
    (hpal : StrictMono palette) {c d : Profile (r + 2) m}
    {σ τ : Equiv.Perm (Fin (r + 2))}
    (hij : c.1 (σ 0) ≤ c.1 (σ 1))
    (hclose : (c.1 (σ 1)).val ≤ (c.1 (σ 0)).val + 1)
    (hz : read palette d.1 τ = read palette c.1 σ) (hne : d ≠ c) :
    score c.1 < score d.1 := by
  have hsum := congrArg Prod.fst hz
  change palette (d.1 (τ 0)) + palette (d.1 (τ 1)) =
    palette (c.1 (σ 0)) + palette (c.1 (σ 1)) at hsum
  have ht (l : Fin r) : d.1 (τ l.succ.succ) = c.1 (σ l.succ.succ) :=
    hpal.injective (congrFun (congrArg Prod.snd hz) l)
  have hmax : c.1 (σ 1) < max (d.1 (τ 0)) (d.1 (τ 1)) := by
    by_contra! hle
    apply hne
    rcases le_total (d.1 (τ 0)) (d.1 (τ 1)) with hxy | hyx
    · rw [max_eq_right hxy] at hle
      exact profile_eq_of_pair_tail (.inl (pair_eq_of_close hpal hclose hxy hle hsum)) ht
    · rw [max_eq_left hyx] at hle
      rw [add_comm (palette (d.1 (τ 0)))] at hsum
      have h := pair_eq_of_close hpal hclose hyx hle hsum
      exact profile_eq_of_pair_tail (.inr ⟨h.2, h.1⟩) ht
  have hp : 3 ^ (c.1 (σ 0)).val ≤ 3 ^ (c.1 (σ 1)).val :=
    Nat.pow_le_pow_right (by decide) hij
  have hlarge : 3 ^ ((c.1 (σ 1)).val + 1) ≤
      3 ^ (d.1 (τ 0)).val + 3 ^ (d.1 (τ 1)).val := by
    rcases le_total (d.1 (τ 0)) (d.1 (τ 1)) with hxy | hyx
    · rw [max_eq_right hxy] at hmax
      exact (Nat.pow_le_pow_right (by decide) hmax).trans (Nat.le_add_left ..)
    · rw [max_eq_left hyx] at hmax
      exact (Nat.pow_le_pow_right (by decide) hmax).trans (Nat.le_add_right ..)
  have hpos : 0 < 3 ^ (c.1 (σ 1)).val := by positivity
  rw [Nat.pow_succ] at hlarge
  rw [score_decompose c.1 σ, score_decompose d.1 τ]
  simp only [ht]
  omega

/-- Every strictly increasing palette of size at most `2*n - 2` separates all
signed finite masses on the star profiles with `n = r + 2` leaves. -/
theorem law_injective {r m : ℕ} {palette : Fin m → ℝ} (hpal : StrictMono palette)
    (bound : m ≤ 2 * (r + 2) - 2) : Function.Injective (law (r := r) palette) := by
  classical
  intro μ ν heq
  let support := Finset.univ.filter fun c => μ c - ν c ≠ 0
  by_contra hne
  have hnonempty : support.Nonempty := by
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hne
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr hc⟩⟩
  obtain ⟨c, hc, hmax⟩ := support.exists_max_image (fun c => score c.1) hnonempty
  obtain ⟨a, b, hab, hle, hclose⟩ := close_pair bound c
  obtain ⟨σ, hσ₀, hσ₁⟩ := first_two a b hab
  let z := read palette c.1 σ
  have hsum : ∑ d, (μ d - ν d) * kernel palette d.1 z = 0 := by
    have hz := congrFun heq z
    unfold law at hz
    simp_rw [sub_mul, Finset.sum_sub_distrib, hz, sub_self]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _) (fun d _ hdc => ?_)] at hsum
  · exact (mul_ne_zero (Finset.mem_filter.mp hc).2 (uniformMass_pos (read palette c.1) σ).ne') hsum
  by_cases hd : d ∈ support
  · have hzero (τ : Equiv.Perm (Fin (r + 2))) : read palette d.1 τ ≠ z := by
      intro hz
      apply (not_lt_of_ge (hmax d hd))
      apply higher_score hpal _ _ hz hdc
      · simpa only [hσ₀, hσ₁] using hle
      · simpa only [hσ₀, hσ₁] using hclose
    simp [kernel, uniformMass, hzero]
  · have : μ d - ν d = 0 := by simpa [support] using hd
    rw [this, zero_mul]

end LinWeightedStar
