/- GID: D5/S3/Quantum/SpinChains/FerydouniNachtergaele/InsertionEstimate
   generality: I
   mirror-B: D5/B/S3/Quantum/SpinChains/FerydouniNachtergaele/InsertionEstimate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform triplet-form error under singlet insertion. -/

import D5.S3.Quantum.SpinChains.FerydouniNachtergaele.SingletInsertion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

section

open scoped BigOperators
open Finset

namespace FN27269
noncomputable section

private def marker (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

private theorem marker_nonneg (p : Prop) [Decidable p] : 0 ≤ marker p := by
  unfold marker
  split <;> norm_num

/-- Local budgets for the normalized diagonal, adjacent, and distance-two cup blocks. -/
def blockBudget {m : ℕ} (i j : Fin m) : ℝ :=
    (2/3) * marker (i = j)
      + (14/3) * (marker (i.val+1=j.val) + marker (j.val+1=i.val))
      + (marker (i.val+2=j.val) + marker (j.val+2=i.val))

theorem blockBudget_diag (i : Fin m) : blockBudget i i = 2/3 := by
  have h₁ : i.val+1 ≠ i.val := by omega
  have h₂ : i.val+2 ≠ i.val := by omega
  norm_num [blockBudget, marker, h₁, h₂]

theorem blockBudget_adjacent (i j : Fin m) (h : i.val+1=j.val ∨ j.val+1=i.val) :
    blockBudget i j = 14/3 := by
  have hne : i ≠ j := by intro he; subst j; omega
  have h₂ : i.val+2 ≠ j.val := by omega
  have h₂' : j.val+2 ≠ i.val := by omega
  rcases h with h | h
  · have h₁' : j.val+1 ≠ i.val := by omega
    norm_num [blockBudget, marker, hne, h, h₁', h₂, h₂']
  · have h₁ : i.val+1 ≠ j.val := by omega
    norm_num [blockBudget, marker, hne, h, h₁, h₂, h₂']

theorem blockBudget_distance_two (i j : Fin m) (h : i.val+2=j.val ∨ j.val+2=i.val) :
    blockBudget i j = 1 := by
  have hne : i ≠ j := by intro he; subst j; omega
  have h₁ : i.val+1 ≠ j.val := by omega
  have h₁' : j.val+1 ≠ i.val := by omega
  rcases h with h | h
  · have h₂' : j.val+2 ≠ i.val := by omega
    norm_num [blockBudget, marker, hne, h, h₁, h₁', h₂']
  · have h₂ : i.val+2 ≠ j.val := by omega
    norm_num [blockBudget, marker, hne, h, h₁, h₁', h₂]

theorem blockBudget_nonneg (i j : Fin m) : 0 ≤ blockBudget i j := by
  unfold blockBudget
  have := marker_nonneg (i = j)
  have := marker_nonneg (i.val+1=j.val)
  have := marker_nonneg (j.val+1=i.val)
  have := marker_nonneg (i.val+2=j.val)
  have := marker_nonneg (j.val+2=i.val)
  positivity

theorem blockBudget_symm (i j : Fin m) : blockBudget i j = blockBudget j i := by
  have h : marker (i = j) = marker (j = i) := by
    by_cases h : i = j
    · subst j; rfl
    · simp [marker, h, Ne.symm h]
  unfold blockBudget
  rw [h]
  ring

private theorem marker_sum_le {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (h : ∀ i j, p i → p j → i = j) : (∑ j, marker (p j)) ≤ 1 := by
  by_cases ht : ∃ j, p j
  · obtain ⟨j, hj⟩ := ht
    rw [Finset.sum_eq_single j]
    · simp [marker, hj]
    · intro k _ hk
      have hn : ¬p k := fun hp => hk (h k j hp hj)
      simp [marker, hn]
    · simp
  · push Not at ht
    simp [marker, ht]

theorem blockBudget_row (i : Fin m) : (∑ j, blockBudget i j) ≤ 12 := by
  have h0 := marker_sum_le (fun j : Fin m => i = j) (by intros; aesop)
  have h1 := marker_sum_le (fun j : Fin m => i.val+1=j.val)
    (fun j k hj hk => Fin.ext (by omega))
  have h2 := marker_sum_le (fun j : Fin m => j.val+1=i.val)
    (fun j k hj hk => Fin.ext (by omega))
  have h3 := marker_sum_le (fun j : Fin m => i.val+2=j.val)
    (fun j k hj hk => Fin.ext (by omega))
  have h4 := marker_sum_le (fun j : Fin m => j.val+2=i.val)
    (fun j k hj hk => Fin.ext (by omega))
  simpa only [blockBudget, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] using
    (show (2/3 : ℝ) * (∑ j, marker (i=j)) +
      ((14/3 : ℝ) * (∑ j : Fin m, marker (i.val+1=j.val)) +
       (14/3 : ℝ) * (∑ j : Fin m, marker (j.val+1=i.val))) +
      ((∑ j : Fin m, marker (i.val+2=j.val)) +
       (∑ j : Fin m, marker (j.val+2=i.val))) ≤ 12 by linarith)

private theorem weight_product_le (a b : ℝ) : |a*b| ≤ (a^2+b^2)/2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]

/-- Summing real quadratic-form block errors with the three local bounds loses at most
twelve times the squared coefficient norm. -/
theorem band_deviation_le (d : Fin m → ℝ) (error : Fin m → Fin m → ℝ)
    {e : ℝ} (he : 0 ≤ e) (h : ∀ i j, |error i j| ≤ blockBudget i j * e) :
    |∑ i, ∑ j, (d i * d j) * error i j| ≤ 12 * (∑ i, d i ^ 2) * e := by
  let p (i j : Fin m) := blockBudget i j * d i ^ 2
  have hs : (∑ i : Fin m, ∑ j : Fin m, p j i) = ∑ i : Fin m, ∑ j : Fin m, p i j :=
    Finset.sum_comm
  have hrow : (∑ i : Fin m, ∑ j : Fin m, p i j) ≤ 12 * (∑ i, d i ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [p, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (blockBudget_row i) (sq_nonneg _)
  have hterm (i j : Fin m) :
      |(d i * d j) * error i j| ≤ ((p i j + p j i) / 2) * e := by
    rw [abs_mul]
    calc
      _ ≤ |d i * d j| * (blockBudget i j * e) :=
        mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)
      _ ≤ ((d i ^ 2 + d j ^ 2) / 2) * (blockBudget i j * e) :=
        mul_le_mul_of_nonneg_right (weight_product_le _ _)
          (mul_nonneg (blockBudget_nonneg _ _) he)
      _ = _ := by dsimp [p]; rw [blockBudget_symm j i]; ring
  calc
    _ ≤ ∑ i, ∑ j, |(d i * d j) * error i j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, ((p i j + p j i) / 2) * e := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (∑ i, ∑ j, p i j) * e := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hrow he

theorem band_deviation_normalized_le (d : Fin m → ℝ) (error : Fin m → Fin m → ℝ)
    {γ e : ℝ} (hγ : 1/3 ≤ γ) (he : 0 ≤ e)
    (h : ∀ i j, |error i j| ≤ blockBudget i j * e) :
    |(∑ i, ∑ j, (d i * d j) * error i j) / (γ * ∑ i, d i^2)| ≤ 36 * e := by
  let s := ∑ i, d i^2
  have hS : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hzero : s = 0
  · simp [show (∑ i, d i^2) = 0 from hzero, mul_nonneg (by norm_num : (0:ℝ) ≤ 36) he]
  · have hpos : 0 < γ*s := mul_pos (by linarith) (lt_of_le_of_ne hS (Ne.symm hzero))
    change |(∑ i, ∑ j, (d i * d j) * error i j) / (γ*s)| ≤ 36*e
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    refine (band_deviation_le d error he h).trans ?_
    change 12*s*e ≤ 36*e*(γ*s)
    nlinarith [mul_nonneg (show 0 ≤ γ - 1/3 by linarith) (mul_nonneg hS he)]

end
end FN27269

end

section

open scoped BigOperators ComplexConjugate InnerProductSpace
open Finset

namespace FN27269
noncomputable section

abbrev Hilbert (n : ℕ) := EuclideanSpace ℂ (Word n)

def l2 (v : State n) : ℝ := ‖(WithLp.toLp 2 v : Hilbert n)‖

theorem pairing_inner (u v : State n) :
    pairing u v = ⟪(WithLp.toLp 2 u : Hilbert n), WithLp.toLp 2 v⟫_ℂ := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [pairing, dotProduct, Pi.star_apply, starRingEnd_apply, mul_comm]

theorem l2_sq (u : State n) : l2 u ^ 2 = (pairing u u).re := by
  rw [pairing_inner]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) _

private theorem pair_bound (u v : State n) : ‖pairing u v‖ ≤ l2 u * l2 v := by
  rw [pairing_inner]
  exact norm_inner_le_norm _ _

theorem pair_scale (a : ℂ) (u v : State n) :
    pairing u (a • v) = a * pairing u v := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]

theorem pair_add (u v w : State n) :
    pairing u (v + w) = pairing u v + pairing u w := by
  simp only [pairing, Pi.add_apply, mul_add, sum_add_distrib]

theorem pair_sub (u v w : State n) :
    pairing u (v - w) = pairing u v - pairing u w := by
  simp only [pairing, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem pair_sum {α : Type*} (s : Finset α) (u : State n) (v : α → State n) :
    pairing u (∑ j ∈ s, v j) = ∑ j ∈ s, pairing u (v j) := by
  simp only [pairing, Finset.sum_apply, mul_sum]
  exact sum_comm

theorem pair_flip (u v : State n) :
    pairing u v = conj (pairing v u) := by
  rw [pairing_inner, pairing_inner, inner_conj_symm]

private theorem l2_swap (i : Fin (n+1)) (v : State (n+2)) : l2 (swap i v) = l2 v := by
  have h : swap i (swap i v) = v := by
    funext w
    simp [swap, swapWord_involutive]
  have hs : l2 (swap i v)^2 = l2 v^2 := by
    rw [l2_sq, l2_sq, pairing_swap, h]
  nlinarith [show 0 ≤ l2 (swap i v) from norm_nonneg _, show 0 ≤ l2 v from norm_nonneg _]

private theorem l2_triplet_le (i : Fin (n+1)) (v : State (n+2)) : l2 (triplet i v) ≤ l2 v := by
  change ‖(WithLp.toLp 2 ((1 / 2 : ℂ) • (v - swap i v)) : Hilbert (n+2))‖ ≤ l2 v
  rw [WithLp.toLp_smul, norm_smul, WithLp.toLp_sub]
  have h := norm_sub_le (WithLp.toLp 2 v : Hilbert (n+2)) (WithLp.toLp 2 (swap i v))
  change ‖(WithLp.toLp 2 v : Hilbert (n+2)) - WithLp.toLp 2 (swap i v)‖ ≤ l2 v + l2 (swap i v) at h
  rw [l2_swap] at h
  norm_num [Complex.norm_div]
  linarith

private theorem local_bound (i : Fin (n+1)) (u v : State (n+2)) :
    ‖pairing u (triplet i v)‖ ≤ l2 u * l2 v :=
  (pair_bound _ _).trans (mul_le_mul_of_nonneg_left (l2_triplet_le i v) (norm_nonneg _))

private theorem pair_insert_norm (i j : Fin (n+1)) (u v : State n) :
    l2 (insert i u) * l2 (insert j v) = 3 * (l2 u * l2 v) := by
  have h (k : Fin (n+1)) (w : State n) : l2 (insert k w)^2 = 3 * l2 w^2 := by
    rw [l2_sq, l2_sq, pairing_insert, cap_insert_same, pair_scale]
    simp
  have hs (k : Fin (n+1)) (w : State n) : l2 (insert k w) = Real.sqrt 3 * l2 w := by
    have he := h k w
    have hh : (Real.sqrt 3 * l2 w)^2 = 3 * l2 w^2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      (he.trans hh.symm)
  rw [hs, hs]
  calc
    _ = (Real.sqrt 3)^2 * (l2 u * l2 v) := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num)]

private theorem inserted_local_bound (i j k : Fin (n+1)) (u v : State n) :
    ‖pairing (insert i u) (triplet k (insert j v))‖ ≤ 3 * (l2 u * l2 v) :=
  (local_bound _ _ _).trans_eq (pair_insert_norm _ _ _ _)

private theorem gram_near (i j : Fin (n+1)) (v : State n)
    (h : i.val+1 = j.val ∨ j.val+1 = i.val) : cap i (insert j v) = v := by
  cases n with
  | zero => have := i.isLt; have := j.isLt; omega
  | succ n =>
    rcases h with h | h
    · let a : Fin (n+1) := ⟨i.val, by have := j.isLt; omega⟩
      have hi : a.castSucc = i := Fin.ext rfl
      have hj : a.succ = j := Fin.ext h
      rw [← hi, ← hj, cap_insert_next]
    · let a : Fin (n+1) := ⟨j.val, by have := i.isLt; omega⟩
      have hi : a.succ = i := Fin.ext h
      have hj : a.castSucc = j := Fin.ext rfl
      rw [← hi, ← hj, cap_insert_prev]

private theorem diag_touch (i k : Fin (n+1)) (u v : State n)
    (h : i.val+1 = k.val ∨ k.val+1 = i.val) :
    pairing (insert i u) (triplet k (insert i v)) = pairing u v := by
  cases n with
  | zero => have := i.isLt; have := k.isLt; omega
  | succ n =>
    rcases h with h | h
    · let a : Fin (n+1) := ⟨i.val, by have := k.isLt; omega⟩
      have hi : a.castSucc = i := Fin.ext rfl
      have hk : a.succ = k := Fin.ext h
      rw [← hi, ← hk, triplet_insertion_diag_next]
    · let a : Fin (n+1) := ⟨k.val, by have := i.isLt; omega⟩
      have hi : a.succ = i := Fin.ext h
      have hk : a.castSucc = k := Fin.ext rfl
      rw [← hi, ← hk, triplet_insertion_diag_prev]

/-- Triplet sum on a chain, with the vacuum and single site included. -/
def tripletSum : (n : ℕ) → State n → State n
  | 0, _ => 0
  | 1, _ => 0
  | n+2, v => ∑ k : Fin (n+1), triplet k v

private def bond : (n : ℕ) → Fin (n-1) → State n → State n
  | 0, k, _ => k.elim0
  | 1, k, _ => k.elim0
  | _n+2, k, v => triplet k v

private theorem sum_bond (v : State n) :
    tripletSum n v = ∑ k : Fin (n-1), bond n k v := by
  cases n with
  | zero => simp [tripletSum]
  | succ n =>
    cases n with
    | zero => simp [tripletSum]
    | succ n => rfl

private theorem bond_bound (k : Fin (n-1)) (u v : State n) :
    ‖pairing u (bond n k v)‖ ≤ l2 u * l2 v := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    cases n with
    | zero => exact k.elim0
    | succ n => exact local_bound k u v

private def beforeBond (k : Fin (n-1)) : Fin (n+1) :=
  ⟨k.val, by have := k.isLt; omega⟩

private def afterBond (k : Fin (n-1)) : Fin (n+1) :=
  ⟨k.val+2, by have := k.isLt; omega⟩

private theorem move_before (i : Fin (n+1)) (k : Fin (n-1)) (v : State n)
    (h : k.val+2 ≤ i.val) :
    triplet (beforeBond k) (insert i v) = insert i (bond n k v) := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    cases n with
    | zero => exact k.elim0
    | succ n => exact triplet_before_insert i k v h

private theorem move_after (i : Fin (n+1)) (k : Fin (n-1)) (v : State n)
    (h : i.val ≤ k.val) :
    triplet (afterBond k) (insert i v) = insert i (bond n k v) := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    cases n with
    | zero => exact k.elim0
    | succ n => exact triplet_after_insert i k v h

/- The residual windows are indexed in the long and the shortened chain, respectively. -/
private def physicalCore (n lo hi : ℕ) : Finset (Fin (n+1)) :=
  univ.filter fun k => lo ≤ k.val+1 ∧ k.val ≤ hi+1

private def shortCore (n lo hi : ℕ) : Finset (Fin (n-1)) :=
  univ.filter fun k => lo ≤ k.val+1 ∧ k.val < hi

private theorem left_bond_sum (f : Fin (n+1) → ℂ) (g : Fin (n-1) → ℂ) (lo : Fin (n+1))
    (h : ∀ k, k.val+2 ≤ lo.val → f (beforeBond k) = g k) :
    (∑ k ∈ univ.filter (fun k : Fin (n+1) => k.val+2 ≤ lo.val), f k) =
      ∑ k ∈ univ.filter (fun k : Fin (n-1) => k.val+2 ≤ lo.val), g k := by
  symm
  refine Finset.sum_bij (fun k _ => beforeBond k) ?_ ?_ ?_ ?_
  · intro k hk
    simpa [beforeBond] using hk
  · intro a _ b _ he
    have hab : a.val = b.val := congrArg (fun k : Fin (n+1) => k.val) he
    exact Fin.ext hab
  · intro k hk
    have hk' : k.val+2 ≤ lo.val := (mem_filter.mp hk).2
    let a : Fin (n-1) := ⟨k.val, by have := lo.isLt; omega⟩
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, hk'⟩, Fin.ext rfl⟩
  · intro k hk
    exact (h k (mem_filter.mp hk).2).symm

private theorem right_bond_sum (f : Fin (n+1) → ℂ) (g : Fin (n-1) → ℂ) (hi : Fin (n+1))
    (h : ∀ k, hi.val ≤ k.val → f (afterBond k) = g k) :
    (∑ k ∈ univ.filter (fun k : Fin (n+1) => hi.val+2 ≤ k.val), f k) =
      ∑ k ∈ univ.filter (fun k : Fin (n-1) => hi.val ≤ k.val), g k := by
  symm
  refine Finset.sum_bij (fun k _ => afterBond k) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _, by change hi.val+2 ≤ k.val+2; omega⟩
  · intro a _ b _ he
    have hab : a.val+2 = b.val+2 := congrArg Fin.val he
    exact Fin.ext (by omega)
  · intro k hk
    have hk' : hi.val+2 ≤ k.val := (mem_filter.mp hk).2
    let a : Fin (n-1) := ⟨k.val-2, by have := k.isLt; omega⟩
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, by change hi.val ≤ k.val-2; omega⟩,
      Fin.ext (by change k.val-2+2 = k.val; omega)⟩
  · intro k hk
    exact (h k (mem_filter.mp hk).2).symm

private theorem physical_split (f : Fin (n+1) → ℂ) (lo hi : ℕ) (hle : lo ≤ hi) :
    ∑ k, f k =
      (∑ k ∈ univ.filter (fun k : Fin (n+1) => k.val+2 ≤ lo), f k) +
      (∑ k ∈ univ.filter (fun k : Fin (n+1) => hi+2 ≤ k.val), f k) +
      ∑ k ∈ physicalCore n lo hi, f k := by
  simp only [physicalCore, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | simp

private theorem short_split (f : Fin (n-1) → ℂ) (lo hi : ℕ) (hle : lo ≤ hi) :
    ∑ k, f k =
      (∑ k ∈ univ.filter (fun k : Fin (n-1) => k.val+2 ≤ lo), f k) +
      (∑ k ∈ univ.filter (fun k : Fin (n-1) => hi ≤ k.val), f k) +
      ∑ k ∈ shortCore n lo hi, f k := by
  simp only [shortCore, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | simp

private theorem cancel_bulk (i j lo hi : Fin (n+1)) (u v : State n)
    (hlo : lo.val ≤ i.val ∧ lo.val ≤ j.val) (hhi : i.val ≤ hi.val ∧ j.val ≤ hi.val)
    (a : ℂ) (hcap : ∀ w, cap i (insert j w) = a • w) :
    pairing (insert i u) (tripletSum (n+2) (insert j v)) - a * pairing u (tripletSum n v) =
      (∑ k ∈ physicalCore n lo.val hi.val, pairing (insert i u) (triplet k (insert j v))) -
      ∑ k ∈ shortCore n lo.val hi.val, a * pairing u (bond n k v) := by
  change pairing (insert i u) (∑ k, triplet k (insert j v)) - _ = _
  rw [pair_sum, sum_bond, pair_sum, mul_sum]
  rw [physical_split _ _ _ (hlo.1.trans hhi.1), short_split _ _ _ (hlo.1.trans hhi.1)]
  rw [left_bond_sum _ _ lo (fun k hk => by
    rw [move_before j k v (hk.trans hlo.2), pairing_insert, hcap, pair_scale])]
  rw [right_bond_sum _ _ hi (fun k hk => by
    rw [move_after j k v (hhi.2.trans hk), pairing_insert, hcap, pair_scale])]
  ring

private theorem physical_card (lo hi : ℕ) :
    (physicalCore n lo hi).card ≤ hi+3-lo := by
  rw [← card_range (hi+3-lo)]
  apply card_le_card_of_injOn (fun k : Fin (n+1) => k.val+1-lo)
  · intro k hk
    have h := (mem_filter.mp (show k ∈ physicalCore n lo hi from hk)).2
    exact mem_range.mpr (by dsimp; omega)
  · intro a ha b hb he
    have h₁ := (mem_filter.mp (show a ∈ physicalCore n lo hi from ha)).2
    have h₂ := (mem_filter.mp (show b ∈ physicalCore n lo hi from hb)).2
    exact Fin.ext (by change a.val+1-lo = b.val+1-lo at he; omega)

private theorem short_card (lo hi : ℕ) :
    (shortCore n lo hi).card ≤ hi+1-lo := by
  rw [← card_range (hi+1-lo)]
  apply card_le_card_of_injOn (fun k : Fin (n-1) => k.val+1-lo)
  · intro k hk
    have h := (mem_filter.mp (show k ∈ shortCore n lo hi from hk)).2
    exact mem_range.mpr (by dsimp; omega)
  · intro a ha b hb he
    have h₁ := (mem_filter.mp (show a ∈ shortCore n lo hi from ha)).2
    have h₂ := (mem_filter.mp (show b ∈ shortCore n lo hi from hb)).2
    exact Fin.ext (by change a.val+1-lo = b.val+1-lo at he; omega)

private theorem sum_norm_bound {α : Type*} (s : Finset α) (f : α → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (b : ℕ) (hb : s.card ≤ b) (h : ∀ k ∈ s, ‖f k‖ ≤ C) :
    ‖∑ k ∈ s, f k‖ ≤ (b : ℝ) * C := by
  calc
    _ ≤ ∑ k ∈ s, C := (norm_sum_le _ _).trans (sum_le_sum h)
    _ = (s.card : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hC

/-- The defect uses unnormalized cups. Dividing it by three gives the normalized overlap. -/
def tripletDefect (i j : Fin (n+1)) (u v : State n) : ℂ :=
  pairing (insert i u) (tripletSum (n+2) (insert j v)) -
    pathGram i j * pairing u (tripletSum n v)

theorem triplet_defect_adjacent (i j : Fin (n+1)) (u v : State n)
    (h : i.val+1=j.val ∨ j.val+1=i.val) :
    ‖tripletDefect i j u v‖ ≤ 14 * (l2 u * l2 v) := by
  have hne : i ≠ j := by intro he; subst j; omega
  unfold tripletDefect
  rw [show pathGram i j = 1 from by simp [pathGram, hne, h]]
  let lo := min i j
  let hi := max i j
  have hlo : lo.val ≤ i.val ∧ lo.val ≤ j.val := ⟨min_le_left .., min_le_right ..⟩
  have hhi : i.val ≤ hi.val ∧ j.val ≤ hi.val := ⟨le_max_left .., le_max_right ..⟩
  have hend : hi.val = lo.val+1 := by
    rcases h with h | h
    · have hij : i ≤ j := by change i.val ≤ j.val; omega
      simpa [lo, hi, min_eq_left hij, max_eq_right hij] using h.symm
    · have hij : j ≤ i := by change j.val ≤ i.val; omega
      simpa [lo, hi, min_eq_right hij, max_eq_left hij] using h.symm
  rw [cancel_bulk i j lo hi u v hlo hhi 1 (fun w => by rw [gram_near i j w h, one_smul])]
  have h₁ := sum_norm_bound (physicalCore n lo.val hi.val)
    (fun k => pairing (insert i u) (triplet k (insert j v)))
    (C := 3 * (l2 u * l2 v)) (by unfold l2; positivity) 4
    ((physical_card _ _).trans (by omega)) (fun k _ => inserted_local_bound i j k u v)
  have h₂ := sum_norm_bound (shortCore n lo.val hi.val) (fun k => 1 * pairing u (bond n k v))
    (C := l2 u * l2 v) (by unfold l2; positivity) 2
    ((short_card _ _).trans (by omega)) (fun k _ => by simpa using bond_bound k u v)
  norm_num at h₁ h₂
  simpa only [one_mul, ← add_mul] using (norm_sub_le _ _).trans
    ((add_le_add h₁ h₂).trans (by ring_nf; norm_num))

private theorem diag_core_sum (i : Fin (n+1)) (u v : State n) :
    (∑ k ∈ physicalCore n i.val i.val, pairing (insert i u) (triplet k (insert i v))) =
      ((if 0 < i.val then 1 else 0) + (if i.val < n then 1 else 0)) * pairing u v := by
  let f (k : Fin (n+1)) := pairing (insert i u) (triplet k (insert i v))
  let left := (univ : Finset (Fin (n+1))).filter (fun k => k.val+1=i.val)
  let right := (univ : Finset (Fin (n+1))).filter (fun k => i.val+1=k.val)
  have hs : (∑ k ∈ physicalCore n i.val i.val, f k) =
      (∑ k ∈ left, f k) + ∑ k ∈ right, f k := by
    simp only [physicalCore, left, right, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases hl : k.val+1=i.val
    · have hc : i.val ≤ k.val+1 ∧ k.val ≤ i.val+1 := by omega
      have hr : ¬i.val+1=k.val := by omega
      simp [hl, hc, hr]
    by_cases hr : i.val+1=k.val
    · have hc : i.val ≤ k.val+1 ∧ k.val ≤ i.val+1 := by omega
      simp [hl, hc, hr]
    by_cases hc : i.val ≤ k.val+1 ∧ k.val ≤ i.val+1
    · have he : k = i := Fin.ext (by omega)
      subst k
      simp [hl, hr, hc, f, triplet_insert_same, pairing]
    · simp [hl, hr, hc]
  have hl : (∑ k ∈ left, f k) = (if 0 < i.val then 1 else 0) * pairing u v := by
    split_ifs with h
    · let a : Fin (n+1) := ⟨i.val-1, by have := i.isLt; omega⟩
      have ha : left = {a} := by
        ext k
        simp only [left, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hh
          exact Fin.ext (by change k.val = i.val-1; omega)
        · rintro rfl
          change i.val-1+1=i.val
          omega
      rw [ha, sum_singleton, one_mul]
      exact diag_touch i a u v (Or.inr (by change i.val-1+1=i.val; omega))
    · have ha : left = ∅ := by
        ext k
        simp only [left, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        omega
      simp [ha]
  have hr : (∑ k ∈ right, f k) = (if i.val < n then 1 else 0) * pairing u v := by
    split_ifs with h
    · let a : Fin (n+1) := ⟨i.val+1, by omega⟩
      have ha : right = {a} := by
        ext k
        simp only [right, mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hh => Fin.ext hh.symm, fun hh => (congrArg Fin.val hh).symm⟩
      rw [ha, sum_singleton, one_mul]
      exact diag_touch i a u v (Or.inl rfl)
    · have ha : right = ∅ := by
        ext k
        simp only [right, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        have := k.isLt
        omega
      simp [ha]
  change (∑ k ∈ physicalCore n i.val i.val, f k) = _
  rw [hs, hl, hr, add_mul]

private theorem diag_interior_bound (k : Fin (n+1)) (u v : State (n+2)) :
    ‖2 * pairing u v - 3 * pairing u (triplet k v)‖ ≤ 2 * (l2 u * l2 v) := by
  have he : 2 * pairing u v - 3 * pairing u (triplet k v) =
      (1/2 : ℂ) * pairing u v + (3/2 : ℂ) * pairing u (swap k v) := by
    rw [triplet, pair_scale, pair_sub]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h₁ := pair_bound u v
  have h₂ := pair_bound u (swap k v)
  rw [l2_swap] at h₂
  norm_num [Complex.norm_div]
  linarith

theorem triplet_defect_diagonal (i : Fin (n+1)) (u v : State n) :
    ‖tripletDefect i i u v‖ ≤ 2 * (l2 u * l2 v) := by
  unfold tripletDefect
  rw [show pathGram i i = 3 from by simp [pathGram],
    cancel_bulk i i i i u v ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ 3 (cap_insert_same i),
    diag_core_sum]
  by_cases hint : 0 < i.val ∧ i.val < n
  · let k : Fin (n-1) := ⟨i.val-1, by omega⟩
    have hk : shortCore n i.val i.val = {k} := by
      ext a
      simp only [shortCore, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro ha
        exact Fin.ext (by change a.val = i.val-1; omega)
      · rintro rfl
        change i.val ≤ i.val-1+1 ∧ i.val-1 < i.val
        omega
    rw [hk, sum_singleton, ite_eq_left hint.1, ite_eq_left hint.2]
    norm_num
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n => exact diag_interior_bound k u v
  · have hk : shortCore n i.val i.val = ∅ := by
      ext k
      simp only [shortCore, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      have := k.isLt
      omega
    rw [hk, sum_empty, sub_zero]
    have hb := pair_bound u v
    have hp : 0 ≤ l2 u * l2 v := by unfold l2; positivity
    by_cases h₁ : 0 < i.val
    · have h₂ : ¬i.val < n := fun h => hint ⟨h₁, h⟩
      simp [h₁, h₂]
      linarith
    · by_cases h₂ : i.val < n
      · simp [h₁, h₂]
        linarith
      · simp [h₁, h₂, hp]

private theorem disjoint_gram (i j : Fin (n+1))
    (h : i.val+2 ≤ j.val ∨ j.val+2 ≤ i.val) : pathGram i j = 0 := by
  have hne : i ≠ j := by intro he; subst j; omega
  have hn : ¬(i.val+1=j.val ∨ j.val+1=i.val) := by omega
  simp [pathGram, hne, hn]

/-- At distance two the entire overlap is the contribution of the bridging bond. -/
theorem triplet_defect_bridge (i j k : Fin (n+1)) (u v : State n)
    (hu : Ground n u) (hv : Ground n v)
    (h : (k.val=i.val+1 ∧ j.val=i.val+2) ∨ (k.val=j.val+1 ∧ i.val=j.val+2)) :
    tripletDefect i j u v = pairing (insert i u) (triplet k (insert j v)) := by
  have hij : i.val+2 ≤ j.val ∨ j.val+2 ≤ i.val := by omega
  simp only [tripletDefect, disjoint_gram i j hij, zero_mul, sub_zero]
  change pairing (insert i u) (∑ a, triplet a (insert j v)) = _
  rw [pair_sum]
  refine sum_eq_single k (fun a _ hne => ?_) (by simp)
  have hae : a.val ≠ k.val := fun he => hne (Fin.ext he)
  exact triplet_disjoint_overlap_zero i j a u v hu hv hij (by omega)

theorem triplet_defect_distance_two (i j : Fin (n+1)) (u v : State n)
    (hu : Ground n u) (hv : Ground n v) (h : i.val+2=j.val ∨ j.val+2=i.val) :
    ‖tripletDefect i j u v‖ ≤ 3 * (l2 u * l2 v) := by
  let k : Fin (n+1) := ⟨(min i j).val+1, by
    rcases h with h | h
    · have hij : i ≤ j := by change i.val ≤ j.val; omega
      rw [min_eq_left hij]
      have := j.isLt
      omega
    · have hij : j ≤ i := by change j.val ≤ i.val; omega
      rw [min_eq_right hij]
      have := i.isLt
      omega⟩
  have hk : (k.val=i.val+1 ∧ j.val=i.val+2) ∨ (k.val=j.val+1 ∧ i.val=j.val+2) := by
    rcases h with h | h
    · have hij : i ≤ j := by change i.val ≤ j.val; omega
      exact Or.inl ⟨by simp [k, min_eq_left hij], h.symm⟩
    · have hij : j ≤ i := by change j.val ≤ i.val; omega
      exact Or.inr ⟨by simp [k, min_eq_right hij], h.symm⟩
  rw [triplet_defect_bridge i j k u v hu hv hk]
  exact inserted_local_bound i j k u v

theorem triplet_defect_far (i j : Fin (n+1)) (u v : State n)
    (hu : Ground n u) (hv : Ground n v) (h : i.val+3 ≤ j.val ∨ j.val+3 ≤ i.val) :
    tripletDefect i j u v = 0 := by
  have hij : i.val+2 ≤ j.val ∨ j.val+2 ≤ i.val := by omega
  simp only [tripletDefect, disjoint_gram i j hij, zero_mul, sub_zero]
  change pairing (insert i u) (∑ a, triplet a (insert j v)) = _
  rw [pair_sum]
  exact sum_eq_zero fun k _ => triplet_disjoint_overlap_zero i j k u v hu hv hij (by omega)


end
end FN27269

end

section

open scoped BigOperators ComplexConjugate
open Finset

namespace FN27269
noncomputable section

/-- The complex matrix element of the normalized local overlap defect. -/
theorem triplet_overlap_band (i j : Fin (n+1)) (u v : State n)
    (hu : Ground n u) (hv : Ground n v) :
    ‖tripletDefect i j u v / 3‖ ≤ blockBudget i j * (l2 u * l2 v) := by
  rw [norm_div]
  norm_num only [Complex.norm_ofNat]
  have he : 0 ≤ l2 u * l2 v := by unfold l2; positivity
  by_cases hd : i = j
  · subst j
    rw [blockBudget_diag]
    linarith [triplet_defect_diagonal i u v]
  by_cases ha : i.val+1=j.val ∨ j.val+1=i.val
  · rw [blockBudget_adjacent i j ha]
    linarith [triplet_defect_adjacent i j u v ha]
  by_cases hb : i.val+2=j.val ∨ j.val+2=i.val
  · rw [blockBudget_distance_two i j hb]
    linarith [triplet_defect_distance_two i j u v hu hv hb]
  have hne : i.val ≠ j.val := fun h => hd (Fin.ext h)
  rw [triplet_defect_far i j u v hu hv (by omega), norm_zero, zero_div]
  exact mul_nonneg (blockBudget_nonneg i j) he

private theorem defect_sum_bound (d : Fin (n+1) → ℝ) (u v : State n)
    (hu : Ground n u) (hv : Ground n v) :
    ‖∑ i, ∑ j, ((d i : ℂ) * d j) * (tripletDefect i j u v / 3)‖ ≤
      12 * (∑ i, d i ^ 2) * (l2 u * l2 v) := by
  let e (i j : Fin (n+1)) := ‖tripletDefect i j u v / 3‖
  have hp : 0 ≤ l2 u * l2 v := by unfold l2; positivity
  have hb := band_deviation_le (fun i => |d i|) e hp
    (fun i j => by simpa only [e, abs_of_nonneg (norm_nonneg _)] using triplet_overlap_band i j u v hu hv)
  have hs : 0 ≤ ∑ i, ∑ j, (|d i| * |d j|) * e i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)
  simp only [abs_of_nonneg hs, sq_abs] at hb
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_sum_le _ _).trans ?_)
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, e] using hb

def realWeights (n : ℕ) (i : Fin (n+1)) : ℝ := signedSine (n+2) (i.val+1)

def insertionEnergy (n : ℕ) : ℝ := 3 * gap (n+2) * ∑ i, realWeights n i ^ 2

def wave (n : ℕ) (v : State n) : State (n+2) :=
  ∑ i, sineWeights n i • insert i v

def normalizedInsertion (n : ℕ) (v : State n) : State (n+2) :=
  ((Real.sqrt (insertionEnergy n) : ℂ)⁻¹) • wave n v

theorem weight_sq_pos (n : ℕ) : 0 < ∑ i, realWeights n i ^ 2 := by
  have hne : realWeights n 0 ≠ 0 := by
    intro h
    apply sineWeights_zero_ne n
    change (realWeights n 0 : ℂ) = 0
    simp [h]
  exact (sq_pos_of_ne_zero hne).trans_le
    (single_le_sum (fun i _ => sq_nonneg (realWeights n i)) (mem_univ 0))

theorem insertionEnergy_pos (n : ℕ) : 0 < insertionEnergy n :=
  mul_pos (by have := gap_lower (n+2); linarith) (weight_sq_pos n)

private theorem pair_left_scale (c : ℂ) (u v : State n) :
    pairing (c • u) v = conj c * pairing u v := by
  rw [pair_flip (c • u) v, pair_scale, map_mul, ← pair_flip u v]

private theorem pair_left_sum {α : Type*} (s : Finset α) (u : α → State n) (v : State n) :
    pairing (∑ i ∈ s, u i) v = ∑ i ∈ s, pairing (u i) v := by
  rw [pair_flip (∑ i ∈ s, u i) v, pair_sum, map_sum]
  exact sum_congr rfl fun _ _ => (pair_flip _ _).symm

private theorem wave_pairing {n : ℕ} (u v : State n) (hv : Ground n v) :
    pairing (wave n u) (wave n v) = (insertionEnergy n : ℂ) * pairing u v := by
  unfold wave
  rw [insertion_sum_pairing _ _ sineWeights_path_eigen u v hv]
  congr 1
  push_cast [insertionEnergy]
  congr 1
  apply sum_congr rfl
  intro i _
  change conj (realWeights n i : ℂ) * (realWeights n i : ℂ) = _
  rw [Complex.conj_ofReal, pow_two]

private theorem normalized_pair (n : ℕ) (u v : State (n+2)) :
    pairing (((Real.sqrt (insertionEnergy n) : ℂ)⁻¹) • u)
      (((Real.sqrt (insertionEnergy n) : ℂ)⁻¹) • v) =
      pairing u v / (insertionEnergy n : ℂ) := by
  rw [pair_left_scale, pair_scale, map_inv₀, Complex.conj_ofReal]
  have hs : ((Real.sqrt (insertionEnergy n) : ℂ)) ^ 2 = (insertionEnergy n : ℂ) := by
    exact_mod_cast Real.sq_sqrt (insertionEnergy_pos n).le
  rw [← hs, div_eq_mul_inv, pow_two, mul_inv_rev]
  ring

theorem normalized_insertion_isometry (u v : State n) (hv : Ground n v) :
    pairing (normalizedInsertion n u) (normalizedInsertion n v) = pairing u v := by
  rw [normalizedInsertion, normalizedInsertion, normalized_pair, wave_pairing u v hv]
  have hn : (insertionEnergy n : ℂ) ≠ 0 := by exact_mod_cast (insertionEnergy_pos n).ne'
  field_simp

theorem tripletSum_add (n : ℕ) (u v : State n) :
    tripletSum n (u+v) = tripletSum n u + tripletSum n v := by
  cases n with
  | zero => simp [tripletSum]
  | succ n =>
    cases n with
    | zero => simp [tripletSum]
    | succ n =>
      have h (k : Fin (n+1)) : triplet k (u+v) = triplet k u + triplet k v := by
        funext w
        simp only [triplet, swap, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply]
        ring
      simp only [tripletSum, h, sum_add_distrib]

theorem tripletSum_scale (n : ℕ) (a : ℂ) (v : State n) :
    tripletSum n (a • v) = a • tripletSum n v := by
  cases n with
  | zero => simp [tripletSum]
  | succ n =>
    cases n with
    | zero => simp [tripletSum]
    | succ n =>
      have h (k : Fin (n+1)) : triplet k (a • v) = a • triplet k v := by
        funext w
        simp only [triplet, swap, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        ring
      simp only [tripletSum, h, smul_sum]

private theorem wave_defect_sum (u v : State n) :
    pairing (wave n u) (tripletSum (n+2) (wave n v)) -
      (insertionEnergy n : ℂ) * pairing u (tripletSum n v) =
      ∑ i, ∑ j, ((realWeights n i : ℂ) * realWeights n j) * tripletDefect i j u v := by
  let d : Fin (n+1) → ℂ := sineWeights n
  have hc (i : Fin (n+1)) : conj (d i) = d i := Complex.conj_ofReal _
  have hs (s : Finset (Fin (n+1))) :
      tripletSum (n+2) (∑ j ∈ s, d j • insert j v) =
      ∑ j ∈ s, d j • tripletSum (n+2) (insert j v) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [tripletSum, triplet]
    | @insert j s hj ih =>
      rw [sum_insert hj, sum_insert hj, tripletSum_add, tripletSum_scale, ih]
  have hG : (∑ i, ∑ j, d i * d j * pathGram i j) = (insertionEnergy n : ℂ) := by
    calc
      _ = ∑ i, d i * ∑ j, d j * pathGram i j := by
        simp only [mul_sum, mul_assoc]
      _ = ∑ i, d i * (3 * (gap (n+2) : ℂ) * d i) := by
        exact sum_congr rfl fun i _ => congrArg (d i * ·) (sineWeights_path_eigen i)
      _ = _ := by
        push_cast [insertionEnergy]
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by change _ = 3 * _ * (d i)^2; ring
  change pairing (∑ i, d i • insert i u) (tripletSum (n+2) (∑ j, d j • insert j v)) - _ = _
  rw [hs, pair_left_sum]
  simp_rw [pair_left_scale, hc, pair_sum, pair_scale, mul_sum, ← mul_assoc]
  rw [← hG]
  simp only [tripletDefect, mul_sub, sum_sub_distrib, sum_mul, mul_assoc, d, sineWeights, realWeights]

/-- Uniform sesquilinear bound for the actual perturbation after normalized insertion. -/
theorem normalized_triplet_defect_le (u v : State n) (hu : Ground n u) (hv : Ground n v) :
    ‖pairing (normalizedInsertion n u) (tripletSum (n+2) (normalizedInsertion n v)) -
        pairing u (tripletSum n v)‖ ≤ 36 * (l2 u * l2 v) := by
  rw [normalizedInsertion, normalizedInsertion, tripletSum_scale, normalized_pair]
  have hn : (insertionEnergy n : ℂ) ≠ 0 := by exact_mod_cast (insertionEnergy_pos n).ne'
  have he (x y : ℂ) : x / (insertionEnergy n : ℂ) - y =
      (x - (insertionEnergy n : ℂ) * y) / (insertionEnergy n : ℂ) := by
    field_simp
  rw [he, wave_defect_sum u v]
  have hdiv : (∑ i, ∑ j, (↑(realWeights n i) * ↑(realWeights n j)) * tripletDefect i j u v) /
        (insertionEnergy n : ℂ) =
      (∑ i, ∑ j, (↑(realWeights n i) * ↑(realWeights n j)) * (tripletDefect i j u v / 3)) /
        (↑(gap (n+2) * ∑ i, realWeights n i ^ 2) : ℂ) := by
    have hnum : (∑ i, ∑ j, ((realWeights n i : ℂ) * realWeights n j) *
        (tripletDefect i j u v / 3)) =
        (∑ i, ∑ j, ((realWeights n i : ℂ) * realWeights n j) * tripletDefect i j u v) / 3 := by
      simp only [div_eq_mul_inv, sum_mul, mul_assoc]
    rw [hnum]
    push_cast [insertionEnergy]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hdiv, norm_div, Complex.norm_real, Real.norm_eq_abs]
  let s := ∑ i, realWeights n i ^ 2
  have hs : 0 < s := weight_sq_pos n
  have hγ : 1/3 ≤ gap (n+2) := gap_lower _
  have hpos : 0 < gap (n+2)*s := mul_pos (by linarith) hs
  rw [abs_of_pos hpos, div_le_iff₀ hpos]
  exact (defect_sum_bound (realWeights n) u v hu hv).trans (by
    change 12*s*(l2 u*l2 v) ≤ 36*(l2 u*l2 v)*(gap (n+2)*s)
    have hp : 0 ≤ s*(l2 u*l2 v) := by
      apply mul_nonneg hs.le
      unfold l2
      positivity
    nlinarith [mul_nonneg (show 0 ≤ gap (n+2) - 1/3 by linarith) hp])


end
end FN27269

end
