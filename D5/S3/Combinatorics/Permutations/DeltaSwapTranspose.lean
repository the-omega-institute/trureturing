/- GID: D5/S3/Combinatorics/Permutations/DeltaSwapTranspose
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutations/DeltaSwapTranspose
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transposing a square bit matrix by delta swaps needs a logarithmic number of swaps. -/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutations.DeltaSwapTranspose

open scoped Pointwise

/-- A delta swap on the cells `0, …, n - 1`. It exchanges the contents of the cells `b` and
`b + shift` for every `b` in `mask`. All these cells exist, and the pairs are disjoint. -/
structure DeltaSwap (n : ℕ) where
  shift : ℕ
  mask : Finset ℕ
  inRange : ∀ b ∈ mask, b + shift < n
  disjoint : (mask : Set ℕ).PairwiseDisjoint fun b => ({b, b + shift} : Set ℕ)

variable {n : ℕ}

/-- The cell to which the swap moves the content of the cell `b`. -/
def swapCell (s : DeltaSwap n) (b : Fin n) : Fin n :=
  if h : (b : ℕ) ∈ s.mask then ⟨b + s.shift, s.inRange b h⟩
  else if s.shift ≤ b ∧ (b : ℕ) - s.shift ∈ s.mask then
    ⟨b - s.shift, (Nat.sub_le _ _).trans_lt b.isLt⟩
  else b

private theorem shift_eq_zero (s : DeltaSwap n) {b : ℕ} (hb : b ∈ s.mask)
    (hd : b + s.shift ∈ s.mask) : s.shift = 0 := by
  by_contra h0
  have hdis := s.disjoint (Finset.mem_coe.2 hb) (Finset.mem_coe.2 hd) (by omega)
  exact Set.disjoint_left.1 hdis (Set.mem_insert_of_mem _ rfl) (Set.mem_insert _ _)

private theorem swapCell_involutive (s : DeltaSwap n) : Function.Involutive (swapCell s) := by
  intro b
  apply Fin.ext
  by_cases hb : (b : ℕ) ∈ s.mask
  · by_cases hd : (b : ℕ) + s.shift ∈ s.mask
    · simp [swapCell, hb, shift_eq_zero s hb hd]
    · simp [swapCell, hb, hd]
  · by_cases hc : s.shift ≤ b ∧ (b : ℕ) - s.shift ∈ s.mask
    · simp [swapCell, hb, hc]
    · simp only [swapCell, hb, hc, dite_false, ite_false]

/-- The permutation of the cells that describes where the contents go. -/
def swapPerm (s : DeltaSwap n) : Equiv.Perm (Fin n) :=
  (swapCell_involutive s).toPerm

private theorem swapPerm_cases (s : DeltaSwap n) (b : Fin n) :
    swapPerm s b = b ∨ ((b : ℕ) ∈ s.mask ∧ (swapPerm s b : ℕ) = b + s.shift) ∨
      ((swapPerm s b : ℕ) ∈ s.mask ∧ (swapPerm s b : ℕ) + s.shift = b) := by
  change swapCell s b = b ∨ ((b : ℕ) ∈ s.mask ∧ (swapCell s b : ℕ) = b + s.shift) ∨
      ((swapCell s b : ℕ) ∈ s.mask ∧ (swapCell s b : ℕ) + s.shift = b)
  by_cases hb : (b : ℕ) ∈ s.mask
  · exact Or.inr (Or.inl ⟨hb, by simp [swapCell, hb]⟩)
  · by_cases hc : s.shift ≤ b ∧ (b : ℕ) - s.shift ∈ s.mask
    · refine Or.inr (Or.inr ⟨by simp [swapCell, hb, hc], ?_⟩)
      simp only [swapCell, hb, hc, dite_false, and_self, ite_true]
      omega
    · exact Or.inl (by simp only [swapCell, hb, hc, dite_false, ite_false])

/-- The transposition `i * S + j ↦ j * S + i` of the cells of an `S × S` matrix that is
stored row by row. -/
def transposition (S : ℕ) : Equiv.Perm (Fin (S * S)) :=
  (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin S) (Fin S))).trans finProdFinEquiv

/-- The value of `i + j` for the cell `b = i * S + j` with `j < S`. -/
def antidiagonal (S b : ℕ) : ℕ :=
  b / S + b % S

private theorem transposition_val {S i j : ℕ} (hi : i < S) (hj : j < S)
    (hb : j + S * i < S * S) : (transposition S ⟨j + S * i, hb⟩ : ℕ) = i + S * j := by
  have : (⟨j + S * i, hb⟩ : Fin (S * S)) = finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩) := Fin.ext rfl
  rw [this]
  simp [transposition]

private theorem cell_lt {S i j : ℕ} (hi : i < S) (hj : j < S) : j + S * i < S * S :=
  (finProdFinEquiv ((⟨i, hi⟩ : Fin S), (⟨j, hj⟩ : Fin S))).isLt

/-- The displacements of all cells under a composition of `k` delta swaps lie in one set with
at most `3 ^ k` elements. -/
private theorem displacements {n : ℕ} (l : List (DeltaSwap n)) :
    ∃ D : Finset ℤ, D.card ≤ 3 ^ l.length ∧
      ∀ b : Fin n, ((l.map swapPerm).prod b : ℤ) - (b : ℕ) ∈ D := by
  induction l with
  | nil => exact ⟨{0}, by simp, by simp⟩
  | cons s l ih =>
    obtain ⟨D, hD, hmem⟩ := ih
    refine ⟨({0, (s.shift : ℤ), -(s.shift : ℤ)} : Finset ℤ) + D, ?_, fun b => ?_⟩
    · refine Finset.card_add_le.trans ?_
      rw [List.length_cons, pow_succ, mul_comm]
      exact Nat.mul_le_mul hD Finset.card_le_three
    · rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      set c := (l.map swapPerm).prod b with hc
      have hstep : ((swapPerm s c : ℕ) : ℤ) - (c : ℕ) ∈
          ({0, (s.shift : ℤ), -(s.shift : ℤ)} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases swapPerm_cases s c with h | ⟨-, h⟩ | ⟨-, h⟩
        · left; rw [h]; ring
        · right; left; omega
        · right; right; omega
      have := Finset.add_mem_add hstep (hmem b)
      rwa [← hc, sub_add_sub_cancel] at this

/-- Suppose that for every `h ≤ N` the members of `L` that are at most `h` have sum at least
`h`. Then for every `h ≤ N` this sum is at most `2 ^ j - 1`, where `j` is the number of these
members. -/
private theorem sum_lt_two_pow (L : List ℕ) (N : ℕ)
    (H : ∀ h ≤ N, h ≤ (L.map fun e => if e ≤ h then e else 0).sum) :
    ∀ h ≤ N, (L.map fun e => if e ≤ h then e else 0).sum + 1 ≤ 2 ^ L.countP (· ≤ h) := by
  have step : ∀ h, (L.map fun e => if e ≤ h + 1 then e else 0).sum =
      (L.map fun e => if e ≤ h then e else 0).sum + L.count (h + 1) * (h + 1) ∧
      L.countP (· ≤ h + 1) = L.countP (· ≤ h) + L.count (h + 1) := by
    intro h
    clear H
    induction L with
    | nil => simp
    | cons e L ih =>
      obtain ⟨h1, h2⟩ := ih
      simp only [List.map_cons, List.sum_cons, List.countP_cons, List.count_cons, h1, h2,
        decide_eq_true_eq, beq_iff_eq]
      rcases lt_trichotomy e (h + 1) with he | he | he
      · simp only [ite_eq_left he.le, ite_eq_left (Nat.lt_succ_iff.1 he), ite_eq_right he.ne]
        constructor <;> ring
      · subst he
        simp only [le_refl, ite_true, ite_eq_right (Nat.not_succ_le_self h)]
        constructor <;> ring
      · simp only [ite_eq_right (not_le.2 he), ite_eq_right (not_le.2 (Nat.lt_of_succ_lt he)),
          ite_eq_right he.ne']
        constructor <;> ring
  intro h
  induction h with
  | zero =>
    intro _
    have h0 : (L.map fun e => if e ≤ 0 then e else 0).sum = 0 :=
      List.sum_eq_zero fun x hx => by
        obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
        split <;> omega
    rw [h0]
    exact Nat.one_le_two_pow
  | succ h ih =>
    intro hN
    have h1 := H h (by omega)
    have h2 := ih (by omega)
    rw [(step h).1, (step h).2, pow_add]
    set T := (L.map fun e => if e ≤ h then e else 0).sum
    set m := L.count (h + 1)
    calc T + m * (h + 1) + 1 ≤ T + m * (T + 1) + 1 := by gcongr
      _ = (T + 1) * (m + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul h2 Nat.lt_two_pow_self

/-- On the antidiagonal `h` a delta swap increases the row by at most its shift in units of
`S - 1`, and only if that number is at most `h`. -/
private theorem row_step {S : ℕ} (hS : 2 ≤ S) (s : DeltaSwap (S * S))
    (hs : ∀ b ∈ s.mask, antidiagonal S b = antidiagonal S (b + s.shift)) (b : Fin (S * S)) :
    antidiagonal S (swapPerm s b) = antidiagonal S b ∧
      (swapPerm s b : ℕ) / S ≤ (b : ℕ) / S +
        if s.shift / (S - 1) ≤ antidiagonal S b then s.shift / (S - 1) else 0 := by
  rcases swapPerm_cases s b with h | ⟨hb, h⟩ | ⟨hb, h⟩
  · rw [h]; exact ⟨rfl, Nat.le_add_right _ _⟩
  · have hd := hs _ hb
    rw [h]
    refine ⟨hd.symm, ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, S = w + 1 := ⟨S - 1, by omega⟩
    have hle : (b : ℕ) / (w + 1) ≤ ((b : ℕ) + s.shift) / (w + 1) :=
      Nat.div_le_div_right (Nat.le_add_right _ _)
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    have h1 := Nat.div_add_mod (b : ℕ) (w + 1)
    have h2 := Nat.div_add_mod ((b : ℕ) + s.shift) (w + 1)
    have hshift : s.shift = e * w := by
      unfold antidiagonal at hd
      rw [he] at hd h2
      linarith
    have hq : s.shift / (w + 1 - 1) = e := by
      rw [hshift, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel _ (by omega)
    rw [hq, ite_eq_left, he]
    rw [hd, antidiagonal, he]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  · have hd := hs _ hb
    rw [h] at hd
    exact ⟨hd, (Nat.div_le_div_right (by omega)).trans (Nat.le_add_right _ _)⟩

private theorem row_run {S : ℕ} (hS : 2 ≤ S) (l : List (DeltaSwap (S * S)))
    (hl : ∀ s ∈ l, ∀ b ∈ s.mask, antidiagonal S b = antidiagonal S (b + s.shift))
    (b : Fin (S * S)) :
    antidiagonal S ((l.map swapPerm).prod b) = antidiagonal S b ∧
      ((l.map swapPerm).prod b : ℕ) / S ≤ (b : ℕ) / S +
        ((l.map fun s => s.shift / (S - 1)).map
          fun e => if e ≤ antidiagonal S b then e else 0).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    obtain ⟨h1, h2⟩ := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
    obtain ⟨h3, h4⟩ := row_step hS s (hl s List.mem_cons_self) ((l.map swapPerm).prod b)
    rw [h1] at h3 h4
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Equiv.Perm.mul_apply]
    exact ⟨h3, by omega⟩

/-- If a composition of `k` delta swaps, with shifts and masks chosen freely at each step, is
the transposition of an `S × S` matrix, then `2 * S - 1 ≤ 3 ^ k`. If the two cells of every
exchanged pair lie on a common antidiagonal, which may differ from pair to pair, then
`S ≤ 2 ^ k`. In the product the last member of the list acts first. -/
theorem delta_swap_transpose_lower_bounds {S : ℕ} (l : List (DeltaSwap (S * S)))
    (hl : (l.map swapPerm).prod = transposition S) :
    2 * S - 1 ≤ 3 ^ l.length ∧
      ((∀ s ∈ l, ∀ b ∈ s.mask, antidiagonal S b = antidiagonal S (b + s.shift)) →
        S ≤ 2 ^ l.length) := by
  rcases Nat.lt_or_ge S 2 with hS | hS
  · have h3 : 1 ≤ 3 ^ l.length := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ l.length := Nat.one_le_two_pow
    exact ⟨by omega, fun _ => by omega⟩
  constructor
  · obtain ⟨D, hD, hmem⟩ := displacements l
    refine le_trans ?_ hD
    have hcard : (Finset.Ioo (-(S : ℤ)) S).card = 2 * S - 1 := by
      rw [Int.card_Ioo]; omega
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun t => t * ((S : ℤ) - 1)) ?_ ?_
    · intro t ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_Ioo.1 (Finset.mem_coe.1 ht)
      obtain ⟨i, j, hi, hj, hij⟩ : ∃ i j : ℕ, i < S ∧ j < S ∧ (j : ℤ) - i = t := by
        rcases le_total 0 t with h | h
        · exact ⟨0, t.toNat, by omega, by omega, by omega⟩
        · exact ⟨(-t).toNat, 0, by omega, by omega, by omega⟩
      have h := hmem ⟨j + S * i, cell_lt hi hj⟩
      rw [hl, transposition_val hi hj] at h
      refine Finset.mem_coe.2 ?_
      convert h using 1
      push_cast
      rw [← hij]
      ring
    · intro t _ t' _ h
      exact mul_right_cancel₀ (by omega : (S : ℤ) - 1 ≠ 0) h
  · intro hdiag
    have H : ∀ h ≤ S - 1, h ≤ ((l.map fun s => s.shift / (S - 1)).map
        fun e => if e ≤ h then e else 0).sum := by
      intro h hh
      have hrun := (row_run hS l hdiag ⟨h + S * 0, cell_lt (by omega) (by omega)⟩).2
      have hdiv : h / S = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : h % S = h := Nat.mod_eq_of_lt (by omega)
      rw [hl, transposition_val (by omega) (by omega)] at hrun
      simpa [antidiagonal, hdiv, hmod, Nat.mul_div_cancel_left h (by omega : 0 < S)] using hrun
    have h1 := H (S - 1) le_rfl
    have h2 := sum_lt_two_pow _ (S - 1) H (S - 1) le_rfl
    have h3 : (l.map fun s => s.shift / (S - 1)).countP (· ≤ S - 1) ≤ l.length := by
      simpa using List.countP_le_length (p := (· ≤ S - 1))
        (l := l.map fun s => s.shift / (S - 1))
    have h4 := Nat.pow_le_pow_right (n := 2) (by omega) h3
    omega

end D5.S3.Combinatorics.Permutations.DeltaSwapTranspose
