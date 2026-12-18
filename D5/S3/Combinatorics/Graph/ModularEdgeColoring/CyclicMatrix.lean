/- GID: D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cyclic color incidences give a capacitated multiplicity matrix for every admissible pair. -/

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-! The cyclic multiplicity construction for Guo–Wu Problem 5.2 was supplied by GPT Pro.
The case of a single high-degree vertex uses a separate matrix. -/

set_option autoImplicit false

open Finset
namespace GuoWu52

abbrev Rows (k t : ℕ) := Fin t ⊕ Fin (2 * (k - t))
abbrev Cols (k t r : ℕ) := Fin t ⊕ Fin (k - r)

/-- A multiplicity matrix with the exact row constraints for the graph construction. -/
structure Witness (k t r : ℕ) where
  matrix : Rows k t → Cols k t r → ℕ
  high_sum : ∀ a : Fin t, ∑ c, matrix (.inl a) c = 2 * k
  high_heavy : ∀ a : Fin t, matrix (.inl a) (.inl a) = k + 1
  high_other : ∀ (a : Fin t) (c : Cols k t r),
    c ≠ .inl a → matrix (.inl a) c ≤ 1
  low_sum : ∀ b : Fin (2 * (k - t)), ∑ c, matrix (.inr b) c = k
  low_entry : ∀ (b : Fin (2 * (k - t))) c, matrix (.inr b) c ≤ 1
  capacity : ∀ c, ∑ x, matrix x c ≤ 2 * k

private def fiber {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (c : β) : ℕ :=
  (univ.filter (fun a => f a = c)).card

private theorem fiber_eq_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (c : β) :
    fiber f c = ∑ a, if f a = c then 1 else 0 := by
  exact Finset.card_filter _ _

private theorem sum_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) : ∑ c, fiber f c = Fintype.card α := by
  simp_rw [fiber_eq_sum]
  rw [Finset.sum_comm]
  simp

private theorem fiber_le_one {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (c : β) : fiber f c ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  exact hf ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

private theorem fiber_eq_one {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (c : β) (hc : ∃ a, f a = c) :
    fiber f c = 1 := by
  obtain ⟨a, ha⟩ := hc
  have hpos : 0 < fiber f c := Finset.card_pos.mpr ⟨a, by simp [ha]⟩
  have hle := fiber_le_one hf c
  omega

private def residue (t : ℕ) (ht : 0 < t) (z : ℕ) : Fin t :=
  ⟨z % t, Nat.mod_lt _ ht⟩

private theorem residue_row_injective {t r : ℕ} (ht : 0 < t) (hr : r ≤ t)
    (offset : ℕ) :
    Function.Injective (fun j : Fin r => residue t ht (offset + j.val)) := by
  intro i j h
  apply Fin.ext
  have hmod : offset + i.val ≡ offset + j.val [MOD t] := congrArg Fin.val h
  exact (Nat.ModEq.add_left_cancel' offset hmod).eq_of_lt_of_lt
    (lt_of_lt_of_le i.isLt hr) (lt_of_lt_of_le j.isLt hr)

private theorem residue_shift_injective {t : ℕ} (ht : 0 < t) (offset : ℕ) :
    Function.Injective (fun a : Fin t => residue t ht (a.val + offset)) := by
  intro a b h
  apply Fin.ext
  have hmod : a.val + offset ≡ b.val + offset [MOD t] := congrArg Fin.val h
  exact (Nat.ModEq.add_right_cancel' offset hmod).eq_of_lt_of_lt a.isLt b.isLt

private theorem sum_cyclic_high {t r : ℕ} (ht : 0 < t) (c : Fin t) :
    ∑ a : Fin t, fiber (fun j : Fin r => residue t ht (a.val + j.val)) c = r := by
  simp_rw [fiber_eq_sum]
  rw [Finset.sum_comm]
  simp_rw [← fiber_eq_sum]
  have h (j : Fin r) :
      fiber (fun a : Fin t => residue t ht (a.val + j.val)) c = 1 :=
    fiber_eq_one (residue_shift_injective ht j.val) c
      (Finite.surjective_of_injective (residue_shift_injective ht j.val) c)
  simp [h]

/-- The consecutive cyclic incidences from B fit into q full turns of the cycle. -/
private theorem sum_cyclic_low_le {t r b q : ℕ} (ht : 0 < t)
    (hsize : b * r ≤ q * t) (c : Fin t) :
    ∑ a : Fin b, fiber (fun j : Fin r => residue t ht (a.val * r + j.val)) c ≤ q := by
  simp_rw [fiber_eq_sum]
  rw [← Fintype.sum_prod_type']
  rw [← Finset.card_filter]
  let z (p : Fin b × Fin r) := p.1.val * r + p.2.val
  let S := univ.filter (fun p : Fin b × Fin r => residue t ht (z p) = c)
  change S.card ≤ q
  have hbound (p : Fin b × Fin r) : z p < q * t := by
    have hmul : (p.1.val + 1) * r ≤ b * r :=
      Nat.mul_le_mul_right _ (by omega)
    have hj := p.2.isLt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp [z]
    omega
  let quotient (p : Fin b × Fin r) : Fin q :=
    ⟨z p / t, (Nat.div_lt_iff_lt_mul ht).mpr (hbound p)⟩
  have hinj : Set.InjOn quotient (S : Set (Fin b × Fin r)) := by
    intro p hp p' hp' heq
    have hdiv : z p / t = z p' / t := congrArg Fin.val heq
    have hm : z p % t = c.val := congrArg Fin.val (Finset.mem_filter.mp hp).2
    have hm' : z p' % t = c.val := congrArg Fin.val (Finset.mem_filter.mp hp').2
    have hz : z p = z p' := by
      calc
        z p = z p % t + t * (z p / t) := (Nat.mod_add_div _ _).symm
        _ = z p' % t + t * (z p' / t) := by rw [hm, hm', hdiv]
        _ = z p' := Nat.mod_add_div _ _
    have hr : 0 < r := by have := p.2.isLt; omega
    have hdivr (p : Fin b × Fin r) : z p / r = p.1.val := by
      dsimp [z]
      rw [Nat.mul_comm p.1.val r, Nat.mul_add_div hr]
      simp [Nat.div_eq_of_lt p.2.isLt]
    have hmodr (p : Fin b × Fin r) : z p % r = p.2.val := by
      simp [z, Nat.add_mod, Nat.mod_eq_of_lt p.2.isLt]
    apply Prod.ext
    · exact Fin.ext (by rw [← hdivr p, ← hdivr p', hz])
    · exact Fin.ext (by rw [← hmodr p, ← hmodr p', hz])
  calc
    S.card ≤ (univ : Finset (Fin q)).card :=
      Finset.card_le_card_of_injOn quotient (by intro p hp; simp) hinj
    _ = q := by simp

private def cyclicMatrix (k t r : ℕ) (ht : 0 < t) :
    Rows k t → Cols k t r → ℕ
  | .inl a, .inl c =>
      (if a = c then k else 0) +
        fiber (fun j : Fin r => residue t ht (a.val + j.val)) c
  | .inr b, .inl c =>
      fiber (fun j : Fin r => residue t ht (b.val * r + j.val)) c
  | _, .inr _ => 1

/-- Main cyclic construction, with explicit hypotheses on the quotient parameter. -/
private def cyclicWitness (k t r : ℕ) (ht : 0 < t) (htk : t < k)
    (hr : 0 < r) (hrt : r ≤ t)
    (hsize : (2 * (k - t)) * r ≤ (k - r) * t) : Witness k t r where
  matrix := cyclicMatrix k t r ht
  high_sum a := by
    rw [Fintype.sum_sum_type]
    simp only [cyclicMatrix, Finset.sum_add_distrib, sum_fiber, Fintype.sum_ite_eq,
       Fintype.card_fin, Finset.sum_const, Nat.nsmul_eq_mul,
      mul_one, Finset.card_univ]
    omega
  high_heavy a := by
    simp only [cyclicMatrix, ite_true]
    have he := fiber_eq_one (residue_row_injective ht hrt a.val) a
      ⟨⟨0, hr⟩, by apply Fin.ext; simp [residue, Nat.mod_eq_of_lt a.isLt]⟩
    rw [he]
  high_other a c hc := by
    cases c with
    | inl c =>
      have hne : a ≠ c := by intro h; apply hc; rw [h]
      simpa [cyclicMatrix, hne] using fiber_le_one (residue_row_injective ht hrt a.val) c
    | inr c => simp [cyclicMatrix]
  low_sum b := by
    rw [Fintype.sum_sum_type]
    simp [cyclicMatrix, sum_fiber]
    omega
  low_entry b c := by
    cases c with
    | inl c => exact fiber_le_one (residue_row_injective ht hrt (b.val * r)) c
    | inr c => simp [cyclicMatrix]
  capacity c := by
    rw [Fintype.sum_sum_type]
    cases c with
    | inl c =>
      simp only [cyclicMatrix, Finset.sum_add_distrib, Fintype.sum_ite_eq', sum_cyclic_high]
      have h := sum_cyclic_low_le ht hsize c
      omega
    | inr c =>
      simp [cyclicMatrix]
      omega

private def oneMatrix (k : ℕ) : Rows k 1 → Cols k 1 0 → ℕ
  | .inl _, .inl _ => k + 1
  | .inl _, .inr c => if c.val = 0 then 0 else 1
  | .inr _, .inl _ => 0
  | .inr _, .inr _ => 1

/-- Exact t=1 construction, with k ordinary colors and one special color. -/
private def oneWitness (k : ℕ) (hk : 2 ≤ k) : Witness k 1 0 where
  matrix := oneMatrix k
  high_sum a := by
    rw [Fintype.sum_sum_type]
    have hsum : ∑ c : Fin (k - 0), (if c.val = 0 then 0 else 1 : ℕ) = k - 1 := by
      let zero : Fin (k - 0) := ⟨0, by omega⟩
      have hzero (c : Fin (k - 0)) : c.val = 0 ↔ c = zero := by
        constructor
        · intro h; exact Fin.ext h
        · intro h; simp [h, zero]
      simp_rw [hzero]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ zero)]
      rw [ite_eq_left rfl, add_zero]
      calc
        (∑ x ∈ univ.erase zero, if x = zero then 0 else 1 : ℕ) =
            ∑ x ∈ univ.erase zero, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact ite_eq_right (Finset.ne_of_mem_erase hx)
        _ = k - 1 := by simp
    simp only [oneMatrix, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      one_nsmul]
    omega
  high_heavy a := rfl
  high_other a c hc := by
    cases c with
    | inl c => exact (hc (congrArg Sum.inl (Subsingleton.elim c a))).elim
    | inr c => simp [oneMatrix]; split <;> omega
  low_sum b := by
    rw [Fintype.sum_sum_type]
    simp [oneMatrix]
  low_entry b c := by cases c <;> simp [oneMatrix]
  capacity c := by
    rw [Fintype.sum_sum_type]
    cases c with
    | inl c => simp [oneMatrix]; omega
    | inr c => simp [oneMatrix]; split <;> omega

/-- Quotient parameter used by the cyclic construction. -/
def rParam (k t : ℕ) : ℕ := k * t / (2 * k - t)

/-- Number of colors beyond k. -/
def sParam (k t : ℕ) : ℕ := t - rParam k t

private theorem rParam_lt {k t : ℕ} (ht : 0 < t) (htk : t < k) :
    rParam k t < t := by
  unfold rParam
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  calc
    k * t < (2 * k - t) * t := Nat.mul_lt_mul_of_pos_right (by omega) ht
    _ = t * (2 * k - t) := Nat.mul_comm _ _

private theorem rParam_pos {k t : ℕ} (ht : 2 ≤ t) (htk : t < k) :
    0 < rParam k t := by
  change 1 ≤ k * t / (2 * k - t)
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  calc
    1 * (2 * k - t) ≤ k * 2 := by omega
    _ ≤ k * t := Nat.mul_le_mul_left _ ht

private theorem rParam_one {k : ℕ} (hk : 2 ≤ k) : rParam k 1 = 0 := by
  unfold rParam
  exact Nat.div_eq_of_lt (by omega)

private theorem rParam_capacity {k t : ℕ} (ht : 0 < t) (htk : t < k) :
    (2 * (k - t)) * rParam k t ≤ (k - rParam k t) * t := by
  let r := rParam k t
  have hrk : r ≤ k := le_trans (rParam_lt ht htk).le htk.le
  have hprod : r * (2 * k - t) ≤ k * t := Nat.div_mul_le_self _ _
  have hn : 2 * k - t = t + 2 * (k - t) := by omega
  rw [hn, Nat.mul_add, Nat.mul_comm r (2 * (k - t))] at hprod
  change (2 * (k - t)) * r ≤ (k - r) * t
  rw [Nat.sub_mul]
  omega

/-- Uniform multiplicity witness for every admissible pair, including t=1. -/
def witness (k t : ℕ) (ht : 0 < t) (htk : t < k) : Witness k t (rParam k t) := by
  by_cases h : t = 1
  · subst t
    simpa only [rParam_one (by omega : 2 ≤ k)] using oneWitness k (by omega)
  · exact cyclicWitness k t (rParam k t) ht htk (rParam_pos (by omega) htk)
      (rParam_lt ht htk).le (rParam_capacity ht htk)

/-- The surplus is exactly the ceiling in the published lower bound. -/
theorem sParam_ceiling {k t : ℕ} (ht : 0 < t) (htk : t < k) :
    (sParam k t : ℤ) = ⌈((t * (k - t) : ℕ) : ℚ) / ((2 * k - t : ℕ) : ℚ)⌉ := by
  have hden : ((2 * k - t : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * k - t ≠ 0)
  have heq : ((t * (k - t) : ℕ) : ℚ) / ((2 * k - t : ℕ) : ℚ) =
      (t : ℚ) - ((k * t : ℕ) : ℚ) / ((2 * k - t : ℕ) : ℚ) := by
    field_simp
    push_cast [Nat.cast_sub htk.le, Nat.cast_sub (show t ≤ 2 * k by omega)]
    ring
  rw [heq, sub_eq_neg_add, Int.ceil_add_natCast, Int.ceil_neg, Rat.floor_natCast_div_natCast]
  unfold sParam
  rw [Nat.cast_sub (rParam_lt ht htk).le]
  unfold rParam
  rw [Int.natCast_div]
  omega

theorem row_card {k t : ℕ} (htk : t < k) : Fintype.card (Rows k t) = 2 * k - t := by
  simp [Rows]
  omega

theorem col_card {k t : ℕ} (ht : 0 < t) (htk : t < k) :
    Fintype.card (Cols k t (rParam k t)) = k + sParam k t := by
  have hr := rParam_lt ht htk
  simp [Cols, sParam]
  omega

/-- Total multiplicity is exactly 2k². -/
private theorem total_sum {k t r : ℕ} (w : Witness k t r) (htk : t < k) :
    ∑ x, ∑ c, w.matrix x c = 2 * k * k := by
  rw [Fintype.sum_sum_type]
  simp [w.high_sum, w.low_sum]
  calc
    t * (2 * k) + 2 * (k - t) * k = 2 * k * (t + (k - t)) := by ring
    _ = 2 * k * k := by rw [show t + (k - t) = k by omega]

/-- Every row respects capacity, as required for regular padding. -/
private theorem Witness.row_capacity {k t r : ℕ} (w : Witness k t r) (x : Rows k t) :
    ∑ c, w.matrix x c ≤ 2 * k := by
  cases x with
  | inl a => rw [w.high_sum]
  | inr b => rw [w.low_sum]; omega

/-- The natural multiplicities can be passed directly to integer matrix padding. -/
def Witness.intMatrix {k t r : ℕ} (w : Witness k t r) :
    Rows k t → Cols k t r → ℤ := fun x c => w.matrix x c

theorem Witness.intMatrix_nonneg {k t r : ℕ} (w : Witness k t r) (x c) :
    0 ≤ w.intMatrix x c := Int.natCast_nonneg _

theorem Witness.intMatrix_row {k t r : ℕ} (w : Witness k t r) (x) :
    ∑ c, w.intMatrix x c ≤ (2 * k : ℤ) := by
  unfold Witness.intMatrix
  rw [← Nat.cast_sum]
  exact_mod_cast w.row_capacity x

theorem Witness.intMatrix_col {k t r : ℕ} (w : Witness k t r) (c) :
    ∑ x, w.intMatrix x c ≤ (2 * k : ℤ) := by
  unfold Witness.intMatrix
  rw [← Nat.cast_sum]
  exact_mod_cast w.capacity c

theorem Witness.intMatrix_total {k t r : ℕ} (w : Witness k t r) (htk : t < k) :
    ∑ x, ∑ c, w.intMatrix x c = (2 * k : ℤ) * k := by
  unfold Witness.intMatrix
  simp_rw [← Nat.cast_sum]
  exact_mod_cast total_sum w htk

theorem row_card_ge {k t : ℕ} (htk : t < k) : k ≤ Fintype.card (Rows k t) := by
  rw [row_card htk]
  omega

theorem col_card_ge {k t : ℕ} (ht : 0 < t) (htk : t < k) :
    k ≤ Fintype.card (Cols k t (rParam k t)) := by
  rw [col_card ht htk]
  omega

/-- Nonzero local multiplicities are all 1 modulo k. -/
theorem Witness.entry_mod {k t r : ℕ} (w : Witness k t r) (hk : 2 ≤ k)
    (x : Rows k t) (c : Cols k t r) (h : 0 < w.matrix x c) :
    w.matrix x c % k = 1 := by
  cases x with
  | inl a =>
    by_cases hc : c = Sum.inl a
    · subst c
      rw [w.high_heavy, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
    · have hle := w.high_other a c hc
      rw [show w.matrix (.inl a) c = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < k)]
  | inr b =>
    have hle := w.low_entry b c
    rw [show w.matrix (.inr b) c = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < k)]

end GuoWu52
