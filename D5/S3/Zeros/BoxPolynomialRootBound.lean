/- GID: D5/S3/Zeros/BoxPolynomialRootBound
   generality: G
   mirror-B: D5/B/S3/Zeros/BoxPolynomialRootBound
   mirror-E: none(waiver:escape-witness)
   anchors: [mathlib/module/Mathlib.Analysis.Complex.Polynomial.Basic]
   utility: none
   digest: A uniform bound on the ordinates of box-polynomial roots. -/

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! The partition-sum box polynomial and its uniform root-ordinate bound. -/

open Polynomial
open scoped BigOperators ComplexConjugate Nat

noncomputable section

namespace D5.S3.Zeros.BoxPolynomialRootBound

/-- The recurrence and initial data of arXiv:1708.09804v1, Proposition 2.4. -/
private def box : ℕ → ℕ → ℂ[X]
  | m, 0 => X ^ m
  | 0, _ + 1 => 1
  | m + 1, n + 1 => X * box m (n + 1) + taylor 1 (box (m + 1) n)
termination_by m n => m + n

private def forward (p : ℂ[X]) : ℂ[X] := taylor 1 p - p

private def iterateForward : ℕ → ℂ[X] → ℂ[X]
  | 0, p => p
  | n + 1, p => forward (iterateForward n p)

private theorem box_zero_left (n : ℕ) : box 0 n = 1 := by cases n <;> simp [box]

private theorem forward_add (p q : ℂ[X]) : forward (p + q) = forward p + forward q := by
  simp only [forward, map_add]
  ring

private theorem forward_C_mul (a : ℂ) (p : ℂ[X]) :
    forward (C a * p) = C a * forward p := by
  simp [forward, taylor_mul, mul_sub]

private theorem forward_X_mul (p : ℂ[X]) :
    forward (X * p) = X * forward p + taylor 1 p := by
  simp [forward, taylor_mul]
  ring

private theorem forward_taylor (a : ℂ) (p : ℂ[X]) :
    forward (taylor a p) = taylor a (forward p) := by
  apply Polynomial.funext
  intro x
  simp only [forward, eval_sub, map_sub, taylor_eval]
  rw [add_right_comm x 1 a]

/-- The finite-difference commutation rule of Lemma 2.5, at positive order. -/
private theorem iterateForward_X_mul (n : ℕ) (p : ℂ[X]) :
    iterateForward (n + 1) (X * p) =
      X * iterateForward (n + 1) p + C (↑(n + 1) : ℂ) * taylor 1 (iterateForward n p) := by
  induction n with
  | zero => simpa [iterateForward] using forward_X_mul p
  | succ n ih =>
    rw [iterateForward.eq_2, ih, forward_add, forward_X_mul, forward_C_mul, forward_taylor]
    change X * forward (iterateForward (n + 1) p) + taylor 1 (iterateForward (n + 1) p) +
      C (↑(n + 1) : ℂ) * taylor 1 (iterateForward (n + 1) p) =
      X * forward (iterateForward (n + 1) p) +
        C (↑((n + 1) + 1) : ℂ) * taylor 1 (iterateForward (n + 1) p)
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private theorem iterateForward_self (n : ℕ) :
    iterateForward n (X ^ n) = C (↑(Nat.factorial n) : ℂ) := by
  induction n with
  | zero => simp [iterateForward]
  | succ n ih =>
    rw [pow_succ', iterateForward_X_mul, iterateForward.eq_2, ih]
    rw [show Nat.factorial (n + 1) = (n + 1) * Nat.factorial n from Nat.factorial_succ n,
      Nat.cast_mul, map_mul]
    simp only [forward, taylor_C, sub_self, mul_zero, zero_add]

private theorem factorial_ne_zero (n : ℕ) : (↑(Nat.factorial n) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- Theorem 2.6, with division by the factorial expressed as scalar multiplication. -/
private theorem box_eq_forward (m n : ℕ) :
    box m n = C (↑(Nat.factorial n) : ℂ)⁻¹ * iterateForward n (X ^ (m + n)) := by
  induction m, n using box.induct with
  | case1 m => simp [box, iterateForward]
  | case2 n =>
    rw [box_zero_left, zero_add, iterateForward_self, ← map_mul]
    rw [inv_mul_cancel₀ (factorial_ne_zero _), map_one]
  | case3 m n ih₁ ih₂ =>
    rw [box, ih₁, ih₂]
    have hpow : (X : ℂ[X]) ^ (m + 1 + (n + 1)) = X * X ^ (m + (n + 1)) := by
      rw [show m + 1 + (n + 1) = (m + (n + 1)) + 1 by omega, pow_succ']
    rw [hpow, iterateForward_X_mul]
    rw [show m + 1 + n = m + (n + 1) by omega]
    simp only [taylor_mul, taylor_C, mul_add]
    have hfac : (↑(Nat.factorial (n + 1)) : ℂ)⁻¹ * (↑(n + 1) : ℂ) = (↑(Nat.factorial n) : ℂ)⁻¹ := by
      simp only [Nat.factorial_succ, Nat.cast_mul]
      field_simp [factorial_ne_zero n, show (↑(n + 1) : ℂ) ≠ 0 by exact_mod_cast n.succ_ne_zero]
    calc
      _ = C (↑(Nat.factorial (n + 1)) : ℂ)⁻¹ * (X * iterateForward (n + 1) (X ^ (m + (n + 1)))) +
          (C (↑(Nat.factorial (n + 1)) : ℂ)⁻¹ * C (↑(n + 1) : ℂ)) *
            taylor 1 (iterateForward n (X ^ (m + (n + 1)))) := by
        rw [← map_mul, hfac]
        ring
      _ = _ := by ring

/-- Translating the source line to the imaginary axis. -/
private def centered (m n : ℕ) : ℂ[X] := taylor (-(n : ℂ) / 2) (box m n)

private def central (p : ℂ[X]) : ℂ[X] := taylor (1 / 2) p - taylor (-1 / 2) p

private theorem centered_zero (m : ℕ) : centered m 0 = X ^ m := by
  simp [centered, box]

private theorem box_forward_succ (m n : ℕ) :
    box m (n + 1) = C ((↑(n + 1) : ℂ)⁻¹) * forward (box (m + 1) n) := by
  rw [box_eq_forward m (n + 1), box_eq_forward (m + 1) n, forward_C_mul, ← mul_assoc, ← map_mul]
  rw [show m + 1 + n = m + (n + 1) by omega]
  simp only [iterateForward.eq_2, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
  ring

private theorem centered_succ (m n : ℕ) :
    centered m (n + 1) = C ((↑(n + 1) : ℂ)⁻¹) * central (centered (m + 1) n) := by
  rw [centered, box_forward_succ, taylor_mul, taylor_C]
  congr 1
  apply Polynomial.funext
  intro x
  simp only [central, centered, forward, eval_sub, taylor_eval, Nat.cast_succ]
  have h₁ : x + (-(↑n + 1 : ℂ) / 2) + 1 = x + 1 / 2 + (-(n : ℂ) / 2) := by ring
  have h₂ : x + (-(↑n + 1 : ℂ) / 2) = x + -1 / 2 + (-(n : ℂ) / 2) := by ring
  rw [h₁, h₂]

/-- The weakly decreasing, zero-padded partitions in Definition 2.1. -/
private def Fits (m n : ℕ) (l : List ℕ) : Prop :=
  l.length = m ∧ l.Pairwise (fun a b => b ≤ a) ∧ ∀ a ∈ l, a ≤ n

private def partitions : ℕ → ℕ → List (List ℕ)
  | m, 0 => [List.replicate m 0]
  | 0, _ + 1 => [[]]
  | m + 1, n + 1 =>
    (partitions m (n + 1)).map (fun l => l ++ [0]) ++
      (partitions (m + 1) n).map (List.map Nat.succ)
termination_by m n => m + n

private theorem fits_append_zero (m n : ℕ) (l : List ℕ) :
    Fits (m + 1) n (l ++ [0]) ↔ Fits m n l := by
  simp [Fits, List.pairwise_append, List.mem_append, or_imp, forall_and]

private theorem fits_shift (m n : ℕ) (l : List ℕ) :
    Fits m (n + 1) (l.map Nat.succ) ↔ Fits m n l := by
  simp [Fits, List.pairwise_map]

private theorem last_zero_or_shift (m n : ℕ) (l : List ℕ) (h : Fits (m + 1) (n + 1) l) :
    (∃ s, Fits m (n + 1) s ∧ s ++ [0] = l) ∨
    (∃ s, Fits (m + 1) n s ∧ s.map Nat.succ = l) := by
  induction l using List.reverseRecOn with
  | nil => simp [Fits] at h
  | append_singleton l a _ =>
    by_cases ha : a = 0
    · subst a
      exact Or.inl ⟨l, (fits_append_zero _ _ _).mp h, rfl⟩
    · have hpos : ∀ b ∈ l ++ [a], b ≠ 0 := by
        intro b hb hb0
        rcases List.mem_append.mp hb with hb | hb
        · have hab := (List.pairwise_append.mp h.2.1).2.2 b hb a (by simp)
          omega
        · have hba : b = a := List.mem_singleton.mp hb
          omega
      have hl : ((l ++ [a]).map Nat.pred).map Nat.succ = l ++ [a] := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id (l ++ [a])]
        exact List.map_congr_left (fun b hb => Nat.succ_pred_eq_of_ne_zero (hpos b hb))
      exact Or.inr ⟨_, (fits_shift _ _ _).mp (hl.symm ▸ h), hl⟩

private theorem mem_partitions (m n : ℕ) (l : List ℕ) :
    l ∈ partitions m n ↔ Fits m n l := by
  induction m, n using partitions.induct generalizing l with
  | case1 m =>
    simp only [partitions, List.mem_singleton, List.eq_replicate_iff, Fits, Nat.le_zero]
    constructor
    · rintro ⟨hlen, hzero⟩
      refine ⟨hlen, ?_, hzero⟩
      have he : l = List.replicate m 0 := List.eq_replicate_iff.mpr ⟨hlen, hzero⟩
      rw [he]
      exact List.pairwise_replicate.mpr (Or.inr (le_refl 0))
    · exact fun h => ⟨h.1, h.2.2⟩
  | case2 n =>
    cases l <;> simp [Fits, partitions]
  | case3 m n ih₁ ih₂ =>
    simp only [partitions, List.mem_append, List.mem_map, ih₁, ih₂]
    refine ⟨?_, last_zero_or_shift m n l⟩
    rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact (fits_append_zero _ _ _).mpr hs
    · exact (fits_shift _ _ _).mpr hs

private theorem partitions_nodup (m n : ℕ) : (partitions m n).Nodup := by
  induction m, n using partitions.induct with
  | case1 m => simp [partitions]
  | case2 n => simp [partitions]
  | case3 m n ih₁ ih₂ =>
    rw [partitions]
    apply List.Nodup.append
    · exact ih₁.map (fun _ _ h => List.append_cancel_right h)
    · exact ih₂.map (List.map_injective_iff.mpr Nat.succ_injective)
    · rw [List.disjoint_left]
      intro l hzero hshift
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hzero
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hshift
      have h : 0 ∈ b.map Nat.succ := by rw [hb]; simp
      simp at h

private theorem fits_finite (m n : ℕ) : {l : List ℕ | Fits m n l}.Finite :=
  (partitions m n).finite_toSet.subset (fun _ hl => (mem_partitions m n _).2 hl)

private def partitionWeight (l : List ℕ) : ℂ[X] :=
  (l.map (fun a : ℕ => X + C (a : ℂ))).prod

/-- The sum over each of the bounded partitions, with the factors of Definition 2.1. -/
def partitionPolynomial (m n : ℕ) : ℂ[X] :=
  ∑ l ∈ (fits_finite m n).toFinset, partitionWeight l

private def partitionListSum (m n : ℕ) : ℂ[X] :=
  ((partitions m n).map partitionWeight).sum

private theorem partitionPolynomial_eq_listSum (m n : ℕ) :
    partitionPolynomial m n = partitionListSum m n := by
  let s : Finset (List ℕ) := ⟨(partitions m n : Multiset (List ℕ)), partitions_nodup m n⟩
  have hs : (fits_finite m n).toFinset = s := by
    ext l
    rw [Set.Finite.mem_toFinset]
    exact (mem_partitions m n l).symm
  unfold partitionPolynomial
  rw [hs]
  rfl

private theorem partitionWeight_shift (l : List ℕ) :
    partitionWeight (l.map Nat.succ) = taylor 1 (partitionWeight l) := by
  induction l with
  | nil => simp [partitionWeight]
  | cons a l ih =>
    change (X + C (↑a.succ : ℂ)) * partitionWeight (l.map Nat.succ) =
      taylor 1 ((X + C (↑a : ℂ)) * partitionWeight l)
    rw [ih]
    simp only [taylor_mul, map_add, taylor_X, taylor_C, Nat.cast_succ, map_add, map_one]
    ring

/-- Exact identification of the original partition sum with Proposition 2.4. -/
private theorem partitionListSum_eq_box (m n : ℕ) : partitionListSum m n = box m n := by
  induction m, n using partitions.induct with
  | case1 m =>
    simp only [partitionListSum, partitions.eq_1, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, partitionWeight, List.map_replicate, Nat.cast_zero, map_zero,
      List.prod_replicate, box.eq_1]
  | case2 n => simp [partitionListSum, partitionWeight, partitions, box]
  | case3 m n ih₁ ih₂ =>
    have hz (l : List ℕ) : partitionWeight (l ++ [0]) = X * partitionWeight l := by
      simp [partitionWeight, List.prod_append, mul_comm]
    have hzero : ((partitions m (n + 1)).map (fun l => partitionWeight (l ++ [0]))).sum =
        X * partitionListSum m (n + 1) := by
      simp only [hz, partitionListSum, List.sum_map_mul_left]
    have hsucc :
        ((partitions (m + 1) n).map (fun l => partitionWeight (l.map Nat.succ))).sum =
          taylor 1 (partitionListSum (m + 1) n) := by
      simp only [partitionWeight_shift, partitionListSum]
      simpa only [List.map_map, Function.comp_def] using
        (List.sum_hom ((partitions (m + 1) n).map partitionWeight) (taylor (1 : ℂ)))
    rw [box, ← ih₁, ← ih₂]
    conv_lhs =>
      simp only [partitionListSum, partitions.eq_3, List.map_append, List.sum_append,
        List.map_map, Function.comp_apply]
    exact congrArg₂ (· + ·) hzero hsucc

/-- The two translations cancel in the top coefficient. -/
private theorem central_natDegree_le (p : ℂ[X]) {d : ℕ} (hd : p.natDegree ≤ d + 1) :
    (central p).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  have ht : ∀ a : ℂ, (taylor a p).coeff k = p.coeff k := by
    intro a
    rcases eq_or_lt_of_le (show p.natDegree ≤ k by omega) with h | h
    · rw [← h, coeff_taylor_natDegree, coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa using h), coeff_eq_zero_of_natDegree_lt h]
  simp [central, ht]

private theorem central_coeff (p : ℂ[X]) {k j : ℕ} (h : p.natDegree ≤ k + j) :
    (central p).coeff k =
      (∑ i ∈ Finset.range (j + 1),
        ((i + k).choose k : ℂ) * p.coeff (i + k) * (1 / 2 : ℂ) ^ i) -
      (∑ i ∈ Finset.range (j + 1),
        ((i + k).choose k : ℂ) * p.coeff (i + k) * (-1 / 2 : ℂ) ^ i) := by
  simp only [central, coeff_sub, taylor_coeff]
  have hn : (hasseDeriv k p).natDegree < j + 1 :=
    (natDegree_hasseDeriv_le p k).trans_lt (by omega)
  rw [eval_eq_sum_range' hn, eval_eq_sum_range' hn]
  simp only [hasseDeriv_coeff]

private theorem central_coeff_top (p : ℂ[X]) {m : ℕ} (h : p.natDegree ≤ m + 1) :
    (central p).coeff m = (↑m + 1) * p.coeff (m + 1) := by
  rw [central_coeff p h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one, Nat.choose_self, Nat.cast_one, one_mul, Nat.add_comm 1 m,
    show (m + 1).choose m = m + 1 by rw [Nat.choose_symm_add, Nat.choose_one_right],
    Nat.cast_add]
  ring

private theorem central_coeff_next (p : ℂ[X]) {m : ℕ} (h : p.natDegree ≤ m + 2) :
    (central p).coeff m = (↑m + 1) * p.coeff (m + 1) := by
  rw [central_coeff p h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one, Nat.choose_self, Nat.cast_one, one_mul, Nat.add_comm 1 m, Nat.add_comm 2 m,
    show (m + 1).choose m = m + 1 by rw [Nat.choose_symm_add, Nat.choose_one_right]]
  push_cast
  ring

private theorem central_coeff_second (p : ℂ[X]) {m : ℕ} (h : p.natDegree ≤ m + 3) :
    (central p).coeff m = (↑m + 1) * p.coeff (m + 1) +
      ((m + 3).choose 3 : ℂ) * p.coeff (m + 3) / 4 := by
  rw [central_coeff p h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one, Nat.choose_self, Nat.cast_one, one_mul, Nat.add_comm 1 m, Nat.add_comm 2 m,
    Nat.add_comm 3 m, show (m + 3).choose m = (m + 3).choose 3 from Nat.choose_symm_add,
    show (m + 1).choose m = m + 1 by rw [Nat.choose_symm_add, Nat.choose_one_right]]
  push_cast
  ring

private theorem choose_step (m n : ℕ) :
    (↑n + 1 : ℂ) * ((m + (n + 1)).choose m : ℂ) =
      (↑m + 1) * ((m + 1 + n).choose (m + 1) : ℂ) := by
  have h := Nat.choose_succ_right_eq (m + (n + 1)) m
  have he : m + (n + 1) - m = n + 1 := by omega
  rw [he] at h
  rw [← show m + (n + 1) = m + 1 + n by omega]
  exact_mod_cast (mul_comm _ _).trans (h.symm.trans (mul_comm _ _))

private theorem choose_three (m : ℕ) :
    ((m + 3).choose 3 : ℂ) = (↑m + 3) * (↑m + 2) * (↑m + 1) / 6 := by
  have h₁ := Nat.choose_one_right (m + 3)
  have h₂ := Nat.choose_succ_right_eq (m + 3) 1
  have h₃ := Nat.choose_succ_right_eq (m + 3) 2
  rw [show m + 3 - 1 = m + 2 by omega, h₁] at h₂
  rw [show m + 3 - 2 = m + 1 by omega] at h₃
  have h₂' : ((m + 3).choose 2 : ℂ) * 2 = (↑m + 3) * (↑m + 2) := by exact_mod_cast h₂
  have h₃' : ((m + 3).choose 3 : ℂ) * 3 = ((m + 3).choose 2 : ℂ) * (↑m + 1) := by
    exact_mod_cast h₃
  calc
    _ = (((m + 3).choose 3 : ℂ) * 3 * 2) / 6 := by ring
    _ = (((m + 3).choose 2 : ℂ) * 2) * (↑m + 1) / 6 := by rw [h₃']; ring
    _ = _ := by rw [h₂']

private theorem centered_degree_top (m n : ℕ) :
    (centered m n).natDegree = m ∧ (centered m n).coeff m = ((m + n).choose m : ℂ) := by
  induction n generalizing m with
  | zero => simp [centered_zero]
  | succ n ih =>
    have hd := (ih (m + 1)).1
    have hc : (centered m (n + 1)).coeff m = ((m + (n + 1)).choose m : ℂ) := by
      rw [centered_succ, coeff_C_mul, central_coeff_top _ hd.le, (ih (m + 1)).2]
      have hn : (↑(n + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
      rw [eq_comm, eq_inv_mul_iff_mul_eq₀ hn, Nat.cast_add, Nat.cast_one, choose_step]
    refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_, hc⟩
    · rw [centered_succ]
      exact (natDegree_C_mul_le _ _).trans (central_natDegree_le _ hd.le)
    · rw [hc]
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'

private theorem centered_ne_zero (m n : ℕ) : centered m n ≠ 0 := by
  intro h
  have hcoeff := (centered_degree_top m n).2
  rw [h, coeff_zero] at hcoeff
  exact (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : m ≤ m + n)).ne' :
    (((m + n).choose m : ℕ) : ℂ) ≠ 0) hcoeff.symm

private theorem centered_leadingCoeff (m n : ℕ) :
    (centered m n).leadingCoeff = ((m + n).choose m : ℂ) := by
  rw [leadingCoeff, (centered_degree_top m n).1, (centered_degree_top m n).2]

private theorem centered_coeff_one_below (m n : ℕ) : (centered (m + 1) n).coeff m = 0 := by
  induction n generalizing m with
  | zero => simp [centered_zero, coeff_X_pow]
  | succ n ih =>
    have hd : (centered (m + 1 + 1) n).natDegree ≤ m + 2 :=
      (centered_degree_top _ _).1.le
    rw [centered_succ, coeff_C_mul, central_coeff_next _ hd, ih (m + 1), mul_zero, mul_zero]

/-- The coefficient two places below the leading term, before dividing by it. -/
private theorem centered_coeff_two_below (m n : ℕ) :
    (centered (m + 2) n).coeff m =
      (centered (m + 2) n).leadingCoeff * ((n : ℂ) * (↑m + 2) * (↑m + 1) / 24) := by
  induction n generalizing m with
  | zero =>
    simp [centered_zero, coeff_X_pow]
  | succ n ih =>
    have hd : (centered (m + 2 + 1) n).natDegree ≤ m + 3 :=
      (centered_degree_top _ _).1.le
    rw [centered_leadingCoeff]
    conv_lhs => rw [centered_succ (m + 2) n, coeff_C_mul, central_coeff_second _ hd, ih (m + 1)]
    simp only [centered_leadingCoeff, (centered_degree_top (m + 3) n).2,
      show m + 1 + 2 = m + 3 by omega]
    rw [choose_three]
    have hn : (↑(n + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
    rw [eq_comm, eq_inv_mul_iff_mul_eq₀ hn]
    have hs' : (↑(n + 1) : ℂ) * ((m + 2 + (n + 1)).choose (m + 2) : ℂ) =
        (↑m + 3) * ((m + 3 + n).choose (m + 3) : ℂ) := by
      calc
        _ = (↑(m + 2) + 1 : ℂ) * ((m + 3 + n).choose (m + 3) : ℂ) := by
          simpa only [Nat.cast_add, Nat.cast_one] using choose_step (m + 2) n
        _ = _ := by push_cast; ring
    rw [← mul_assoc, hs']
    push_cast
    ring

private theorem normSq_shift (x r : ℂ) (a : ℝ) (hr : r.re = 0) :
    Complex.normSq (x + (a : ℂ) - r) = (x.re + a)^2 + (x.im - r.im)^2 := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re, hr,
    sub_zero, Complex.sub_im, Complex.add_im, Complex.ofReal_im, add_zero]
  ring

/-- A central difference of a positive-degree polynomial with imaginary roots has
all its roots on the imaginary axis. -/
private theorem central_root_re {p : ℂ[X]} (hd : 0 < p.natDegree)
    (hp : ∀ r ∈ p.roots, (r : ℂ).re = 0) {x : ℂ} (hx : (central p).eval x = 0) :
    x.re = 0 := by
  have hsplit : p.Splits := IsAlgClosed.splits _
  have hcount : 0 < p.roots.card := by rwa [← hsplit.natDegree_eq_card_roots]
  have hlead : p.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hd)
  have ev (z : ℂ) : p.eval z =
      p.leadingCoeff * (p.roots.map (fun r : ℂ => z - r)).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hsplit.natDegree_eq_card_roots.symm]
    simp [eval_multiset_prod, Multiset.map_map]
  have h := sub_eq_zero.mp (show p.eval (x + 1 / 2) - p.eval (x + -1 / 2) = 0 by
    simpa only [central, eval_sub, taylor_eval] using hx)
  rw [ev, ev, mul_right_inj' hlead] at h
  have hprod := congrArg Complex.normSq h
  rw [← Multiset.prod_hom' _ Complex.normSq, ← Multiset.prod_hom' _ Complex.normSq] at hprod
  have hs : p.roots ≠ 0 := by
    intro hs
    simp [hs] at hcount
  have ltProd (a b : ℂ)
      (hlt : ∀ r ∈ p.roots, Complex.normSq (a - r) < Complex.normSq (b - r)) :
      (p.roots.map (fun r => Complex.normSq (a - r))).prod <
        (p.roots.map (fun r => Complex.normSq (b - r))).prod := by
    by_cases ha : ∀ r ∈ p.roots, 0 < Complex.normSq (a - r)
    · exact Multiset.prod_map_lt_prod_map hs _ _ ha hlt
    · push Not at ha
      obtain ⟨r, hr, hra⟩ := ha
      have hzero : (p.roots.map (fun r => Complex.normSq (a - r))).prod = 0 :=
        Multiset.prod_eq_zero_iff.mpr (Multiset.mem_map.mpr
          ⟨r, hr, le_antisymm hra (Complex.normSq_nonneg _)⟩)
      rw [hzero]
      apply Multiset.prod_pos
      intro y hy
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
      exact (Complex.normSq_nonneg _).trans_lt (hlt r hr)
  by_contra hxne
  have plus : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
  have minus : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by simp
  rcases lt_or_gt_of_ne hxne with hxneg | hxpos
  · have hstrict := ltProd (x + 1 / 2) (x + -1 / 2) (fun r hr => by
      rw [plus, minus, normSq_shift x r _ (hp r hr), normSq_shift x r _ (hp r hr)]
      nlinarith)
    exact hstrict.ne hprod
  · have hstrict := ltProd (x + -1 / 2) (x + 1 / 2) (fun r hr => by
      rw [plus, minus, normSq_shift x r _ (hp r hr), normSq_shift x r _ (hp r hr)]
      nlinarith)
    exact hstrict.ne hprod.symm

private theorem centered_root_re (m n : ℕ) (x : ℂ) (hx : (centered m n).eval x = 0) :
    x.re = 0 := by
  induction n generalizing m x with
  | zero =>
    rw [centered_zero, eval_pow, eval_X] at hx
    have hx' : x = 0 := (pow_eq_zero_iff'.mp hx).1
    simp [hx']
  | succ n ih =>
    have hc : (↑(n + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
    rw [centered_succ, eval_mul, eval_C, mul_eq_zero] at hx
    refine central_root_re (by rw [(centered_degree_top (m + 1) n).1]; omega) ?_
      (hx.resolve_left (inv_ne_zero hc))
    intro r hr
    exact ih (m + 1) r ((mem_roots (centered_ne_zero _ _)).mp hr)

private theorem centered_eval_translate (m n : ℕ) (z : ℂ) :
    (centered m n).eval (z + (n : ℂ) / 2) = (box m n).eval z := by
  rw [centered, taylor_eval]
  congr 1
  ring

private theorem map_conj_centered (m n : ℕ) :
    (centered m n).map (starRingEnd ℂ) = centered m n := by
  induction n generalizing m with
  | zero => simp [centered_zero]
  | succ n ih =>
    rw [centered_succ]
    simp only [central, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, map_taylor,
      ih, map_inv₀, map_natCast, map_div₀, map_one, map_ofNat, map_neg]

/-- Conjugation preserves the full root multiset, including multiplicities. -/
private theorem centered_roots_conj (m n : ℕ) :
    (centered m n).roots.map (starRingEnd ℂ) = (centered m n).roots := by
  rw [← (IsAlgClosed.splits (centered m n)).roots_map_of_injective
    (starRingEnd ℂ).injective, map_conj_centered]

private theorem newton_two (s : Multiset ℂ) :
    2 * s.esymm 2 = s.sum ^ 2 - (s.map (fun z : ℂ => z ^ 2)).sum := by
  induction s using Multiset.induction_on with
  | empty => norm_num [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons z s ih =>
    have h : (z ::ₘ s).esymm 2 = s.esymm 2 + z * s.sum := by
      simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one,
        Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
        Multiset.prod_cons, Multiset.prod_singleton]
      congr 1
      simpa only [id, Multiset.map_id'] using
        (Multiset.sum_map_mul_left (a := z) (s := s) (f := id))
    rw [h, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    linear_combination ih

private theorem sum_squares_eq_neg_re (s : Multiset ℂ) (h : ∀ z ∈ s, (z : ℂ).re = 0) :
    (s.map (fun z : ℂ => z.im ^ 2)).sum = -((s.map (fun z : ℂ => z ^ 2)).sum).re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re]
    rw [ih (fun r hr => h r (Multiset.mem_cons_of_mem hr))]
    simp only [pow_two, Complex.mul_re, hz]
    ring

private theorem centered_roots_card (m n : ℕ) : (centered m n).roots.card = m :=
  (IsAlgClosed.splits (centered m n)).natDegree_eq_card_roots.symm.trans
    (centered_degree_top m n).1

private theorem centered_root_sum (m n : ℕ) : (centered (m + 1) n).roots.sum = 0 := by
  let p := centered (m + 1) n
  have hp : p.Splits := IsAlgClosed.splits _
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (centered_ne_zero _ _)
  have h := hp.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  have hnext : p.nextCoeff = 0 := by
    change (if p.natDegree = 0 then 0 else p.coeff (p.natDegree - 1)) = 0
    rw [(centered_degree_top (m + 1) n).1]
    simpa using centered_coeff_one_below m n
  rw [hnext, eq_comm, mul_eq_zero] at h
  exact h.resolve_left (neg_ne_zero.mpr hlead)

/-- Sum over all centered roots, counted with multiplicity. -/
private theorem centered_ordinate_second_moment (m n : ℕ) :
    ((centered m n).roots.map (fun z : ℂ => z.im ^ 2)).sum =
      (n : ℝ) * (m : ℝ) * ((m : ℝ) - 1) / 12 := by
  cases m with
  | zero =>
    have h : (centered 0 n).roots = 0 :=
      Multiset.card_eq_zero.mp (centered_roots_card 0 n)
    simp [h]
  | succ m =>
    cases m with
    | zero =>
      have h := centered_root_sum 0 n
      have hc : (centered 1 n).roots.card = 1 := centered_roots_card 1 n
      obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp hc
      simp [hz] at h
      simp [hz, h]
    | succ m =>
      let p := centered (m + 2) n
      have hp : p.Splits := IsAlgClosed.splits _
      have hd : p.natDegree = m + 2 := (centered_degree_top _ _).1
      have hv := coeff_eq_esymm_roots_of_splits hp (k := m) (by rw [hd]; omega)
      rw [hd, show m + 2 - m = 2 by omega] at hv
      have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (centered_ne_zero _ _)
      have he : p.roots.esymm 2 = (n : ℂ) * (↑m + 2) * (↑m + 1) / 24 := by
        rw [show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one] at hv
        exact mul_left_cancel₀ hlead (hv.symm.trans (centered_coeff_two_below m n))
      have hsum : p.roots.sum = 0 := centered_root_sum (m + 1) n
      have hnewton := newton_two p.roots
      rw [hsum, he, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub] at hnewton
      rw [sum_squares_eq_neg_re p.roots (fun z hz =>
        centered_root_re _ _ z ((mem_roots (centered_ne_zero _ _)).mp hz)),
        ← Complex.neg_re, ← hnewton]
      have he' : (2 : ℂ) * ((n : ℂ) * (↑m + 2) * (↑m + 1) / 24) =
          ((↑n * (↑m + 2) * (↑m + 1) / 12 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [he', Complex.ofReal_re]
      push_cast
      ring

/-- A nonreal root and its distinct conjugate each contribute the same nonnegative square. -/
private theorem conjugate_pair_le_ordinate_sum (s : Multiset ℂ)
    (h : s.map (starRingEnd ℂ) = s) {z : ℂ} (hz : z ∈ s) :
    2 * z.im ^ 2 ≤ (s.map (fun r : ℂ => r.im ^ 2)).sum := by
  classical
  have hn (t : Multiset ℂ) : 0 ≤ (t.map (fun r : ℂ => r.im ^ 2)).sum := by
    apply Multiset.sum_nonneg
    intro r hr
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hr
    exact sq_nonneg _
  by_cases hi : z.im = 0
  · simpa [hi] using hn s
  have hne : conj z ≠ z := by
    intro he
    have him := congrArg Complex.im he
    rw [Complex.conj_im] at him
    exact hi (by linarith)
  have hc : conj z ∈ s := h ▸ Multiset.mem_map.mpr ⟨z, hz, rfl⟩
  have he : conj z ∈ s.erase z := (Multiset.mem_erase_of_ne hne).mpr hc
  let t := (s.erase z).erase (conj z)
  have hdecomp : s = z ::ₘ conj z ::ₘ t := by
    dsimp [t]
    rw [Multiset.cons_erase he, Multiset.cons_erase hz]
  rw [hdecomp, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
    Complex.conj_im, neg_sq]
  linarith [hn t]

/-- The squared ordinate bound, with the root transported to the centered polynomial. -/
private theorem box_root_im_sq_le (m n : ℕ) (z : ℂ) (hz : (box m n).eval z = 0) :
    z.im ^ 2 ≤ (n : ℝ) * (m : ℝ) * ((m : ℝ) - 1) / 24 := by
  let w := z + (n : ℂ) / 2
  have hwi : w.im = z.im := by
    have hs : (↑n / 2 : ℂ) = ((↑n / 2 : ℝ) : ℂ) := by simp
    change (z + (n : ℂ) / 2).im = z.im
    rw [hs, Complex.add_im, Complex.ofReal_im, add_zero]
  have hw : w ∈ (centered m n).roots :=
    (mem_roots (centered_ne_zero _ _)).mpr ((centered_eval_translate m n z).trans hz)
  have h := conjugate_pair_le_ordinate_sum _ (centered_roots_conj m n) hw
  rw [centered_ordinate_second_moment, hwi] at h
  linarith

/-- The universal form of Conjecture 9.7, with absolute constant 1 / sqrt 24. -/
private theorem box_root_im_abs_le (m n : ℕ) (z : ℂ) (hz : (box m n).eval z = 0) :
    |z.im| ≤ (m : ℝ) * Real.sqrt n / Real.sqrt 24 := by
  have h := box_root_im_sq_le m n z hz
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hle : (n : ℝ) * (m : ℝ) * ((m : ℝ) - 1) / 24 ≤
      (n : ℝ) * (m : ℝ) ^ 2 / 24 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (by positivity)
  have hs : ((m : ℝ) * Real.sqrt n / Real.sqrt 24) ^ 2 = (n : ℝ) * (m : ℝ) ^ 2 / 24 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24), mul_comm]
  apply le_of_not_gt
  intro hcontra
  have hp : 0 ≤ (m : ℝ) * Real.sqrt n / Real.sqrt 24 := by positivity
  have hlt := pow_lt_pow_left₀ hcontra hp (by decide : (2 : ℕ) ≠ 0)
  rw [hs, sq_abs] at hlt
  exact (h.trans hle).not_gt hlt

/-- One positive constant bounds the ordinates of all roots in Conjecture 9.7. -/
theorem conjecture_9_7 :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, ∀ z : ℂ, (partitionPolynomial m n).eval z = 0 →
      |z.im| ≤ C * (m : ℝ) * Real.sqrt n := by
  refine ⟨1 / Real.sqrt 24, by positivity, ?_⟩
  intro m n z hz
  rw [partitionPolynomial_eq_listSum, partitionListSum_eq_box] at hz
  simpa only [div_eq_mul_inv, one_mul, mul_left_comm, mul_comm, mul_assoc] using
    box_root_im_abs_le m n z hz

end D5.S3.Zeros.BoxPolynomialRootBound
