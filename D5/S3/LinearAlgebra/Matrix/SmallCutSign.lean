/- GID: D5/S3/LinearAlgebra/Matrix/SmallCutSign
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/SmallCutSign
   mirror-E: none(waiver:symbolic-cut-sign-criterion)
   anchors: []
   utility: none
   digest: Common strict off-diagonal signs from singleton and pair cuts of a zero-row-sum matrix. -/

import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Omega original. Uniform sign orientation for matrices that annihilate constants. -/

open scoped BigOperators Matrix

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.Matrix.SmallCutSign

variable {I K : Type*} [Fintype I] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The sign vector is positive on the indicated side of the cut. -/
noncomputable def cutVector (S : Finset I) (i : I) : K := by
  classical
  exact if i ∈ S then 1 else -1

/-- The response at a row multiplied by the sign of that row's input. -/
noncomputable def adjusted (A : Matrix I I K) (S : Finset I) (i : I) : K :=
  cutVector S i * (A *ᵥ cutVector S) i

/-- All distinct adjusted responses have strictly positive product. -/
def passes (A : Matrix I I K) (S : Finset I) : Prop :=
  ∀ i j : I, i ≠ j → 0 < adjusted A S i * adjusted A S j

/-- Every off-diagonal entry is strictly negative, or every one is strictly positive. -/
def commonStrictSign (A : Matrix I I K) : Prop :=
  (∀ i j : I, i ≠ j → A i j < 0) ∨ (∀ i j : I, i ≠ j → 0 < A i j)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem response_eq (A : Matrix I I K) (hA : ∀ i, ∑ j, A i j = 0)
    (S : Finset I) (i : I) :
    (A *ᵥ cutVector S) i = 2 * ∑ j ∈ S, A i j := by
  classical
  have split (j : I) :
      A i j * cutVector S j = (if j ∈ S then 2 * A i j else 0) - A i j := by
    by_cases hj : j ∈ S <;> simp [cutVector, hj, two_mul]
  rw [Matrix.mulVec, dotProduct]
  simp only [split, Finset.sum_sub_distrib, hA i, sub_zero, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.mul_sum]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem adjusted_mem (A : Matrix I I K) (hA : ∀ i, ∑ j, A i j = 0)
    (S : Finset I) (i : I) (hi : i ∈ S) :
    adjusted A S i = 2 * ∑ j ∈ S, A i j := by
  classical
  simp [adjusted, cutVector, hi, response_eq A hA]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem adjusted_not_mem (A : Matrix I I K) (hA : ∀ i, ∑ j, A i j = 0)
    (S : Finset I) (i : I) (hi : i ∉ S) :
    adjusted A S i = -(2 * ∑ j ∈ S, A i j) := by
  classical
  simp [adjusted, cutVector, hi, response_eq A hA]

private theorem column_signs (A : Matrix I I K) (hA : ∀ i, ∑ j, A i j = 0)
    (small : ∀ S : Finset I, S.Nonempty → S ≠ Finset.univ → S.card ≤ 2 → passes A S)
    {i j : I} (hij : i ≠ j) :
    (0 < A i i ∧ A j i < 0) ∨ (A i i < 0 ∧ 0 < A j i) := by
  classical
  have hs : ({i} : Finset I) ≠ Finset.univ := by
    intro he
    have hj : j ∈ ({i} : Finset I) := he.symm ▸ Finset.mem_univ j
    exact hij (Finset.mem_singleton.mp hj).symm
  have h := small {i} (Finset.singleton_nonempty i) hs (by simp) i j hij
  rw [adjusted_mem A hA _ _ (by simp), adjusted_not_mem A hA _ _ (by simp [hij.symm]),
    Finset.sum_singleton, Finset.sum_singleton] at h
  rcases mul_pos_iff.mp h with h | h
  · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem agree_on_diagonal (A : Matrix I I K) (hA : ∀ i, ∑ j, A i j = 0)
    (small : ∀ S : Finset I, S.Nonempty → S ≠ Finset.univ → S.card ≤ 2 → passes A S)
    {i j : I} (hij : i ≠ j) (hi : 0 < A i i) : 0 < A j j := by
  classical
  rcases column_signs A hA small hij.symm with hj | hj
  · exact hj.1
  have hji : A j i < 0 := by
    rcases column_signs A hA small hij with h | h
    · exact h.2
    · exact (not_lt_of_ge hi.le h.1).elim
  let S : Finset I := {i, j}
  have on_i : 0 < ∑ k ∈ S, A i k := by
    rw [show S = {i, j} from rfl, Finset.sum_pair hij]
    exact add_pos hi hj.2
  have on_j : (∑ k ∈ S, A j k) < 0 := by
    rw [show S = {i, j} from rfl, Finset.sum_pair hij]
    exact add_neg hji hj.1
  have hs : S ≠ Finset.univ := by
    intro h
    rw [h, hA i] at on_i
    exact (lt_irrefl 0) on_i
  have hs2 : S.card ≤ 2 := le_of_eq (Finset.card_pair hij)
  have hold := small S ⟨i, by simp [S]⟩ hs hs2 i j hij
  rw [adjusted_mem A hA S i (by simp [S]), adjusted_mem A hA S j (by simp [S])] at hold
  exact ((not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg zero_le_two on_i.le) (mul_nonpos_of_nonneg_of_nonpos zero_le_two on_j.le))) hold).elim

private theorem orient (A : Matrix I I K) (hA : ∀ i, ∑ j, A i j = 0)
    (small : ∀ S : Finset I, S.Nonempty → S ≠ Finset.univ → S.card ≤ 2 → passes A S) :
    commonStrictSign A := by
  by_cases hex : ∃ i : I, 0 < A i i
  · obtain ⟨i, hi⟩ := hex
    refine Or.inl fun a b hab => ?_
    have hb : 0 < A b b := by
      by_cases hib : i = b
      · exact hib ▸ hi
      · exact agree_on_diagonal A hA small hib hi
    rcases column_signs A hA small hab.symm with hs | hs
    · exact hs.2
    · exact (not_lt_of_ge hb.le hs.1).elim
  · refine Or.inr fun a b hab => ?_
    rcases column_signs A hA small hab.symm with hs | hs
    · exact (hex ⟨b, hs.1⟩).elim
    · exact hs.2

private theorem all_of_orientation (A : Matrix I I K) (hA : ∀ i, ∑ j, A i j = 0)
    (h : commonStrictSign A)
    (S : Finset I) (hs : S.Nonempty) (hS : S ≠ Finset.univ) : passes A S := by
  classical
  have hC : Sᶜ.Nonempty := by
    obtain ⟨k, hk⟩ : ∃ k : I, k ∉ S := by simpa [Finset.eq_univ_iff_forall] using hS
    exact ⟨k, Finset.mem_compl.mpr hk⟩
  have on (i : I) (hi : i ∈ S) : adjusted A S i = -(2 * ∑ j ∈ Sᶜ, A i j) := by
    have he := Finset.sum_compl_add_sum S (A i)
    rw [hA i] at he
    rw [adjusted_mem A hA S i hi]
    linarith only [he]
  have cross (i : I) :
      ∃ T : Finset I, T.Nonempty ∧ i ∉ T ∧ adjusted A S i = -(2 * ∑ j ∈ T, A i j) := by
    by_cases hi : i ∈ S
    · exact ⟨Sᶜ, hC, by simpa using hi, on i hi⟩
    · exact ⟨S, hs, hi, adjusted_not_mem A hA S i hi⟩
  intro i j _
  obtain ⟨T, hT, hi, hri⟩ := cross i
  obtain ⟨U, hU, hj, hrj⟩ := cross j
  have inequality (a : I) (V : Finset I) (ha : a ∉ V) {b : I} (hb : b ∈ V) : a ≠ b :=
    fun eq => ha (eq ▸ hb)
  rw [hri, hrj]
  rcases h with hn | hp
  · exact mul_pos
      (neg_pos.mpr (mul_neg_of_pos_of_neg zero_lt_two
        (Finset.sum_neg (fun b hb => hn _ _ (inequality i T hi hb)) hT)))
      (neg_pos.mpr (mul_neg_of_pos_of_neg zero_lt_two
        (Finset.sum_neg (fun b hb => hn _ _ (inequality j U hj hb)) hU)))
  · exact mul_pos_of_neg_of_neg
      (neg_neg_of_pos (mul_pos zero_lt_two
        (Finset.sum_pos (fun b hb => hp _ _ (inequality i T hi hb)) hT)))
      (neg_neg_of_pos (mul_pos zero_lt_two
        (Finset.sum_pos (fun b hb => hp _ _ (inequality j U hj hb)) hU)))

/-- All proper nonempty cuts pass exactly when the off-diagonal entries have
a common strict sign. The same criterion holds testing only one or two positive indices. -/
theorem cut_sign_iff (A : Matrix I I K) (hA : ∀ i, ∑ j, A i j = 0) :
    ((∀ S : Finset I, S.Nonempty → S ≠ Finset.univ → passes A S) ↔ commonStrictSign A) ∧
      ((∀ S : Finset I, S.Nonempty → S ≠ Finset.univ → S.card ≤ 2 → passes A S) ↔
        commonStrictSign A) := by
  have small := orient A hA
  exact ⟨⟨fun h => small (fun S hs hS _ => h S hs hS), all_of_orientation A hA⟩,
    ⟨small, fun h S hs hS _ => all_of_orientation A hA h S hs hS⟩⟩

end D5.S3.LinearAlgebra.Matrix.SmallCutSign
