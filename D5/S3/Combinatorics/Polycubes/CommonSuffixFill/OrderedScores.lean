/- GID: D5/S3/Combinatorics/Polycubes/CommonSuffixFill/OrderedScores
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Suffix dominance bounds monotone probe scores and a boundary step attains the bound. -/
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.CommonSuffixFill.OrderedScores

open Finset

/-- Summation by parts written with suffix sums and forward coordinate differences. -/
private theorem score_expand (N : ℕ) (x s : ℕ → ℤ) :
    ∑ i ∈ range (N+1), x i * s i =
      x 0 * (∑ i ∈ range (N+1), s i) +
        ∑ j ∈ range N, (x (j+1) - x j) *
          ((∑ i ∈ range (N+1), s i) - ∑ i ∈ range (j+1), s i) := by
  have ht (F : ℕ → ℤ) : (∑ j ∈ range N, (F (j+1) - F j)) = F N - F 0 := by
    exact sum_range_sub F N
  have hparts := sum_range_by_parts (R := ℤ) (M := ℤ) x s (N+1)
  simp only [Nat.add_sub_cancel, smul_eq_mul] at hparts
  rw [hparts]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, ht]
  ring

private theorem score_mono (N : ℕ) (x s t : ℕ → ℤ) (hn : 0 ≤ x 0)
    (hm : MonotoneOn x (Set.Iic N))
    (hS : ∀ j ≤ N, (∑ i ∈ range (N+1), s i) - ∑ i ∈ range j, s i ≤
      (∑ i ∈ range (N+1), t i) - ∑ i ∈ range j, t i) :
    (∑ i ∈ range (N+1), x i*s i) ≤ ∑ i ∈ range (N+1), x i*t i := by
  rw [score_expand, score_expand]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hn
    simpa using hS 0 (Nat.zero_le _)
  · apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left
    · exact hS _ (Nat.succ_le_of_lt (mem_range.mp hj))
    · apply sub_nonneg.mpr
      apply hm (Set.mem_Iic.mpr (Nat.le_of_lt (mem_range.mp hj)))
        (Set.mem_Iic.mpr (Nat.succ_le_of_lt (mem_range.mp hj))) (Nat.le_succ j)

private theorem score_upper (N : ℕ) (x s : ℕ → ℤ) (b R M : ℤ)
    (hb : b ≤ x 0) (hR : x N ≤ R) (hM : 0 ≤ M)
    (hm : MonotoneOn x (Set.Iic N))
    (hS : ∀ j ≤ N, (∑ i ∈ range (N+1), s i) - ∑ i ∈ range j, s i ≤ M) :
    (∑ i ∈ range (N+1), x i*s i) ≤ b*(∑ i ∈ range (N+1), s i) + (R-b)*M := by
  let S := ∑ i ∈ range (N+1), s i
  have htop : S ≤ M := by simpa [S] using hS 0 (Nat.zero_le _)
  have ht (F : ℕ → ℤ) : (∑ j ∈ range N, (F (j+1) - F j)) = F N - F 0 := by
    exact sum_range_sub F N
  have hincr : (∑ j ∈ range N, (x (j+1) - x j) * (S - ∑ i ∈ range (j+1), s i)) ≤
      (x N - x 0)*M := by
    rw [← ht x, sum_mul]
    apply sum_le_sum
    intro j hj
    have hjN := Nat.succ_le_of_lt (mem_range.mp hj)
    exact mul_le_mul_of_nonneg_left (hS _ hjN)
      (sub_nonneg.mpr (hm (Set.mem_Iic.mpr (Nat.le_of_lt (mem_range.mp hj)))
        (Set.mem_Iic.mpr hjN) (Nat.le_succ j)))
  rw [score_expand]
  change x 0 * S + _ ≤ b*S + (R-b)*M
  calc
    _ ≤ x 0 * S + (x N-x 0)*M := add_le_add_right hincr _
    _ = b*S + (x N-b)*M + (x 0-b)*(S-M) := by ring
    _ ≤ b*S + (R-b)*M := by
      apply (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb)
        (sub_nonpos.mpr htop))).trans
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right hR b) hM

private theorem step_score (N j : ℕ) (s : ℕ → ℤ) (b R : ℤ) (hj : j ≤ N+1) :
    ∑ i ∈ range (N+1), ((if i < j then b else R) * s i) =
      b * (∑ i ∈ range (N+1), s i) +
      (R-b)*((∑ i ∈ range (N+1), s i) - ∑ i ∈ range j, s i) := by
  have h := sum_range_add_sum_Ico s hj
  rw [← sum_range_add_sum_Ico (f := fun i => (if i < j then b else R)*s i) hj]
  have hpre : (∑ i ∈ range j, ((if i < j then b else R) * s i)) =
      b*(∑ i ∈ range j, s i) := by
    rw [mul_sum]
    exact sum_congr rfl (fun i hi => by simp [mem_range.mp hi])
  have hsuf : (∑ i ∈ Ico j (N+1), ((if i < j then b else R) * s i)) =
      R*(∑ i ∈ Ico j (N+1), s i) := by
    rw [mul_sum]
    exact sum_congr rfl (fun i hi => by simp [not_lt.mpr (mem_Ico.mp hi).1])
  rw [hpre, hsuf, ← h]
  ring

private def suffix (N : ℕ) (s : ℕ → ℤ) (j : ℕ) : ℤ :=
  (∑ i ∈ range (N+1), s i) - ∑ i ∈ range j, s i

private theorem common_worst_optimum (N : ℕ) (F : Set (ℕ → ℤ)) (s : ℕ → ℤ)
    (hs : s ∈ F)
    (hdom : ∀ t ∈ F, ∀ j ≤ N, suffix N s j ≤ suffix N t j)
    (b R M : ℤ) (hb : 0 ≤ b) (hBR : b ≤ R) (hM : 0 ≤ M)
    (hS : ∀ j ≤ N, suffix N s j ≤ M)
    (j : ℕ) (hj : j ≤ N+1) (hjM : suffix N s j = M) :
    (∀ x : ℕ → ℤ, b ≤ x 0 → x N ≤ R → MonotoneOn x (Set.Iic N) →
      ∃ t ∈ F, (∑ i ∈ range (N+1), x i*t i) ≤ b*suffix N s 0+(R-b)*M) ∧
    (∀ t ∈ F, b*suffix N s 0+(R-b)*M ≤
      ∑ i ∈ range (N+1), (if i < j then b else R)*t i) := by
  constructor
  · intro x hx0 hxN hmono
    exact ⟨s, hs, by
      simpa [suffix] using score_upper N x s b R M hx0 hxN hM hmono hS⟩
  · intro t ht
    let x : ℕ → ℤ := fun i => if i < j then b else R
    have hx0 : 0 ≤ x 0 := by unfold x; split <;> omega
    have hxmono : MonotoneOn x (Set.Iic N) := by
      intro i _ k _ hik
      unfold x
      split <;> split <;> omega
    have hcompare := score_mono N x s t hx0 hxmono (hdom t ht)
    have he := step_score N j s b R hj
    change (∑ i ∈ range (N+1), x i*s i) = _ at he
    have hvalue : (∑ i ∈ range (N+1), x i*s i) = b*suffix N s 0+(R-b)*M := by
      rw [← hjM]
      simpa [suffix] using he
    rw [← hvalue]
    exact hcompare

end D5.S3.Combinatorics.Polycubes.CommonSuffixFill.OrderedScores
