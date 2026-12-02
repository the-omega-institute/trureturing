/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9SevenPureSaturation
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Piecewise]
   utility: none
   digest: The sum of fibre capacity gaps eliminates two large exposures. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureSaturation

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q flip)

theorem large_exposure_card_le_one
    (P M I A : Finset (Q 4)) (n total : Q 4 → ℕ) (d : ℕ)
    (hP : P.card = 7) (hM : M.card = 9) (hI : I.card ≤ 1)
    (hIP : I ⊆ P) (hAP : A ⊆ P) (hAI : Disjoint A I)
    (hflip : ∀ c ∈ I, ∀ i : Fin 4, flip c i ∈ P)
    (hchosen : 129 = (∑ p ∈ M, n p) + ∑ p ∈ P, n p)
    (hfull : 258 = (∑ p ∈ M, total p) + ∑ p ∈ P, total p)
    (hdef : d + (∑ p ∈ M, n p) = 54)
    (hweighted : 5 * d + 21 * A.card ≤ 63 + 7 * I.card)
    (h17 : ∀ p, total p ≤ 17)
    (hmix : ∀ p ∈ M, n p ≤ 6)
    (hmix6 : ∀ p ∈ M, n p = 6 → total p ≤ 15)
    (hmix5 : ∀ p ∈ M, n p = 5 → total p ≤ 16)
    (hlarge : ∀ p ∈ A, n p ≤ 8)
    (hexposed : ∀ p ∈ P, p ∉ I → n p ≤ 14)
    (hinterior : ∀ p ∈ I, n p ≤ 16)
    (hsat : ∀ p ∈ P, total p = 17 → n p ≤ 13 ∧ (p ∉ I → n p ≤ 12))
    (hcentre : ∀ c ∈ I, n c = 16 →
      (∀ i : Fin 4, flip c i ∈ P ∧ 8 ≤ n (flip c i) ∧ total (flip c i) ≤ 17) → False) :
    A.card ≤ 1 := by
  classical
  by_contra! hA
  let gap (p : Q 4) := 17 - total p
  have hm : (∑ p ∈ M, total p) + (∑ p ∈ M, n p) ≤ 189 := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _p ∈ M, (21 : ℕ) := by
        apply sum_le_sum
        intro p hp
        have hn := hmix p hp
        have ht := h17 p
        by_cases h6 : n p = 6
        · have := hmix6 p hp h6
          omega
        · by_cases h5 : n p = 5
          · have := hmix5 p hp h5
            omega
          · omega
      _ = _ := by simp [hM, Nat.nsmul_eq_mul]
  have hgapTotal : (∑ p ∈ P, gap p) + (∑ p ∈ P, total p) = 119 := by
    calc
      _ = ∑ _p ∈ P, (17 : ℕ) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun p _ => Nat.sub_add_cancel (h17 p))
      _ = _ := by simp [hP, Nat.nsmul_eq_mul]
  have hgap : (∑ p ∈ P, gap p) + 4 ≤ d := by omega
  have hgapI : (∑ p ∈ I, gap p) ≤ ∑ p ∈ P, gap p := sum_le_sum_of_subset hIP
  have hd : d ≤ 5 := by omega
  let charged (p : Q 4) := n p + (if p ∈ A then 4 else 0)
  let cap (p : Q 4) := 12 + 2 * gap p + (if p ∈ I then 1 + gap p else 0)
  have hle (p : Q 4) (hp : p ∈ P) : charged p ≤ cap p := by
    have ht := h17 p
    by_cases ha : p ∈ A
    · have hn := hlarge p ha
      simp only [charged, cap, if_pos ha]
      omega
    · by_cases hi : p ∈ I
      · simp only [charged, cap, if_neg ha, if_pos hi, Nat.add_zero, gap]
        by_cases hs : total p = 17
        · have hn := (hsat p hp hs).1
          omega
        · have hn := hinterior p hi
          omega
      · simp only [charged, cap, if_neg ha, if_neg hi, Nat.add_zero, gap]
        by_cases hs : total p = 17
        · have hn := (hsat p hp hs).2 hi
          omega
        · have hn := hexposed p hp hi
          omega
  have hcharged : (∑ p ∈ P, charged p) = (∑ p ∈ P, n p) + A.card * 4 := by
    simp only [charged, sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hAP,
      sum_const, Nat.nsmul_eq_mul]
  have hcap : (∑ p ∈ P, cap p) =
      84 + 2 * (∑ p ∈ P, gap p) + (I.card + ∑ p ∈ I, gap p) := by
    simp only [cap, sum_add_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.mpr hIP,
      sum_const, Nat.nsmul_eq_mul, Nat.mul_one, hP]
  have hsum := sum_le_sum hle
  rw [hcharged, hcap] at hsum
  have hIone : I.card = 1 := by omega
  have hgapIone : (∑ p ∈ I, gap p) = 1 := by omega
  have heq : (∑ p ∈ P, charged p) = ∑ p ∈ P, cap p := by
    rw [hcharged, hcap]
    omega
  have heach := (sum_eq_sum_iff_of_le hle).mp heq
  obtain ⟨c, hc⟩ := card_eq_one.mp hIone
  have hcI : c ∈ I := by simp [hc]
  have hcA : c ∉ A := fun ha => disjoint_left.mp hAI ha hcI
  have hcg : gap c = 1 := by simpa only [hc, sum_singleton] using hgapIone
  have hc16 : n c = 16 := by
    simpa [charged, cap, hcA, hcI, hcg] using heach c (hIP hcI)
  apply hcentre c hcI hc16
  intro i
  have hp := hflip c hcI i
  refine ⟨hp, ?_, h17 (flip c i)⟩
  have he := heach (flip c i) hp
  by_cases ha : flip c i ∈ A
  · simp only [charged, cap, if_pos ha] at he
    omega
  · simp only [charged, cap, if_neg ha, Nat.add_zero] at he
    omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureSaturation
