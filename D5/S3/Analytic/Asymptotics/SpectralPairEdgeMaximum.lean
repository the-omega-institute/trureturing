/- GID: D5/S3/Analytic/Asymptotics/SpectralPairEdgeMaximum
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/SpectralPairEdgeMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A linear kernel envelope gives an attained two-edge spectral maximum. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The maximum of a pair-spectrum kernel under a linear envelope

A closed spectral loss samples two independent frequencies from one probability law.
A linear envelope bounds its maximum, with equality at equal masses at the two edges.
-/

open scoped BigOperators

namespace SpectralPairEdgeMaximum

/-- For a kernel bounded by its endpoint chord, the largest pair expectation
is half its endpoint value. If that value is positive, equality requires
endpoint support and equal mass at both endpoints. -/
theorem spectral_pair_edge_maximum (K : ℝ → ℝ) (h0 : K 0 = 0) (h1 : 0 ≤ K 1)
    (hbound : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → K z ≤ z * K 1) :
    let magnitude := fun z : ℝ => |z|
    (∀ {ι : Type u} [Fintype ι] (w x : ι → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      let value := ∑ i, ∑ j, w i * w j * K (magnitude (x i - x j))
      let mean := ∑ i, w i * x i
      value ≤ 2 * mean * (1 - mean) * K 1 ∧ value ≤ K 1 / 2 ∧
        (0 < K 1 → (value = K 1 / 2 ↔
          (∑ i, w i * x i = 1 / 2) ∧ (∀ i, 0 < w i → x i = 0 ∨ x i = 1)))) ∧
    (∑ i : Fin 2, ∑ j : Fin 2,
      (1/2 : ℝ) * (1/2 : ℝ) * K (magnitude ((i.val : ℝ) - j.val))) = K 1 / 2 := by
  dsimp only
  constructor
  · intro ι _ w x hw hw1 hx
    let d (i j : ι) := |x i - x j|
    let envelope (i j : ι) := x i + x j - 2 * x i * x j
    let m := ∑ i, w i * x i
    let L := ∑ i, ∑ j, w i * w j * K (d i j)
    let A := ∑ i, ∑ j, w i * w j * d i j
    change L ≤ 2*m*(1-m)*K 1 ∧ L ≤ K 1 / 2 ∧
      (0 < K 1 → (L = K 1 / 2 ↔ m = 1 / 2 ∧ ∀ i, 0 < w i → x i = 0 ∨ x i = 1))
    have d_le_one (i j : ι) : d i j ≤ 1 := by
      dsimp [d]
      rw [abs_le]
      exact ⟨by linarith [(hx i).1, (hx j).2], by linarith [(hx i).2, (hx j).1]⟩
    have d_le_env (i j : ι) : d i j ≤ envelope i j := by
      dsimp only [d, envelope]
      rw [abs_le]
      constructor
      · nlinarith only [mul_nonneg (hx i).1 (sub_nonneg.mpr (hx j).2)]
      · nlinarith only [mul_nonneg (hx j).1 (sub_nonneg.mpr (hx i).2)]
    have hmass (i j : ι) : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
    have hmajor : L ≤ A * K 1 := by
      dsimp only [L, A]
      simp_rw [Finset.sum_mul, mul_assoc]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hbound (d i j) (abs_nonneg _) (d_le_one i j)) (hw j))
          (hw i)
    have henvelope : (∑ i, ∑ j, w i * w j * envelope i j) = 2 * m * (1 - m) := by
      calc
        _ = (∑ i, w i * x i) * (∑ j, w j) +
            (∑ i, w i) * (∑ j, w j * x j) -
            2 * ((∑ i, w i * x i) * (∑ j, w j * x j)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            dsimp only [envelope]
            ring
        _ = _ := by rw [hw1]; dsimp [m]; ring
    have hdist : A ≤ 2*m*(1-m) := by
      rw [← henvelope]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (d_le_env i j) (hmass i j)
    have hmcap : 2*m*(1-m) ≤ 1/2 := by nlinarith [sq_nonneg (m-1/2)]
    have hAcap := hdist.trans hmcap
    have hglobal : L ≤ K 1 / 2 := by
      have h := mul_le_mul_of_nonneg_right hAcap h1
      linarith only [hmajor, h]
    refine ⟨hmajor.trans (mul_le_mul_of_nonneg_right hdist h1), hglobal, ?_⟩
    intro hpos
    constructor
    · intro hL
      have hA : A = 1/2 := by
        apply le_antisymm hAcap
        apply le_of_mul_le_mul_of_pos_right _ hpos
        linarith only [hmajor, hL]
      have hm : m = 1/2 := by
        have hs : (m-1/2)^2 ≤ 0 := by nlinarith only [hdist,hA]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))
      refine ⟨hm, ?_⟩
      intro i hwi
      let gap (j k : ι) := w j * w k * (envelope j k - d j k)
      have hgap (j k : ι) : 0 ≤ gap j k :=
        mul_nonneg (hmass j k) (sub_nonneg.mpr (d_le_env j k))
      have htotal : ∑ j, ∑ k, gap j k = 0 := by
        simp_rw [gap, mul_sub, Finset.sum_sub_distrib]
        rw [henvelope]
        change 2*m*(1-m) - A = 0
        rw [hm,hA]
        norm_num
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Finset.sum_nonneg fun k _ => hgap j k)).mp htotal i (Finset.mem_univ _)
      have hdiag := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hgap i k)).mp
        hrow i (Finset.mem_univ _)
      have hzero : envelope i i - d i i = 0 :=
        (mul_eq_zero.mp hdiag).resolve_left (mul_ne_zero hwi.ne' hwi.ne')
      have heq : x i * (1-x i) = 0 := by
        dsimp only [envelope, d] at hzero
        simp only [sub_self, abs_zero] at hzero
        linarith only [hzero]
      exact (mul_eq_zero.mp heq).imp id (fun h => by linarith)
    · rintro ⟨hm, hedge⟩
      have hterm (i j : ι) :
          w i * w j * K (d i j) = w i * w j * envelope i j * K 1 := by
        by_cases hi : w i = 0
        · simp [hi]
        by_cases hj : w j = 0
        · simp [hj]
        rcases hedge i (lt_of_le_of_ne (hw i) (Ne.symm hi)) with hxi | hxi <;>
          rcases hedge j (lt_of_le_of_ne (hw j) (Ne.symm hj)) with hxj | hxj <;>
          norm_num [d, envelope, hxi, hxj, h0, mul_assoc]
      dsimp only [L]
      simp_rw [hterm, ← Finset.sum_mul]
      rw [henvelope, hm]
      ring
  · norm_num [Fin.sum_univ_two, h0]
    ring

end SpectralPairEdgeMaximum
