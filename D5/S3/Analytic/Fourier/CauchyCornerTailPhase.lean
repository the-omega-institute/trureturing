/- GID: D5/S3/Analytic/Fourier/CauchyCornerTailPhase
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerTailPhase
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact open cyclic phase range of the physical half-line Cauchy tail. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact cyclic phase range of the half-line Cauchy tail -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace D5.S3.Analytic.Fourier.CauchyCornerTailPhase

private def edge (b s x y : ℝ) : ℝ :=
  Real.arctan (b / (s + x)) - Real.arctan (b / (s + y))

private theorem edge_eq_arctan {b s x y : ℝ} (hb : 0 < b)
    (hx : 0 < s + x) (hy : 0 < s + y) :
    edge b s x y = Real.arctan (b * (y - x) / (b ^ 2 + (s + x) * (s + y))) := by
  have hp : b / (s + x) * -(b / (s + y)) < 1 :=
    (mul_neg_of_pos_of_neg (div_pos hb hx) (neg_neg_of_pos (div_pos hb hy))).trans
      zero_lt_one
  have hden : 0 < b ^ 2 + (s + x) * (s + y) :=
    add_pos_of_nonneg_of_pos (sq_nonneg b) (mul_pos hx hy)
  have hden' : 0 < 1 - b / (s + x) * -(b / (s + y)) :=
    sub_pos.mpr hp
  have hadd := Real.arctan_add hp
  rw [Real.arctan_neg, ← sub_eq_add_neg] at hadd
  unfold edge
  rw [hadd]
  congr 1
  apply (div_eq_div_iff hden'.ne' hden.ne').mpr
  field_simp [hx.ne', hy.ne']
  ring

private theorem edge_pos_lt {b N s x y : ℝ} (hb : 0 < b) (hx : 0 < N + x)
    (hxy : x < y) (hs : N < s) :
    0 < edge b s x y ∧ edge b s x y < edge b N x y := by
  have hy : 0 < N + y := by linarith
  have hsx : 0 < s + x := by linarith
  have hsy : 0 < s + y := by linarith
  have hn := mul_pos hb (sub_pos.mpr hxy)
  rw [edge_eq_arctan hb hsx hsy, edge_eq_arctan hb hx hy]
  refine ⟨Real.arctan_pos.mpr (div_pos hn (by positivity)), Real.arctan_strictMono ?_⟩
  apply div_lt_div_of_pos_left hn (by positivity)
  exact add_lt_add_right ((mul_lt_mul_of_pos_right (by linarith : N + x < s + x) hy).trans
    (mul_lt_mul_of_pos_left (by linarith : N + y < s + y) hsx)) _

private theorem sum_edge_const {k : ℕ} (b s : ℝ) (u : Fin k → ℝ) :
    (∑ i, edge b s (u i) (u (finRotate k i))) = 0 := by
  simp only [edge, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate k) (fun i => Real.arctan (b / (s + u i))), sub_self]

private theorem balanced_variation {k : ℕ} (F E : Fin k → ℝ) {R : ℝ}
    (hF : (∑ i, F i) = 0) (hR : 0 < R) (hk : 2 ≤ k)
    (hbound : ∀ i, F i ≤ R ∧ -F i ≤ R)
    (hE : ∀ i, (F i = 0 ∧ E i = 0) ∨ (min 0 (F i) < E i ∧ E i < max 0 (F i))) :
    -((k / 2 : ℕ) : ℝ) * R < ∑ i, E i ∧ (∑ i, E i) < ((k / 2 : ℕ) : ℝ) * R := by
  classical
  by_cases hzero : ∀ i, E i = 0
  · have hq : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k / 2 by omega)
    refine ⟨?_, ?_⟩ <;> simp [hzero, neg_mul, mul_pos hq hR]
  push Not at hzero
  obtain ⟨j, hj⟩ := hzero
  let P := Finset.univ.filter fun i => 0 < F i
  let M := Finset.univ.filter fun i => F i < 0
  let T := ∑ i, max 0 (F i)
  have hneg : (∑ i, min 0 (F i)) = -T := by
    have hsum : (∑ i, min 0 (F i)) + T = ∑ i, F i := by
      rw [show T = ∑ i, max 0 (F i) by rfl, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp
    linarith
  have hTP : T = ∑ i ∈ P, F i := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : 0 < F i
      · simp [hi, max_eq_right hi.le]
      · simp [hi, max_eq_left (le_of_not_gt hi)]
  have hTM : T = ∑ i ∈ M, -F i := by
    rw [← neg_neg T, ← hneg, ← Finset.sum_neg_distrib, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : F i < 0
      · simp [hi, min_eq_right hi.le]
      · simp [hi, min_eq_left (le_of_not_gt hi)]
  have hP : T ≤ (P.card : ℝ) * R := by
    rw [hTP]
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ P) => (hbound i).1)
  have hM : T ≤ (M.card : ℝ) * R := by
    rw [hTM]
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ M) => (hbound i).2)
  have hdis : Disjoint P M := by
    rw [Finset.disjoint_left]
    intro i hi hm
    exact (Finset.mem_filter.mp hm).2.not_gt (Finset.mem_filter.mp hi).2
  have hcard : P.card + M.card ≤ k := by
    rw [← Finset.card_union_of_disjoint hdis]
    exact (P ∪ M).card_le_univ.trans_eq (Fintype.card_fin k)
  have hT : T ≤ ((k / 2 : ℕ) : ℝ) * R := by
    have hsmall : P.card ≤ k / 2 ∨ M.card ≤ k / 2 := by omega
    rcases hsmall with h | h
    · exact hP.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hR.le)
    · exact hM.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hR.le)
  have hle (i : Fin k) : min 0 (F i) ≤ E i ∧ E i ≤ max 0 (F i) := by
    rcases hE i with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp [h, h']
    · exact ⟨h.le, h'.le⟩
  have hj' := (hE j).resolve_left (fun h => hj h.2)
  have hlo : (∑ i, min 0 (F i)) < ∑ i, E i :=
    Finset.sum_lt_sum (fun i _ => (hle i).1) ⟨j, Finset.mem_univ j, hj'.1⟩
  have hhi : (∑ i, E i) < T :=
    Finset.sum_lt_sum (fun i _ => (hle i).2) ⟨j, Finset.mem_univ j, hj'.2⟩
  rw [hneg] at hlo
  exact ⟨by linarith, hhi.trans_le hT⟩

end D5.S3.Analytic.Fourier.CauchyCornerTailPhase
