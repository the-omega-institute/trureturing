/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/BasicRadius
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The dimension-dependent hull radius of finite real ell-p clouds for one to two. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.HullReduction
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.ScalarPairCost
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace SimpleGraph.LpHullGap

open Set

abbrev CoordinateSpace (p : ℝ) (d : ℕ) := PiLp (ENNReal.ofReal p) (fun _ : Fin d => ℝ)

private theorem norm_pow_eq_sum {p : ℝ} {d : ℕ} (hp : 1 ≤ p) (x : CoordinateSpace p d) :
    ‖x‖ ^ p = ∑ k, |x k| ^ p := by
  have hp' : 0 < p := by linarith
  have h : 0 < (ENNReal.ofReal p).toReal := by
    simpa only [ENNReal.toReal_ofReal hp'.le] using hp'
  rw [PiLp.norm_eq_sum h]
  simp only [ENNReal.toReal_ofReal hp'.le, Real.norm_eq_abs]
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
  rw [one_div_mul_cancel hp'.ne', Real.rpow_one]

private theorem coordinate_barycenter {ι : Type*} [Fintype ι] {p : ℝ} {d : ℕ}
    (v : ι → CoordinateSpace p d) (w : ι → ℝ) (k : Fin d) :
    (∑ i, w i • v i) k = ∑ i, w i * v i k := by
  let eval := (LinearMap.proj k : (Fin d → ℝ) →ₗ[ℝ] ℝ) ∘ₗ
    (WithLp.linearEquiv (ENNReal.ofReal p) ℝ (Fin d → ℝ)).toLinearMap
  change eval (∑ i, w i • v i) = _
  simp [eval, smul_eq_mul]

private theorem powered_pair_cost {ι : Type*} [Fintype ι] {p : ℝ} {d : ℕ}
    (hp : 1 ≤ p) (hp₂ : p ≤ 2) (v : ι → CoordinateSpace p d) (w : ι → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) :
    let c := ∑ i, w i • v i
    2 ^ (p - 1) * (∑ i, w i * ‖v i - c‖ ^ p) ≤
      ∑ i, ∑ j, w i * w j * ‖v i - v j‖ ^ p := by
  let c := ∑ i, w i • v i
  change 2 ^ (p - 1) * (∑ i, w i * ‖v i - c‖ ^ p) ≤ _
  have he (k : Fin d) : (∑ i, w i * (v i k - c k)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    exact sub_eq_zero.mpr (coordinate_barycenter v w k).symm
  have hh := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin d) _ =>
    scalar_pair_cost_le_two hp hp₂ w (fun i => v i k - c k) hw₀ hw (he k)
  simp only [Finset.mul_sum] at hh ⊢
  simp_rw [norm_pow_eq_sum hp, PiLp.sub_apply, Finset.mul_sum] at ⊢
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine hh.trans_eq ?_
  simp_rw [sub_sub_sub_cancel_right]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem diameter_cost {ι : Type*} [Fintype ι] {p D : ℝ} {d : ℕ}
    (hp : 1 ≤ p) (v : ι → CoordinateSpace p d) (w : ι → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hdiam : ∀ i j, ‖v i - v j‖ ≤ D) :
    (∑ i, ∑ j, w i * w j * ‖v i - v j‖ ^ p) ≤ (1 - ∑ i, w i ^ 2) * D ^ p := by
  classical
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  have hp' : 0 < p := by linarith
  have hcost :
      (∑ i, ∑ j, w i * w j * ‖v i - v j‖ ^ p) ≤
      ∑ i, ∑ j, (w i * w j * D ^ p - if i = j then w i ^ 2 * D ^ p else 0) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases he : i = j
    · subst j
      simp [Real.zero_rpow hp'.ne', pow_two]
    · simpa [he] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hdiam i j) hp'.le) (mul_nonneg (hw₀ i) (hw₀ j))
  refine hcost.trans_eq ?_
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw, one_mul, mul_one]
  rw [sub_mul, one_mul]
  simp [Finset.sum_mul]

private theorem weighted_hull_le_two {ι : Type*} [Fintype ι] [Nonempty ι]
    {p D : ℝ} {d : ℕ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hcard : Fintype.card ι ≤ d + 1)
    (v : ι → CoordinateSpace p d) (hdiam : ∀ i j, ‖v i - v j‖ ≤ D)
    (w : ι → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) :
    ∑ i, w i * ‖v i - ∑ j, w j • v j‖ ^ p ≤
      2 ^ (1 - p) * ((d : ℝ) / (d + 1)) * D ^ p := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  let i : ι := Classical.choice inferInstance
  have hD : 0 ≤ D := by simpa using hdiam i i
  have hd : 0 < ((d : ℝ) + 1) := by positivity
  have hcard' : (Fintype.card ι : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hcard
  have hsum : 1 / ((d : ℝ) + 1) ≤ ∑ i, w i ^ 2 := by
    apply (div_le_iff₀ hd).mpr
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => w i) (fun _ => (1 : ℝ))
    simp only [mul_one, hw, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    simpa only [mul_comm] using h.trans
      (mul_le_mul_of_nonneg_left (by simpa using hcard') (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hpair := (powered_pair_cost hp hp₂ v w hw₀ hw).trans (diameter_cost hp v w hw₀ hw hdiam)
  have hbound := hpair.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hsum 1)
    (Real.rpow_nonneg hD _))
  have hcoeff : 1 - 1 / ((d : ℝ) + 1) = (d : ℝ) / (d + 1) := by
    field_simp [hd.ne']
    <;> ring
  rw [hcoeff] at hbound
  have hpow : (2 : ℝ) ^ (1 - p) * 2 ^ (p - 1) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero]
  have h := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 - p))
  rw [← mul_assoc, hpow, one_mul] at h
  simpa only [mul_assoc] using h

/-- Hull-constrained Jung estimate in finite-dimensional real `ℓ_p` for `1 ≤ p ≤ 2`. -/
theorem exists_lp_hull_center_le_two {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (s : Finset (CoordinateSpace p d)) (hs : s.Nonempty) {D : ℝ}
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ D) :
    ∃ c ∈ convexHull ℝ (s : Set (CoordinateSpace p d)),
      ∀ y ∈ s, ‖y - c‖ ^ p ≤ 2 ^ (1 - p) * ((d : ℝ) / (d + 1)) * D ^ p := by
  classical
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  have hd : Module.finrank ℝ (CoordinateSpace p d) = d := by
    rw [Module.finrank_eq_card_basis (PiLp.basisFun (ENNReal.ofReal p) ℝ (Fin d)), Fintype.card_fin]
  apply exists_hull_center_of_small_cloud s hs hp hdiam
  intro t ht hcard hdist
  letI : Nonempty t := ht.coe_sort
  have hcard' : Fintype.card t ≤ d + 1 := by simpa [hd] using hcard
  let v (i : t) : CoordinateSpace p d := i.val
  obtain ⟨c, hc, hfit⟩ := exists_hull_center_of_weighted_cost v hp
    (weighted_hull_le_two hp hp₂ hcard' v fun i j => hdist i i.property j j.property)
  have he : range v = (t : Set (CoordinateSpace p d)) := by simp [v]
  exact ⟨c, he ▸ hc, fun y hy => hfit ⟨y, hy⟩⟩

end SimpleGraph.LpHullGap
