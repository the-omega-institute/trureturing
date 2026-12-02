/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SuperquadraticRadius
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The hull-radius saving from the exact least-weight bound. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.BasicRadius
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.QuotientMaximum
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SuperquadraticCost

/-! # Closed-form hull-radius saving above two -/

namespace SimpleGraph.LpHullGap

open Set

open private norm_pow_eq_sum coordinate_barycenter diameter_cost from
  D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.BasicRadius

private theorem least_weight_bound {d : ℕ} (hd : 1 ≤ d) (w : Fin (d + 1) → ℝ)
    (hw : ∑ i, w i = 1) {i : Fin (d + 1)} :
    1 / ((d : ℝ) + 1) + (1 - ((d : ℝ) + 1) * w i) ^ 2 / (((d : ℝ) + 1) * d)
      ≤ ∑ j, w j ^ 2 := by
  classical
  have hd₁ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hm : 0 < ((d : ℝ) + 1) := by positivity
  have hs : ∑ j ∈ Finset.univ.erase i, w j = 1 - w i := by
    have h := Finset.sum_erase_add _ w (Finset.mem_univ i)
    rw [hw] at h
    linarith
  have hsq : (∑ j ∈ Finset.univ.erase i, w j ^ 2) = (∑ j, w j ^ 2) - w i ^ 2 := by
    have h := Finset.sum_erase_add _ (fun j => w j ^ 2) (Finset.mem_univ i)
    linarith
  have hcard : (Finset.univ.erase i).card = d := by simp
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) w (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, hcard, nsmul_eq_mul, mul_one, hs, hsq] at h
  have he :
      1 / ((d : ℝ) + 1) + (1 - ((d : ℝ) + 1) * w i) ^ 2 / (((d : ℝ) + 1) * d) =
        w i ^ 2 + (1 - w i) ^ 2 / d := by
    field_simp [hm.ne', hd₁.ne']
    ring
  rw [he]
  have h' := (div_le_iff₀ hd₁).mpr h
  linarith

private theorem vector_cost {d : ℕ} {p τ : ℝ} (hp : 2 < p) (v : Fin (d + 1) → CoordinateSpace p d)
    (w : Fin (d + 1) → ℝ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hw₀ : ∀ i, τ ≤ w i)
    (hw : ∑ i, w i = 1) :
    let c := ∑ i, w i • v i
    2 * (∑ i, w i * ‖v i - c‖ ^ p) *
      (1 + (p - 1) * (1 - (2 : ℝ) ^ (p / (p - 1) - 2)) * τ) ≤
      ∑ i, ∑ j, w i * w j * ‖v i - v j‖ ^ p := by
  let c := ∑ i, w i • v i
  let k : ℝ := 1 + (p - 1) * (1 - (2 : ℝ) ^ (p / (p - 1) - 2)) * τ
  change 2 * (∑ i, w i * ‖v i - c‖ ^ p) * k ≤ _
  have he (a : Fin d) : (∑ i, w i * (v i a - c a)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    exact sub_eq_zero.mpr (coordinate_barycenter v w a).symm
  have h := Finset.sum_le_sum (s := Finset.univ) fun (a : Fin d) _ =>
    scalar_pair_cost_gt_two hp w (fun i => v i a - c a) hτ hτ₁ hw₀ hw (he a)
  simp only [← mul_assoc, Finset.mul_sum, Finset.sum_mul] at h ⊢
  simp_rw [norm_pow_eq_sum (by linarith : 1 ≤ p), PiLp.sub_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (d + 1))))]
  refine h.trans_eq ?_
  simp_rw [sub_sub_sub_cancel_right]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem radius_from_weights {d : ℕ} (hd : 1 ≤ d) {p D : ℝ} (hp : 2 < p)
    (v : Fin (d + 1) → CoordinateSpace p d) (hdiam : ∀ i j, ‖v i - v j‖ ≤ D)
    (w : Fin (d + 1) → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) :
    let m : ℝ := (d : ℝ) + 1
    let A : ℝ := 1 - 1 / m
    let δ : ℝ := 1 / (m * d)
    let b : ℝ := (p - 1) * (1 - (2 : ℝ) ^ (p / (p - 1) - 2)) / m
    ∑ i, w i * ‖v i - ∑ j, w j • v j‖ ^ p ≤ radiusQuotient A δ b (quotientMaximizer A δ b) * D ^ p := by
  classical
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
  dsimp only
  let m : ℝ := (d : ℝ) + 1
  let A : ℝ := 1 - 1 / m
  let δ : ℝ := 1 / (m * d)
  let k : ℝ := (p - 1) * (1 - (2 : ℝ) ^ (p / (p - 1) - 2))
  let b := k / m
  let R := radiusQuotient A δ b (quotientMaximizer A δ b)
  let L := ∑ i, w i * ‖v i - ∑ j, w j • v j‖ ^ p
  change L ≤ R * D ^ p
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  let τ := w i
  have hτ : 0 ≤ τ := hw₀ i
  have hτall (j : Fin (d + 1)) : τ ≤ w j := hi j (Finset.mem_univ j)
  have hmτ : m * τ ≤ 1 := by
    simpa [m, hw, nsmul_eq_mul, mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hτall j)
  have hτ₁ : τ ≤ 1 := by
    have hm' : 1 ≤ m := by dsimp [m]; linarith only [Nat.cast_nonneg (α := ℝ) d]
    exact (le_mul_of_one_le_left hτ hm').trans hmτ
  let y := 1 - m * τ
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hmτ,
    sub_le_self _ (mul_nonneg (by dsimp [m]; positivity) hτ)⟩
  have hD : 0 ≤ D := by simpa using hdiam 0 0
  have hDpow := Real.rpow_nonneg hD p
  have hpair := (vector_cost hp v w hτ hτ₁ hτall hw).trans
    (diameter_cost (by linarith) v w hw₀ hw hdiam)
  have hvar := least_weight_bound hd w hw (i := i)
  have hvar' : 1 - (∑ j, w j ^ 2) ≤ A - δ * y ^ 2 := by
    change 1 / m + y ^ 2 / (m * d) ≤ ∑ j, w j ^ 2 at hvar
    dsimp only [A, δ]
    rw [one_div_mul_eq_div]
    linarith
  have hbound := hpair.trans (mul_le_mul_of_nonneg_right hvar' hDpow)
  have hq : p / (p - 1) < 2 := by
    apply (div_lt_iff₀ (by linarith : 0 < p - 1)).mpr
    linarith
  have hpow : (2 : ℝ) ^ (p / (p - 1) - 2) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (y := p / (p - 1) - 2) (z := 0)
      (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hk : 0 < k := mul_pos (by linarith) (sub_pos.mpr hpow)
  have hm : 0 < m := by dsimp [m]; positivity
  have hb : 0 < b := div_pos hk hm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < (d : ℝ) := by linarith
  have hδ : 0 < δ := one_div_pos.mpr (mul_pos hm hd₀)
  have hA : δ ≤ A := by
    dsimp only [δ, A]
    have he : 1 - 1 / m = (d : ℝ) / m := by dsimp [m]; field_simp; ring
    rw [he]
    apply (div_le_div_iff₀ (mul_pos hm hd₀) hm).mpr
    have hdsq : 1 ≤ (d : ℝ) ^ 2 := by nlinarith only [hd', sq_nonneg ((d : ℝ) - 1)]
    nlinarith only [mul_nonneg hm.le (sub_nonneg.mpr hdsq)]
  have hyk : 1 + b - b * y = 1 + k * τ := by dsimp [y, b]; field_simp [hm.ne']; ring
  have hpos : 0 < 2 * (1 + b - b * y) := by
    rw [hyk]
    positivity
  have hybound : L ≤ radiusQuotient A δ b y * D ^ p := by
    rw [radiusQuotient, div_mul_eq_mul_div]
    apply (le_div_iff₀ hpos).mpr
    rw [hyk]
    change 2 * L * (1 + k * τ) ≤ _ at hbound
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hbound
  exact hybound.trans (mul_le_mul_of_nonneg_right ((quotientMaximizer_spec hδ hA hb).2.2.1 y hy) hDpow)


/-- Closed-form upper bound for the convex-hull radius of a finite ell-p cloud.
The coefficient comparison is strict, and the scaled comparison is strict for positive diameter. -/
theorem lp_hull_radius_saving_gt_two {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 < p)
    (s : Finset (CoordinateSpace p d)) (hs : s.Nonempty) {D : ℝ}
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ D) :
    let m : ℝ := (d : ℝ) + 1
    let A : ℝ := 1 - 1 / m
    let δ : ℝ := 1 / (m * d)
    let b : ℝ := (p - 1) * (1 - (2 : ℝ) ^ (p / (p - 1) - 2)) / m
    let R := radiusQuotient A δ b (quotientMaximizer A δ b)
    (∃ c ∈ convexHull ℝ (s : Set (CoordinateSpace p d)), ∀ y ∈ s, ‖y - c‖ ^ p ≤ R * D ^ p) ∧
      R < A / 2 ∧ (0 < D → R * D ^ p < A / 2 * D ^ p) := by
  classical
  let hp₀ : 1 ≤ p := by linarith
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₀⟩
  dsimp only
  let m : ℝ := (d : ℝ) + 1
  let A : ℝ := 1 - 1 / m
  let δ : ℝ := 1 / (m * d)
  let b : ℝ := (p - 1) * (1 - (2 : ℝ) ^ (p / (p - 1) - 2)) / m
  let R := radiusQuotient A δ b (quotientMaximizer A δ b)
  change (∃ c ∈ convexHull ℝ (s : Set _), ∀ y ∈ s, ‖y - c‖ ^ p ≤ R * D ^ p) ∧
    R < A / 2 ∧ (0 < D → R * D ^ p < A / 2 * D ^ p)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < (d : ℝ) := by linarith
  have hm : 0 < m := by dsimp [m]; positivity
  have hδ : 0 < δ := one_div_pos.mpr (mul_pos hm hd₀)
  have hA : δ ≤ A := by
    dsimp only [δ, A]
    have he : 1 - 1 / m = (d : ℝ) / m := by dsimp [m]; field_simp; ring
    rw [he]
    apply (div_le_div_iff₀ (mul_pos hm hd₀) hm).mpr
    have hdsq : 1 ≤ (d : ℝ) ^ 2 := by nlinarith only [hd', sq_nonneg ((d : ℝ) - 1)]
    nlinarith only [mul_nonneg hm.le (sub_nonneg.mpr hdsq)]
  have hq : p / (p - 1) < 2 := by
    apply (div_lt_iff₀ (by linarith : 0 < p - 1)).mpr
    linarith
  have hpow : (2 : ℝ) ^ (p / (p - 1) - 2) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (y := p / (p - 1) - 2) (z := 0)
      (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hb : 0 < b := div_pos (mul_pos (by linarith) (sub_pos.mpr hpow)) hm
  have hstrict : R < A / 2 := (quotientMaximizer_spec hδ hA hb).2.2.2
  refine ⟨?_, hstrict, fun hD => mul_lt_mul_of_pos_right hstrict (Real.rpow_pos_of_pos hD _)⟩
  have hdim : Module.finrank ℝ (CoordinateSpace p d) = d := by
    rw [Module.finrank_eq_card_basis (PiLp.basisFun (ENNReal.ofReal p) ℝ (Fin d)), Fintype.card_fin]
  apply exists_hull_center_of_small_cloud s hs hp₀ hdiam
  intro t ht hcard hdist
  have hc : t.card ≤ d + 1 := by simpa only [hdim] using hcard
  have hpos := Finset.card_pos.mpr ht
  let idx (i : Fin (d + 1)) : Fin t.card :=
    if h : (i : ℕ) < t.card then ⟨i, h⟩ else ⟨0, hpos⟩
  have hidx : Function.Surjective idx := by
    intro i
    refine ⟨⟨i, i.isLt.trans_le hc⟩, ?_⟩
    simp only [idx, dif_pos i.isLt, Fin.eta]
  let e : t ≃ Fin t.card := Fintype.equivFinOfCardEq (Fintype.card_coe t)
  let v (i : Fin (d + 1)) : CoordinateSpace p d := (e.symm (idx i)).val
  have hrange : range v = (t : Set (CoordinateSpace p d)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm (idx i)).property
    · intro hx
      obtain ⟨i, hi⟩ := hidx (e ⟨x, hx⟩)
      exact ⟨i, by simp [v, hi]⟩
  obtain ⟨c, hc, hfit⟩ := exists_hull_center_of_weighted_cost v hp₀
    (radius_from_weights hd hp v fun i j => hdist _ (e.symm (idx i)).property _ (e.symm (idx j)).property)
  refine ⟨c, hrange ▸ hc, fun y hy => ?_⟩
  obtain ⟨i, rfl⟩ : y ∈ range v := hrange.symm ▸ hy
  exact hfit i

end SimpleGraph.LpHullGap
