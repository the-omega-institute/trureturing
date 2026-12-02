/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/SubquadraticCloud
   generality: G
   mirror-B: none(waiver:covered-by-universal-lp-hull-and-projection-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalize a weighted coordinate cloud for the subquadratic sign estimates. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.BasicRadius
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SubquadraticBalance
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SubquadraticCentering
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SubquadraticDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Scalar normalization of the centered weighted cloud -/

namespace SimpleGraph.LpHullGap

open Set
open scoped BigOperators

open private norm_pow_eq_sum coordinate_barycenter from
  D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.BasicRadius

/-- Center every coordinate at the weighted barycenter, and divide by its
maximum magnitude. The coordinate weights recover the two powered costs. -/
theorem normalize_weighted_cloud {m d : ℕ} (hm : 0 < m) {p : ℝ} (hp : 1 ≤ p)
    (v : Fin m → CoordinateSpace p d) (w : Fin m → ℝ) (hw : ∑ i, w i = 1) :
    ∃ (x : Fin m → Fin d → ℝ) (B : Fin d → ℝ),
      (∀ j, 0 ≤ B j) ∧
      (∀ i j, |x i j| ≤ 1) ∧
      (∀ j, ∑ i, w i * x i j = 0) ∧
      (∀ j, B j = 0 ∨ ∃ i, |x i j| = 1) ∧
      (∀ i k, (2 : ℝ) ^ (-p) * (∑ j, B j * |x i j - x k j| ^ p) = ‖v i - v k‖ ^ p) ∧
      (1 / 2 : ℝ) * (∑ j, B j * (∑ i, w i * |x i j| ^ p)) =
        (2 : ℝ) ^ (p - 1) * ∑ i, w i * ‖v i - ∑ k, w k • v k‖ ^ p := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  have hp₀ : 0 < p := by linarith
  let z (i : Fin m) (j : Fin d) := (v i - ∑ k, w k • v k) j
  have hz (j : Fin d) : ∑ i, w i * z i j = 0 := by
    simp only [z, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hw, one_mul, coordinate_barycenter, sub_self]
  have hmax (j : Fin d) : ∃ i : Fin m, ∀ k : Fin m, |z k j| ≤ |z i j| := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |z i j|) Finset.univ_nonempty
    exact ⟨i, fun k => hi k (Finset.mem_univ k)⟩
  choose i₀ hi₀ using hmax
  let A (j : Fin d) := |z (i₀ j) j|
  let B (j : Fin d) := (2 * A j) ^ p
  let x (i : Fin m) (j : Fin d) := z i j / A j
  have ha (j : Fin d) : 0 ≤ A j := abs_nonneg _
  have hB (j : Fin d) : 0 ≤ B j := Real.rpow_nonneg (by positivity [ha j]) _
  have hscale (i : Fin m) (j : Fin d) : A j * x i j = z i j := by
    rcases eq_or_lt_of_le (ha j) with h | h
    · have hn : |z i j| = 0 := le_antisymm ((hi₀ j i).trans h.symm.le) (abs_nonneg _)
      rw [← h, zero_mul, abs_eq_zero.mp hn]
    · dsimp [x]
      field_simp
  have hbound (i : Fin m) (j : Fin d) : |x i j| ≤ 1 := by
    rcases eq_or_lt_of_le (ha j) with h | h
    · simp [x, ← h]
    · rw [show x i j = z i j / A j from rfl, abs_div, abs_of_pos h]
      exact (div_le_one h).mpr (hi₀ j i)
  have hx (j : Fin d) : ∑ i, w i * x i j = 0 := by
    simp only [x, ← mul_div_assoc, ← Finset.sum_div, hz, zero_div]
  have htop (j : Fin d) : B j = 0 ∨ ∃ i, |x i j| = 1 := by
    rcases eq_or_lt_of_le (ha j) with h | h
    · exact Or.inl (by simp [B, ← h, Real.zero_rpow hp₀.ne'])
    · refine Or.inr ⟨i₀ j, ?_⟩
      rw [show x (i₀ j) j = z (i₀ j) j / A j from rfl, abs_div, abs_of_pos h]
      exact div_self h.ne'
  have hpow (j : Fin d) : B j = (2 : ℝ) ^ p * (A j) ^ p :=
    Real.mul_rpow (by norm_num) (ha j)
  have hcost (i k : Fin m) (j : Fin d) :
      (A j) ^ p * |x i j - x k j| ^ p = |(v i - v k) j| ^ p := by
    rw [← Real.mul_rpow (ha j) (abs_nonneg _), ← abs_of_nonneg (ha j), ← abs_mul,
      mul_sub]
    rw [hscale, hscale]
    congr 2
    simp only [z, PiLp.sub_apply]
    ring
  have hsingle (i : Fin m) (j : Fin d) : (A j) ^ p * |x i j| ^ p = |z i j| ^ p := by
    rw [← Real.mul_rpow (ha j) (abs_nonneg _), ← abs_of_nonneg (ha j), ← abs_mul,
      hscale]
  refine ⟨x, B, hB, hbound, hx, htop, ?_, ?_⟩
  · intro i k
    rw [norm_pow_eq_sum hp]
    simp_rw [hpow, mul_assoc, hcost, ← Finset.mul_sum, ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, one_mul]
  · simp_rw [norm_pow_eq_sum hp, Finset.mul_sum, hpow, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have he : (1 / 2 : ℝ) * (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      ring
    calc
      _ = ((1 / 2 : ℝ) * (2 : ℝ) ^ p) * w i * ((A j) ^ p * |x i j| ^ p) := by ring
      _ = _ := by rw [he, hsingle]; ring

private theorem subquadratic_gram_contradiction {d : ℕ} (hd : 6 ≤ d + 1)
    (hmod : (d + 1) % 4 ≠ 0) {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (w : Fin (d + 1) → ℝ) (x : Fin (d + 1) → Fin d → ℝ) (B : Fin d → ℝ)
    (_hw₀ : ∀ i, 0 ≤ w i) (hB : ∀ j, 0 ≤ B j) :
    let n : ℝ := (d : ℝ) + 1
    let h := (p - 1) * (2 - p)
    let τ := h / (280 * n ^ 2)
    let V := τ / (h / 4)
    let μ (j : Fin d) := ∑ i, w i * |x i j|
    let e (i : Fin (d + 1)) (j : Fin d) := binarySign (x i j)
    let B' (j : Fin d) := if (67 / 100 : ℝ) ≤ μ j then B j * (μ j) ^ p else 0
    let z (j : Fin d) := Real.sqrt (n * B' j) / 2 * ((∑ i, (e i j : ℝ)) / n)
    (∑ i, ∑ k, (binaryDistance p x B μ i k - if i = k then 0 else 1) ^ 2) ≤
      (2 * n / (97 / 100) * Real.sqrt ((2 / (67 / 100 : ℝ) ^ 2) * V) +
        n ^ 2 * V / ((97 / 100) * (1 - 67 / 100) ^ 2) + n ^ 2 * τ / (97 / 100) ^ 2) ^ 2 →
    (∑ j, z j ^ 2) ≤ n / 4 * (Real.sqrt (V / (67 / 100)) + Real.sqrt (2 * n * τ)) ^ 2 →
    False := by
  classical
  dsimp only
  let n : ℝ := (d : ℝ) + 1
  let h := (p - 1) * (2 - p)
  let τ := h / (280 * n ^ 2)
  let V := τ / (h / 4)
  let μ (j : Fin d) := ∑ i, w i * |x i j|
  let e (i : Fin (d + 1)) (j : Fin d) := binarySign (x i j)
  let B' (j : Fin d) := if (67 / 100 : ℝ) ≤ μ j then B j * (μ j) ^ p else 0
  let T (i : Fin (d + 1)) (j : Fin d) := Real.sqrt (B' j) / 2 * (e i j : ℝ)
  let z (j : Fin d) := Real.sqrt (n * B' j) / 2 * ((∑ i, (e i j : ℝ)) / n)
  let Z := ∑ j, z j ^ 2
  let E := n / (97 / 100) * Real.sqrt (2 * τ / ((67 / 100) ^ 2 * (1 / 4) * h)) +
    n ^ 2 * τ / (2 * (1 / 4) * h * (97 / 100) * (1 - 67 / 100) ^ 2) +
    n ^ 2 * τ / (2 * (97 / 100) ^ 2)
  have hn : 0 < n := by dsimp [n]; positivity
  have hh : 0 < h := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hp₂)
  have hh₁ : h ≤ 1 / 4 := by dsimp [h]; nlinarith [sq_nonneg (p - 3 / 2)]
  have hτ : 0 ≤ τ := div_nonneg hh.le (by positivity)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hBn (k : Fin d) : 0 ≤ B' k := by
    dsimp [B']
    split
    · exact mul_nonneg (hB k) (Real.rpow_nonneg (by linarith) _)
    · exact le_rfl
  intro hDist hBal
  have he (i : Fin (d + 1)) (j : Fin d) : e i j = 1 ∨ e i j = -1 := by
    unfold e binarySign
    split <;> simp
  have hdiff (i k : Fin (d + 1)) (j : Fin d) :
      (T i j - T k j) ^ 2 = if e i j = e k j then 0 else B' j := by
    have hs := Real.sq_sqrt (hBn j)
    rcases he i j with hi | hi <;> rcases he k j with hk | hk <;>
      simp only [T, hi, hk, Int.cast_one, Int.cast_neg, ite_true, sub_self,
        mul_one, zero_pow (by decide : (2 : ℕ) ≠ 0)] <;> norm_num <;> nlinarith
  have hDist' (i k : Fin (d + 1)) : (∑ j, (T i j - T k j) ^ 2) =
      binaryDistance p x B μ i k := by
    unfold binaryDistance
    apply Finset.sum_congr rfl
    intro j _
    rw [hdiff]
  have hEeq : 2 * E =
      2 * n / (97 / 100) * Real.sqrt ((2 / (67 / 100 : ℝ) ^ 2) * V) +
        n ^ 2 * V / ((97 / 100) * (1 - 67 / 100) ^ 2) + n ^ 2 * τ / (97 / 100) ^ 2 := by
    have hs : ((2 / (67 / 100 : ℝ) ^ 2) * V) = 2 * τ / ((67 / 100) ^ 2 * (1 / 4) * h) := by
      dsimp [V]
      field_simp
    rw [hs]
    dsimp [E, V]
    field_simp
  have hdist : (∑ i, ∑ k, ((∑ j, (T i j - T k j) ^ 2) - if i = k then 0 else 1) ^ 2)
      ≤ (2 * E) ^ 2 := by
    simp_rw [hDist', hEeq]
    exact hDist
  have hgram := augmented_gram_error_of_distances T hE hdist
  have hz (j : Fin d) : Real.sqrt n * ((∑ i, T i j) / n) = z j := by
    dsimp [T, z]
    rw [← Finset.mul_sum, Real.sqrt_mul hn.le]
    ring
  change (∑ i, ∑ k, ((∑ j, gramAugment T (Real.sqrt (1 / (2 * n))) i j *
    gramAugment T (Real.sqrt (1 / (2 * n))) k j) - if i = k then 1 / 2 else 0) ^ 2) ≤
      (E + ∑ j, (Real.sqrt n * ((∑ i, T i j) / n)) ^ 2) ^ 2 +
        ∑ j, (Real.sqrt n * ((∑ i, T i j) / n)) ^ 2 at hgram
  simp only [hz] at hgram
  let e' (i : Fin (d + 1)) : Fin (d + 1) → ℤ := Fin.cases 1 (e i)
  let t' : Fin (d + 1) → ℝ := Fin.cases (Real.sqrt (1 / (2 * n))) (fun j => Real.sqrt (B' j) / 2)
  have he' (i j : Fin (d + 1)) : e' i j = 1 ∨ e' i j = -1 := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact Or.inl rfl
    · exact he i k
  have hT (i j : Fin (d + 1)) : gramAugment T (Real.sqrt (1 / (2 * n))) i j =
      t' j * (e' i j : ℝ) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [gramAugment, t', e']
    · rfl
  simp only [hT] at hgram
  have hZ : Z ≤ n / 4 * (Real.sqrt (τ / ((1 / 4) * h * (67 / 100))) +
      Real.sqrt (2 * n * τ)) ^ 2 := by
    have hev : V / (67 / 100) = τ / ((1 / 4) * h * (67 / 100)) := by
      dsimp [V]
      field_simp
    rw [← hev]
    exact hBal
  exact subquadratic_binary_obstruction hd hmod e' he' t' hh hh₁ hE
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by simpa only [Nat.cast_add, Nat.cast_one] using (le_refl E))
    (by simpa only [Nat.cast_add, Nat.cast_one] using hZ) hgram

private theorem normalized_weighted_pair_sum {m d : ℕ} (p : ℝ)
    (w : Fin m → ℝ) (x : Fin m → Fin d → ℝ) (B : Fin d → ℝ) :
    (∑ i, ∑ k, w i * w k * normalizedDistance p x B i k) =
      (2 : ℝ) ^ (-p) * (∑ j, B j * (∑ i, ∑ k, w i * w k * |x i j - x k j| ^ p)) := by
  unfold normalizedDistance
  simp only [Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ j, (2 : ℝ) ^ (-p) * (B j * (w i * w k * |x i j - x k j| ^ p)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, ∑ k, (2 : ℝ) ^ (-p) * (B j * (w i * w k * |x i j - x k j| ^ p)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem binary_error_from_weights {m : ℕ} {w : Fin m → ℝ} (hw : ∑ i, w i = 1)
    (D : Fin m → Fin m → ℝ) (hdiag : ∀ i, D i i = 0) :
    (∑ i, ∑ k, if i = k then 0 else w i * w k * (1 - D i k)) =
      (1 - ∑ i, w i ^ 2) - ∑ i, ∑ k, w i * w k * D i k := by
  classical
  have h (i k : Fin m) :
      (if i = k then 0 else w i * w k * (1 - D i k)) =
        w i * w k - (if i = k then w i ^ 2 else 0) - w i * w k * D i k := by
    split_ifs with h
    · subst k
      rw [hdiag]
      ring
    · ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private theorem normalized_cloud_weighted_bound {d : ℕ} (hd : 6 ≤ d + 1)
    (hmod : (d + 1) % 4 ≠ 0) {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (v : Fin (d + 1) → CoordinateSpace p d) (w : Fin (d + 1) → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (hdiam : ∀ i k, ‖v i - v k‖ ≤ 1) :
    ∑ i, w i * ‖v i - ∑ k, w k • v k‖ ^ p ≤
      (2 : ℝ) ^ (1 - p) * (1 - 1 / ((d : ℝ) + 1) -
        (p - 1) * (2 - p) / (280 * ((d : ℝ) + 1) ^ 2)) := by
  classical
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le⟩
  let n : ℝ := (d : ℝ) + 1
  let h := (p - 1) * (2 - p)
  let τ := h / (280 * n ^ 2)
  let V := τ / (h / 4)
  let c : ℝ := 97 / 100
  let θ : ℝ := 67 / 100
  have hn : 0 < n := by dsimp [n]; positivity
  have hh : 0 < h := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hp₂)
  have hh₁ : h ≤ 1 / 4 := by dsimp [h]; nlinarith [sq_nonneg (p - 3 / 2)]
  have hp₀ : 0 < p := by linarith
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hV : 0 ≤ V := div_nonneg hτ (by positivity)
  have hm : 0 < d + 1 := by omega
  obtain ⟨x, B, hB, hbound, hx, htop, hpair, hcost⟩ :=
    normalize_weighted_cloud hm hp.le v w hw
  let D := normalizedDistance p x B
  have hD (i k : Fin (d + 1)) : D i k = ‖v i - v k‖ ^ p := hpair i k
  have hD₀ (i : Fin (d + 1)) : D i i = 0 := by
    rw [hD, sub_self, norm_zero, Real.zero_rpow hp₀.ne']
  have hD₁ (i k : Fin (d + 1)) : D i k ≤ 1 := by
    rw [hD, ← Real.one_rpow p]
    exact Real.rpow_le_rpow (norm_nonneg _) (hdiam i k) hp₀.le
  have hP := normalized_weighted_pair_sum p w x B
  have hpairle : (2 : ℝ) ^ (-p) *
      (∑ j, B j * (∑ i, ∑ k, w i * w k * |x i j - x k j| ^ p)) ≤ 1 - ∑ i, w i ^ 2 := by
    rw [← hP, ← sub_nonneg, ← binary_error_from_weights hw D hD₀]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => by
      split
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (hw₀ i) (hw₀ k)) (sub_nonneg.mpr (hD₁ i k))
  by_contra! hlarge
  have hnear : 1 - 1 / n - (1 / 2 : ℝ) * (∑ j, B j * (∑ i, w i * |x i j| ^ p)) ≤ τ := by
    rw [hcost]
    have ht := mul_lt_mul_of_pos_left hlarge (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (p - 1))
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero, one_mul] at ht
    dsimp [n, τ, h]
    linarith
  obtain ⟨hwmin, hv, hω, hdiamLoss, hL⟩ := near_extremal_scalar_control hd hp hp₂
    w x B hw₀ hw hB hx hbound hpairle (by simpa only [Nat.cast_add, Nat.cast_one] using hnear)
  have hv' : (∑ j, B j * (∑ i, w i * (|x i j| - ∑ k, w k * |x k j|) ^ 2)) ≤ V := by
    apply (le_div_iff₀ (by positivity : 0 < h / 4)).mpr
    rw [mul_comm]
    simpa only [Nat.cast_add, Nat.cast_one] using hv
  obtain ⟨hRet, hRetB⟩ := retained_coordinate_mass hp.le hp₂.le w x B hw₀ hw hB hbound hL
  have hDrop := discarded_coordinate_mass hm w x B hw₀ hB hwmin htop hv'
  have hLoss : (∑ i, ∑ k, if i = k then 0 else w i * w k * (1 - D i k)) ≤ τ := by
    rw [binary_error_from_weights hw D hD₀, hP]
    simpa only [Nat.cast_add, Nat.cast_one] using hdiamLoss
  have hDist := binary_distance_approximation hp.le hp₂.le w x B hw₀ hw hB hwmin hbound
    hv' hRetB hDrop hD₁ hLoss
  have hDistSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hDist 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => sq_nonneg _)] at hDistSq
  have hBal := sign_column_mean_budget hm hp.le (by norm_num : (0 : ℝ) < 67 / 100)
    w x B hw₀ hw hB hx hbound hv' (show _ ≤ τ by simpa only [Nat.cast_add, Nat.cast_one] using hω) hRet
  exact subquadratic_gram_contradiction hd hmod hp hp₂ w x B hw₀ hB
    (by simpa only [Nat.cast_add, Nat.cast_one] using hDistSq)
    (by simpa only [Nat.cast_add, Nat.cast_one, binarySign] using hBal)

private theorem subquadratic_hull_from_weighted {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (B : ℝ)
    (hweighted : ∀ (v : Fin (d + 1) → CoordinateSpace p d)
      (w : Fin (d + 1) → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        (∀ i j, ‖v i - v j‖ ≤ 1) →
        ∑ i, w i * ‖v i - ∑ j, w j • v j‖ ^ p ≤ B)
    (s : Finset (CoordinateSpace p d)) (hs : s.Nonempty) {D : ℝ}
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ D) :
    ∃ c ∈ convexHull ℝ (s : Set (CoordinateSpace p d)),
      ∀ y ∈ s, ‖y - c‖ ^ p ≤ B * D ^ p := by
  classical
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  have hp₀ : 0 < p := by linarith
  obtain ⟨x, hx⟩ := hs
  have hD : 0 ≤ D := by simpa using hdiam x hx x hx
  rcases eq_or_lt_of_le hD with hzero | hpos
  · refine ⟨x, subset_convexHull ℝ _ hx, fun y hy => ?_⟩
    have hyx : ‖y - x‖ = 0 := le_antisymm ((hdiam y hy x hx).trans hzero.symm.le) (norm_nonneg _)
    rw [hyx, ← hzero, Real.zero_rpow hp₀.ne', mul_zero]
  have hdim : Module.finrank ℝ (CoordinateSpace p d) = d := by
    rw [Module.finrank_eq_card_basis (PiLp.basisFun (ENNReal.ofReal p) ℝ (Fin d)), Fintype.card_fin]
  apply exists_hull_center_of_small_cloud s ⟨x, hx⟩ hp hdiam
  intro t ht hcard hdist
  have hc : t.card ≤ d + 1 := by simpa only [hdim] using hcard
  have hpos' := Finset.card_pos.mpr ht
  let idx (i : Fin (d + 1)) : Fin t.card :=
    if h : (i : ℕ) < t.card then ⟨i, h⟩ else ⟨0, hpos'⟩
  have hidx : Function.Surjective idx := by
    intro i
    refine ⟨⟨i, i.isLt.trans_le hc⟩, ?_⟩
    simp only [idx, dite_eq_left i.isLt, Fin.eta]
  let e : t ≃ Fin t.card := Fintype.equivFinOfCardEq (Fintype.card_coe t)
  let v (i : Fin (d + 1)) : CoordinateSpace p d := (e.symm (idx i)).val
  have hrange : range v = (t : Set (CoordinateSpace p d)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm (idx i)).property
    · intro hy
      obtain ⟨i, hi⟩ := hidx (e ⟨y, hy⟩)
      exact ⟨i, by simp [v, hi]⟩
  have hcost (w : Fin (d + 1) → ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) :
      ∑ i, w i * ‖v i - ∑ j, w j • v j‖ ^ p ≤ B * D ^ p := by
    let v' (i : Fin (d + 1)) := D⁻¹ • v i
    have hdist' (i j : Fin (d + 1)) : ‖v' i - v' j‖ ≤ 1 := by
      change ‖D⁻¹ • v i - D⁻¹ • v j‖ ≤ 1
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hD)]
      exact (mul_le_mul_of_nonneg_left (hdist _ (e.symm (idx i)).property _
        (e.symm (idx j)).property) (inv_nonneg.mpr hD)).trans_eq (inv_mul_cancel₀ hpos.ne')
    have h := hweighted v' w hw₀ hw hdist'
    have hterm (i : Fin (d + 1)) :
        v' i - ∑ j, w j • v' j = D⁻¹ • (v i - ∑ j, w j • v j) := by
      dsimp [v']
      rw [smul_sub, Finset.smul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact smul_comm _ _ _
    simp_rw [hterm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hD),
      Real.mul_rpow (inv_nonneg.mpr hD) (norm_nonneg _), Real.inv_rpow hD,
      mul_left_comm (w _), ← Finset.mul_sum] at h
    rw [← div_eq_inv_mul] at h
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hpos _)).mp h
  obtain ⟨c, hc, hfit⟩ := exists_hull_center_of_weighted_cost v hp hcost
  refine ⟨c, hrange ▸ hc, fun y hy => ?_⟩
  obtain ⟨i, rfl⟩ : y ∈ range v := hrange.symm ▸ hy
  exact hfit i


/-- A finite hull center saves `(p-1)(2-p)/(280(d+1)^2)` in the
dimension-dependent powered radius when the augmented order excludes Hadamard
orthogonality. -/
theorem lp_hull_radius_saving_lt_two {d : ℕ} (hd : 6 ≤ d + 1) (hmod : ¬ 4 ∣ d + 1)
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (s : Finset (CoordinateSpace p d)) (hs : s.Nonempty) {D : ℝ}
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ D) :
    ∃ c ∈ convexHull ℝ (s : Set (CoordinateSpace p d)), ∀ y ∈ s,
      ‖y - c‖ ^ p ≤ (2 : ℝ) ^ (1 - p) * (1 - 1 / ((d : ℝ) + 1) -
        (p - 1) * (2 - p) / (280 * ((d : ℝ) + 1) ^ 2)) * D ^ p := by
  exact subquadratic_hull_from_weighted hp.le _
    (normalized_cloud_weighted_bound hd (by omega) hp hp₂) s hs hdiam

end SimpleGraph.LpHullGap
