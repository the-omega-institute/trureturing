/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenClusterGeometry
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parallel cluster directions have coherent signs and controlled correlation errors. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.FrameTransfer

/-! # Correlations of dimension-seven cluster directions -/

namespace KLLChordalGap

open Finset
open scoped BigOperators

private theorem dot_change {d : ℕ} (x y u v : Fin d → ℝ) :
    dot x y - dot u v = dot (x-u) y + dot u (y-v) := by
  unfold dot
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring

private theorem dot_symm' {d : ℕ} (x y : Fin d → ℝ) :
    dot x y = dot y x := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem dot_close_square {d : ℕ} (x a : Fin d → ℝ)
    (hx : dot x x = 1) (ha : dot a a = 1) :
    dot (x-a) (x-a) = 2 * (1 - dot x a) := by
  have he : dot (x-a) (x-a) = dot x x - (dot x a + dot a x) + dot a a := by
    unfold dot
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; ring
  rw [he, hx, ha, dot_symm' a x]
  ring

private theorem dot_close_norm {d : ℕ} (x a : Fin d → ℝ)
    (hx : dot x x = 1) (ha : dot a a = 1) (hxa : 249/250 ≤ dot x a) :
    Real.sqrt (dot (x-a) (x-a)) ≤ 9/100 := by
  rw [dot_close_square x a hx ha, Real.sqrt_le_iff]
  constructor <;> linarith

private theorem dot_near {d : ℕ} (x y a b : Fin d → ℝ)
    (hx : dot x x = 1) (hy : dot y y = 1) (ha : dot a a = 1) (hb : dot b b = 1)
    (hxa : 249/250 ≤ dot x a) (hyb : 249/250 ≤ dot y b) :
    |dot x y - dot a b| ≤ 9/50 := by
  rw [dot_change x y a b]
  apply (abs_add_le _ _).trans
  have h₁ := dot_abs_le_mul_sqrt (x-a) y
  have h₂ := dot_abs_le_mul_sqrt a (y-b)
  rw [hy, Real.sqrt_one, mul_one] at h₁
  rw [ha, Real.sqrt_one, one_mul] at h₂
  linarith only [h₁.trans (dot_close_norm x a hx ha hxa),
    h₂.trans (dot_close_norm y b hy hb hyb)]

private theorem quartic7 (t : ℝ) :
    kllQ 7 t = (27 / 32 : ℝ) * (1-t) * (t-1/3)^2 * (t+5/3) := by
  have hs : kllS 7 = 1/3 := by norm_num [kllS]
  have hc : kllC 7 = 27/32 := by norm_num [kllC, hs]
  rw [kllQ, hs, hc]
  ring

/-- Any unit direction can lie in the parallel cluster of at most one anchor
when the two anchors' absolute pairing is at most two fifths. -/
theorem seven_clusters_disjoint (x a b : Fin 7 → ℝ)
    (hx : dot x x = 1) (ha : dot a a = 1) (hb : dot b b = 1)
    (h : |dot a b| ≤ 2/5) (hxa : 249/250 ≤ |dot x a|) :
    |dot x b| < 249/250 := by
  let y := if 0 ≤ dot x a then x else -x
  have hyy : dot y y = 1 := by
    unfold y
    split
    · exact hx
    · simpa only [dot, Pi.neg_apply, neg_mul_neg] using hx
  have hay : dot y a = |dot x a| := by
    unfold y
    split_ifs with hh
    · rw [abs_of_nonneg hh]
    · rw [abs_of_neg (lt_of_not_ge hh)]
      simp only [dot, Pi.neg_apply, neg_mul, sum_neg_distrib]
  have hby : |dot y b| = |dot x b| := by
    unfold y
    split
    · rfl
    · have hneg : dot (-x) b = -dot x b := by
        simp only [dot, Pi.neg_apply, neg_mul, sum_neg_distrib]
      rw [hneg, abs_neg]
  have hya : 249/250 ≤ dot y a := hay ▸ hxa
  have he : dot y b - dot a b = dot (y-a) b := by
    have hz : dot a (b-b) = 0 := by simp [dot]
    rw [dot_change y b a b, hz, add_zero]
  have hd := dot_abs_le_mul_sqrt (y-a) b
  rw [hb, Real.sqrt_one, mul_one, ← he] at hd
  have hpp := abs_add_le (dot y b - dot a b) (dot a b)
  rw [sub_add_cancel, hby] at hpp
  linarith only [hpp, hd, dot_close_norm y a hyy ha hya, h]

/-- A same-cluster signed pairing controls its variance through the quartic. -/
theorem seven_cluster_same_bound (x y a : Fin 7 → ℝ)
    (hx : dot x x = 1) (hy : dot y y = 1) (ha : dot a a = 1)
    (hxa : 249/250 ≤ dot x a) (hya : 249/250 ≤ dot y a) :
    (94/100 : ℝ) * (1 - dot x y) ≤ kllQ 7 |dot x y| ∧
    (86/100 : ℝ) * (dot x y - 1)^2 ≤ kllQ 7 |dot x y| := by
  let t := dot x y
  have hd : dot (x-a) (y-a) = t - dot x a - dot y a + 1 := by
    rw [← ha, dot_symm' y a]
    unfold t dot
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; ring
  have hCS := dot_abs_le_mul_sqrt (x-a) (y-a)
  have hn (z : Fin 7 → ℝ) (hz : dot z z = 1) (hza : 249/250 ≤ dot z a) :
      Real.sqrt (dot (z-a) (z-a)) ≤ Real.sqrt (1/125) := by
    apply Real.sqrt_le_sqrt
    rw [dot_close_square z a hz ha]
    linarith
  have hprod := mul_le_mul (hn x hx hxa) (hn y hy hya) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)
  rw [← pow_two, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/125)] at hprod
  have ht : (123/125 : ℝ) ≤ t := by
    linarith only [hd, hCS.trans hprod, neg_abs_le (dot (x-a) (y-a)), hxa, hya]
  have ht₁ : t ≤ 1 := (le_abs_self _).trans (dot_abs_le_one _ _ hx hy)
  have hnn : 0 ≤ t := by linarith
  change (94/100 : ℝ) * (1-t) ≤ kllQ 7 |t| ∧
    (86/100 : ℝ) * (t-1)^2 ≤ kllQ 7 |t|
  rw [abs_of_nonneg hnn, quartic7]
  have hf : (94/100 : ℝ) ≤ (27/32 : ℝ)*(t-1/3)^2*(t+5/3) := by
    have h := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 123/125-1/3)
      (show 0 ≤ t-1/3 by linarith)).mpr (show 123/125-1/3 ≤ t-1/3 by linarith)
    have h' := mul_le_mul h (show (123/125 : ℝ)+5/3 ≤ t+5/3 by linarith)
      (by norm_num) (sq_nonneg _)
    nlinarith only [h']
  have hα := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr ht₁)
  constructor
  · nlinarith only [hα]
  · have hsq : (1-t)^2 ≤ 1-t := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) hnn]
    have hz := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (86/100 : ℝ) by norm_num)
    nlinarith only [hα, hz, ht₁]

/-- Across distinct clusters, the quartic controls the error from the signed
reference Gram entry. -/
theorem seven_cluster_distinct_bound (x y a b : Fin 7 → ℝ)
    (hx : dot x x = 1) (hy : dot y y = 1) (ha : dot a a = 1) (hb : dot b b = 1)
    (hxa : 249/250 ≤ dot x a) (hyb : 249/250 ≤ dot y b)
    {h : ℝ} (hh : |h| = 1/3) (he : |dot a b - h| ≤ 3/400) :
    (86/100 : ℝ) * (dot x y - h)^2 ≤ kllQ 7 |dot x y| := by
  let t := dot x y
  have hz := abs_add_le (t - dot a b) (dot a b - h)
  have hh' : |t - h| ≤ 3/16 := by
    rw [sub_add_sub_cancel] at hz
    linarith only [hz, he, dot_near x y a b hx hy ha hb hxa hyb]
  have hp : |t| ≤ 53/100 := by
    have hz' := abs_add_le (t-h) h
    rw [sub_add_cancel, hh] at hz'
    linarith only [hz', hh']
  have heq : (t-h)^2 = (|t|-1/3)^2 := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/3)).mp hh with hn | hn
    · have hpos : 0 ≤ t := by
        have hz' := (abs_le.mp hh').1
        linarith only [hn, hz']
      rw [hn, abs_of_nonneg hpos]
    · have hneg : t < 0 := by
        have hz' := (abs_le.mp hh').2
        linarith only [hn, hz']
      rw [hn, abs_of_neg hneg]
      ring
  change (86/100 : ℝ) * (t-h)^2 ≤ _
  rw [heq, quartic7]
  have hco : (86/100 : ℝ) ≤ (27/32 : ℝ)*(1-|t|)*(|t|+5/3) := by
    nlinarith only [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr hp), hp]
  have hb' := mul_le_mul_of_nonneg_right hco (sq_nonneg (|t|-1/3))
  nlinarith only [hb']

end KLLChordalGap
