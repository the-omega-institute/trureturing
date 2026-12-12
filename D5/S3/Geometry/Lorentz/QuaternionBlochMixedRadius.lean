/- GID: D5/S3/Geometry/Lorentz/QuaternionBlochMixedRadius
   generality: I
   mirror-B: D5/B/S3/Geometry/Lorentz/QuaternionBlochMixedRadius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Attain the Euclidean secant maximum across distinct Bloch radii. -/

import D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral

/-! Attainment of the Euclidean secant maximum across distinct Bloch radii. -/

open scoped InnerProductSpace Matrix
open D5.S3.Geometry.Lorentz.QuaternionBlochCenter (BlochVec)
open D5.S3.Geometry.Hyperbolic.BlochBallKleinModel (blochFilter)
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum (blochMatrix)
open D5.S3.Geometry.Lorentz.QuaternionBlochNoncentral.Aligned (gain axial transverse axialDen ordered alignedMap
  aligned_normalized aligned_parameters)

set_option autoImplicit false

noncomputable section
namespace D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadius

private def height (e x : BlochVec) : ℝ := ⟪e, x⟫_ℝ

private def perp (e x : BlochVec) : BlochVec := x - height e x • e

private def secantSq (f : BlochVec → BlochVec) (x y : BlochVec) : ℝ :=
  ‖f x - f y‖ ^ 2 / ‖x - y‖ ^ 2

private theorem unit_inner (e : BlochVec) (he : ‖e‖ = 1) : ⟪e, e⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, he, one_pow]

private theorem perp_inner (e x : BlochVec) (he : ‖e‖ = 1) : ⟪e, perp e x⟫_ℝ = 0 := by
  simp only [perp, height, inner_sub_right, inner_smul_right]
  rw [unit_inner e he]
  ring

private theorem den_floor (e x : BlochVec) (he : ‖e‖ = 1) (k : ℝ) (hk : 0 ≤ k) :
    1 - k * ‖x‖ ≤ axialDen e k x := by
  have h := (abs_le.mp (abs_real_inner_le_norm e x)).1
  rw [he, one_mul] at h
  unfold axialDen
  linarith only [mul_le_mul_of_nonneg_left h hk]

private theorem den_positive (e x : BlochVec) (he : ‖e‖ = 1) (k : ℝ)
    (hk : 0 ≤ k) (hk₁ : k < 1) (hx : ‖x‖ ≤ 1) : 0 < axialDen e k x := by
  apply lt_of_lt_of_le _ (den_floor e x he k hk)
  linarith only [hk₁, mul_le_mul_of_nonneg_left hx hk]

private theorem split_map (e x : BlochVec) (k h : ℝ) :
    alignedMap e k h x = (h / axialDen e k x) • perp e x +
      ((height e x + k) / axialDen e k x) • e := by
  unfold alignedMap perp height
  rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
  rw [div_eq_mul_inv h, div_eq_mul_inv (_ + _)]
  module

/-- Orthogonal axial and transverse contributions with their actual input denominators. -/
private theorem distance_sq_split (e x y : BlochVec) (he : ‖e‖ = 1) (k h : ℝ)
    (hh : h ^ 2 = 1 - k ^ 2) (hdx : 0 < axialDen e k x) (hdy : 0 < axialDen e k y) :
    let d := axialDen e k x
    let d' := axialDen e k y
    ‖alignedMap e k h x - alignedMap e k h y‖ ^ 2 =
      (h ^ 2 * (height e x - height e y) / (d * d')) ^ 2 +
      (h / (d * d')) ^ 2 * ‖d' • perp e x - d • perp e y‖ ^ 2 := by
  dsimp only
  let d := axialDen e k x
  let d' := axialDen e k y
  have hax : (height e x + k) / d - (height e y + k) / d' =
      h ^ 2 * (height e x - height e y) / (d * d') := by
    field_simp [show d ≠ 0 from hdx.ne', show d' ≠ 0 from hdy.ne']
    unfold d d' axialDen height
    linear_combination -(⟪e,x⟫_ℝ - ⟪e,y⟫_ℝ) * hh
  have htrans : (h / d) • perp e x - (h / d') • perp e y =
      (h / (d * d')) • (d' • perp e x - d • perp e y) := by
    rw [smul_sub, smul_smul, smul_smul]
    have hx : h / (d * d') * d' = h / d := by
      field_simp [show d ≠ 0 from hdx.ne', show d' ≠ 0 from hdy.ne']
    have hy : h / (d * d') * d = h / d' := by
      field_simp [show d ≠ 0 from hdx.ne', show d' ≠ 0 from hdy.ne']
    rw [hx, hy]
  rw [split_map e x, split_map e y, add_sub_add_comm, ← sub_smul]
  change ‖((h / d) • perp e x - (h / d') • perp e y) +
    ((height e x + k) / d - (height e y + k) / d') • e‖ ^ 2 = _
  rw [hax, htrans, norm_add_sq_real]
  have ho : ⟪d' • perp e x - d • perp e y, e⟫_ℝ = 0 := by
    rw [real_inner_comm]
    simp [inner_sub_right, inner_smul_right, perp_inner e _ he]
  simp only [real_inner_smul_left, inner_smul_right, ho, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, he, mul_one, mul_pow, sq_abs]
  ring

private theorem pairing (e : BlochVec) (he : ‖e‖ = 1) (k h : ℝ)
    (hh : h ^ 2 = 1 - k ^ 2) (x y : BlochVec)
    (hx : axialDen e k x ≠ 0) (hy : axialDen e k y ≠ 0) :
    1 - ⟪alignedMap e k h x, alignedMap e k h y⟫_ℝ =
      h^2 * (1 - ⟪x, y⟫_ℝ) / (axialDen e k x * axialDen e k y) := by
  simp only [alignedMap, real_inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, unit_inner e he,
    show ⟪x, e⟫_ℝ = ⟪e, x⟫_ℝ from real_inner_comm _ _]
  field_simp [hx, hy]
  unfold axialDen
  linear_combination (⟪e,x⟫_ℝ * ⟪e,y⟫_ℝ - 1) * hh

/-- The unequal-radius correction has a sign determined by the two axial coordinates. -/
private theorem mixed_distance_sq (e x y : BlochVec) (he : ‖e‖ = 1) (k h A B : ℝ)
    (hh : h ^ 2 = 1 - k ^ 2) (hx : ‖x‖ = A) (hy : ‖y‖ = B)
    (hdx : 0 < axialDen e k x) (hdy : 0 < axialDen e k y) :
    let d := axialDen e k x
    let d' := axialDen e k y
    ‖alignedMap e k h x - alignedMap e k h y‖ ^ 2 =
      h ^ 2 / (d * d') * ‖x - y‖ ^ 2 +
      h ^ 2 * (d' - d) * ((1 - B ^ 2) * d - (1 - A ^ 2) * d') / (d * d') ^ 2 := by
  dsimp only
  have hxy := pairing e he k h hh x y hdx.ne' hdy.ne'
  have hxx := pairing e he k h hh x x hdx.ne' hdx.ne'
  have hyy := pairing e he k h hh y y hdy.ne' hdy.ne'
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx] at hxx
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy] at hyy
  rw [norm_sub_sq_real, norm_sub_sq_real x y, hx, hy]
  generalize axialDen e k x = d at hdx hxy hxx ⊢
  generalize axialDen e k y = d' at hdy hxy hyy ⊢
  field_simp [hdx.ne', hdy.ne'] at hxy hxx hyy ⊢
  linear_combination 2 * d * d' * hxy - d'^2 * hxx - d^2 * hyy

private def correction (h A B d d' : ℝ) : ℝ :=
  h ^ 2 * (d' - d) * ((1 - B ^ 2) * d - (1 - A ^ 2) * d') / (d * d') ^ 2

private theorem radius_gap (x y : BlochVec) {A B : ℝ} (hx : ‖x‖ = A) (hy : ‖y‖ = B) :
    A - B ≤ ‖x - y‖ := by
  have ht := norm_add_le (x - y) y
  rw [sub_add_cancel, hx, hy] at ht
  linarith only [ht]

private theorem mixed_secant_sq (e x y : BlochVec) (he : ‖e‖ = 1) (k h A B : ℝ)
    (hh : h ^ 2 = 1 - k ^ 2) (hx : ‖x‖ = A) (hy : ‖y‖ = B) (hBA : B < A)
    (hdx : 0 < axialDen e k x) (hdy : 0 < axialDen e k y) :
    let d := axialDen e k x
    let d' := axialDen e k y
    secantSq (alignedMap e k h) x y =
      h ^ 2 / (d * d') + correction h A B d d' / ‖x - y‖ ^ 2 := by
  dsimp only
  have hg := (sub_pos.mpr hBA).trans_le (radius_gap x y hx hy)
  rw [secantSq, mixed_distance_sq e x y he k h A B hh hx hy hdx hdy, add_div,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hg.ne')]
  rfl

private theorem perp_decomp (e x : BlochVec) : perp e x + height e x • e = x :=
  sub_add_cancel _ _

private theorem norm_sep (e : BlochVec) (he : ‖e‖ = 1) (p : BlochVec)
    (hp : ⟪e, p⟫_ℝ = 0) (z : ℝ) :
    ‖p + z • e‖ ^ 2 = ‖p‖ ^ 2 + z ^ 2 := by
  rw [norm_add_sq_real, real_inner_comm (z • e) p, real_inner_smul_left, hp,
    norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
  ring

private theorem norm_sub_sep (e x y : BlochVec) (he : ‖e‖ = 1) :
    ‖x - y‖ ^ 2 = ‖perp e x - perp e y‖ ^ 2 + (height e x - height e y) ^ 2 := by
  conv_lhs => rw [← perp_decomp e x, ← perp_decomp e y]
  rw [add_sub_add_comm, ← sub_smul]
  apply norm_sep e he
  simp [inner_sub_right, perp_inner e _ he]

private theorem meridian_coords (e j x : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (hej : ⟪e, j⟫_ℝ = 0) (u : ℝ) (hu : u ^ 2 = ‖perp e x‖ ^ 2) :
    height e (u • j + height e x • e) = height e x ∧
    perp e (u • j + height e x • e) = u • j ∧
    ‖u • j + height e x • e‖ = ‖x‖ := by
  have hheight : height e (u • j + height e x • e) = height e x := by
    simp only [height, inner_add_right, inner_smul_right, hej, unit_inner e he, mul_zero,
      mul_one, zero_add]
  have hjorth : ⟪e, u • j⟫_ℝ = 0 := by simp [inner_smul_right, hej]
  have hn : ‖u • j + height e x • e‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sep e he _ hjorth, norm_smul, hj, mul_one, Real.norm_eq_abs, sq_abs, hu]
    conv_rhs => rw [← perp_decomp e x, norm_sep e he _ (perp_inner e x he)]
  exact ⟨hheight, by rw [perp, hheight, add_sub_cancel_right],
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn⟩

private theorem axial_comparison (e x y x' y' : BlochVec) (he : ‖e‖ = 1)
    (k h A B : ℝ) (hh : h ^ 2 = 1 - k ^ 2) (hx : ‖x‖ = A) (hy : ‖y‖ = B)
    (hBA : B < A) (hx' : ‖x'‖ = A) (hy' : ‖y'‖ = B)
    (hz : height e x' = height e x) (hw : height e y' = height e y)
    (hdx : 0 < axialDen e k x) (hdy : 0 < axialDen e k y) :
    let C := correction h A B (axialDen e k x) (axialDen e k y)
    (0 ≤ C ∧ ‖x' - y'‖ ^ 2 ≤ ‖x - y‖ ^ 2 ∨
      C ≤ 0 ∧ ‖x - y‖ ^ 2 ≤ ‖x' - y'‖ ^ 2) →
    secantSq (alignedMap e k h) x y ≤ secantSq (alignedMap e k h) x' y' := by
  dsimp only
  intro hsign
  have hz' : axialDen e k x' = axialDen e k x := by
    change 1 + k * height e x' = 1 + k * height e x
    rw [hz]
  have hw' : axialDen e k y' = axialDen e k y := by
    change 1 + k * height e y' = 1 + k * height e y
    rw [hw]
  have hg := (sub_pos.mpr hBA).trans_le (radius_gap x y hx hy)
  have hg' := (sub_pos.mpr hBA).trans_le (radius_gap x' y' hx' hy')
  rw [mixed_secant_sq e x y he k h A B hh hx hy hBA hdx hdy,
    mixed_secant_sq e x' y' he k h A B hh hx' hy' hBA (hz'.symm ▸ hdx) (hw'.symm ▸ hdy),
    hz', hw']
  apply add_le_add_right
  rcases hsign with ⟨hC, hΔ⟩ | ⟨hC, hΔ⟩
  · exact div_le_div_of_nonneg_left hC (by positivity) hΔ
  · rw [← neg_le_neg_iff, ← neg_div, ← neg_div]
    exact div_le_div_of_nonneg_left (neg_nonneg.mpr hC) (by positivity) hΔ

/-- At fixed heights one of the two transverse alignments in a prescribed meridian dominates. -/
private theorem meridian_dominates_map (e j x y : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (hej : ⟪e, j⟫_ℝ = 0) (k h A B : ℝ) (hh : h ^ 2 = 1 - k ^ 2)
    (hx : ‖x‖ = A) (hy : ‖y‖ = B) (hBA : B < A)
    (hdx : 0 < axialDen e k x) (hdy : 0 < axialDen e k y) :
    let z := height e x
    let w := height e y
    let u := ‖perp e x‖
    let v := ‖perp e y‖
    let C := correction h A B (axialDen e k x) (axialDen e k y)
    let v' := if 0 ≤ C then v else -v
    let x' := u • j + z • e
    let y' := v' • j + w • e
    ‖x'‖ = A ∧ ‖y'‖ = B ∧
      secantSq (alignedMap e k h) x y ≤ secantSq (alignedMap e k h) x' y' := by
  dsimp only
  let u := ‖perp e x‖
  let v := ‖perp e y‖
  let C := correction h A B (axialDen e k x) (axialDen e k y)
  let v' := if 0 ≤ C then v else -v
  let x' := u • j + height e x • e
  let y' := v' • j + height e y • e
  change ‖x'‖ = A ∧ ‖y'‖ = B ∧ _
  have hv' : v' ^ 2 = v ^ 2 := by
    unfold v'
    split <;> simp
  obtain ⟨hz, hp, hx'n⟩ := meridian_coords e j x he hj hej u rfl
  obtain ⟨hw, hq, hy'n⟩ := meridian_coords e j y he hj hej v' hv'
  have hx' := hx'n.trans hx
  have hy' := hy'n.trans hy
  refine ⟨hx', hy', axial_comparison e x y x' y' he k h A B hh hx hy hBA hx' hy' hz hw hdx hdy ?_⟩
  have hdist : ‖x' - y'‖ ^ 2 =
      u ^ 2 + v ^ 2 - 2 * (u * v') + (height e x - height e y) ^ 2 := by
    rw [norm_sub_sep e x' y' he, hz, hw, hp, hq, ← sub_smul, norm_smul, Real.norm_eq_abs, hj,
      mul_one, sq_abs]
    linear_combination hv'
  have hdist0 : ‖x - y‖ ^ 2 =
      u ^ 2 + v ^ 2 - 2 * ⟪perp e x, perp e y⟫_ℝ + (height e x - height e y) ^ 2 := by
    rw [norm_sub_sep e x y he, norm_sub_sq_real]
    dsimp only [u, v]
    ring
  have hCS := abs_le.mp (abs_real_inner_le_norm (perp e x) (perp e y))
  change -(u * v) ≤ _ ∧ _ ≤ u * v at hCS
  change 0 ≤ C ∧ _ ∨ C ≤ 0 ∧ _
  by_cases hc : 0 ≤ C
  · rw [show v' = v from ite_eq_left hc] at hdist
    exact Or.inl ⟨hc, by linarith only [hdist, hdist0, hCS.2]⟩
  · rw [show v' = -v from ite_eq_right hc] at hdist
    exact Or.inr ⟨le_of_not_ge hc, by linarith only [hdist, hdist0, hCS.1]⟩

/-- The transverse endpoint comparison for the actual ordered co-aligned filter. -/
private theorem ordered_meridian_dominates (e j x y : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (hej : ⟪e, j⟫_ℝ = 0) (a b A B : ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hBA : B < A) (hA : A ≤ 1) (hx : ‖x‖ = A) (hy : ‖y‖ = B) :
    let f := blochFilter (ordered e a b)
    let k := axial (gain a b)
    let h := transverse (gain a b)
    let C := correction h A B (axialDen e k x) (axialDen e k y)
    let x' := ‖perp e x‖ • j + height e x • e
    let y' := (if 0 ≤ C then ‖perp e y‖ else -‖perp e y‖) • j + height e y • e
    ‖x'‖ = A ∧ ‖y'‖ = B ∧ secantSq f x y ≤ secantSq f x' y' := by
  dsimp only
  obtain ⟨_, _, _, hk, hk₁, _, hh⟩ := aligned_parameters a b ha₀ ha₁ hb₀ hb₁
  have hx₁ := hx.trans_le hA
  have hy₁ := hy.trans_le (hBA.le.trans hA)
  have hdx := den_positive e x he _ hk hk₁ hx₁
  have hdy := den_positive e y he _ hk hk₁ hy₁
  have hi := meridian_dominates_map e j x y he hj hej _ _ A B hh hx hy hBA hdx hdy
  dsimp only at hi
  obtain ⟨hx', hy', hle⟩ := hi
  refine ⟨hx', hy', ?_⟩
  have hnorm (v : BlochVec) (hv : ‖v‖ ≤ 1) :=
    (aligned_normalized e he a b ha₀ ha₁ hb₀ hb₁ v hv).2
  unfold secantSq at hle ⊢
  rw [hnorm x hx₁, hnorm y hy₁, hnorm _ (hx'.trans_le hA), hnorm _ (hy'.trans_le (hBA.le.trans hA))]
  exact hle

/-- Meridian coordinates are ordered as axial height and signed transverse coordinate. -/
def circle (A : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = A ^ 2}

private def meridian (e j : BlochVec) (p : ℝ × ℝ) : BlochVec := p.2 • j + p.1 • e

private def chordSq (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private def den (k : ℝ) (p : ℝ × ℝ) : ℝ := 1 + k * p.1

private def numerator (k h : ℝ) (p q : ℝ × ℝ) : ℝ :=
  h ^ 2 * ((den k q * p.2 - den k p * q.2) ^ 2 + h ^ 2 * (p.1 - q.1) ^ 2)

private def denominator (k : ℝ) (p q : ℝ × ℝ) : ℝ :=
  (den k p * den k q) ^ 2 * chordSq p q

def quotient (k h : ℝ) (p q : ℝ × ℝ) : ℝ := numerator k h p q / denominator k p q

/-- The unsquared secant of the actual physical filter. -/
private def secant (f : BlochVec → BlochVec) (x y : BlochVec) : ℝ :=
  ‖f x - f y‖ / ‖x - y‖

private theorem secant_sq (f : BlochVec → BlochVec) (x y : BlochVec) :
    secant f x y ^ 2 = secantSq f x y := by
  simp only [secant, secantSq, div_pow]

private theorem meridian_norm_sq (e j : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (hej : ⟪e, j⟫_ℝ = 0) (p : ℝ × ℝ) :
    ‖meridian e j p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  have hje : ⟪j, e⟫_ℝ = 0 := (real_inner_comm e j).trans hej
  rw [meridian, norm_add_sq_real, real_inner_smul_left, inner_smul_right, hje]
  simp only [norm_smul, Real.norm_eq_abs, he, hj, mul_one, sq_abs, mul_zero, add_zero]
  ring

private theorem meridian_mem (e j : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (hej : ⟪e, j⟫_ℝ = 0) (p : ℝ × ℝ) {A : ℝ} (hA : 0 ≤ A) :
    p ∈ circle A ↔ ‖meridian e j p‖ = A := by
  change p.1 ^ 2 + p.2 ^ 2 = A ^ 2 ↔ _
  rw [← meridian_norm_sq e j he hj hej]
  exact sq_eq_sq₀ (norm_nonneg _) hA

private theorem meridian_chord (e j : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (hej : ⟪e, j⟫_ℝ = 0) (p q : ℝ × ℝ) :
    ‖meridian e j p - meridian e j q‖ ^ 2 = chordSq p q := by
  have hsub : meridian e j p - meridian e j q =
      meridian e j (p.1 - q.1, p.2 - q.2) := by
    simp only [meridian, add_sub_add_comm, ← sub_smul]
  rw [hsub, meridian_norm_sq e j he hj hej]
  rfl

private theorem meridian_height (e j : BlochVec) (he : ‖e‖ = 1)
    (hej : ⟪e, j⟫_ℝ = 0) (p : ℝ × ℝ) :
    height e (meridian e j p) = p.1 := by
  simp [meridian, height, inner_add_right, inner_smul_right, hej, he]

private theorem meridian_perp (e j : BlochVec) (he : ‖e‖ = 1)
    (hej : ⟪e, j⟫_ℝ = 0) (p : ℝ × ℝ) :
    perp e (meridian e j p) = p.2 • j := by
  rw [perp, meridian_height e j he hej, meridian, add_sub_cancel_right]

private theorem meridian_den (e j : BlochVec) (he : ‖e‖ = 1)
    (hej : ⟪e, j⟫_ℝ = 0) (k : ℝ) (p : ℝ × ℝ) :
    axialDen e k (meridian e j p) = den k p := by
  change 1 + k * height e (meridian e j p) = den k p
  rw [meridian_height e j he hej]
  rfl

private theorem circle_bounds {A : ℝ} (hA : 0 ≤ A) {p : ℝ × ℝ} (hp : p ∈ circle A) :
    |p.1| ≤ A ∧ |p.2| ≤ A := by
  change p.1 ^ 2 + p.2 ^ 2 = A ^ 2 at hp
  refine ⟨(sq_le_sq₀ (abs_nonneg _) hA).mp ?_, (sq_le_sq₀ (abs_nonneg _) hA).mp ?_⟩
  · rw [sq_abs]
    linarith only [hp, sq_nonneg p.2]
  · rw [sq_abs]
    linarith only [hp, sq_nonneg p.1]

private theorem circle_den_positive {k A : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (hA₀ : 0 ≤ A) (hA₁ : A ≤ 1) {p : ℝ × ℝ} (hp : p ∈ circle A) :
    0 < den k p := by
  have hz := (abs_le.mp (circle_bounds hA₀ hp).1).1
  have hfloor := mul_le_mul_of_nonneg_left hz hk
  have htop := mul_le_mul_of_nonneg_left hA₁ hk
  unfold den
  linarith only [hfloor, htop, hk₁]

private theorem chord_gap (e j : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (hej : ⟪e, j⟫_ℝ = 0) {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A)
    {p q : ℝ × ℝ} (hp : p ∈ circle A) (hq : q ∈ circle B) :
    (A - B) ^ 2 ≤ chordSq p q := by
  have hp' := (meridian_mem e j he hj hej p (hB.trans hBA.le)).mp hp
  have hq' := (meridian_mem e j he hj hej q hB).mp hq
  rw [← meridian_chord e j he hj hej]
  exact (sq_le_sq₀ (sub_nonneg.mpr hBA.le) (norm_nonneg _)).mpr (radius_gap _ _ hp' hq')

private theorem mapped_secant_sq (e j : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (hej : ⟪e, j⟫_ℝ = 0) {k h : ℝ} (hh : h ^ 2 = 1 - k ^ 2)
    (p q : ℝ × ℝ) (hp : 0 < den k p) (hq : 0 < den k q) :
    secantSq (alignedMap e k h) (meridian e j p) (meridian e j q) = quotient k h p q := by
  have hp' := (meridian_den e j he hej k p).symm ▸ hp
  have hq' := (meridian_den e j he hej k q).symm ▸ hq
  have hsplit := distance_sq_split e (meridian e j p) (meridian e j q) he k h hh hp' hq'
  dsimp only at hsplit
  rw [meridian_height e j he hej, meridian_height e j he hej,
    meridian_perp e j he hej, meridian_perp e j he hej,
    meridian_den e j he hej, meridian_den e j he hej, smul_smul, smul_smul, ← sub_smul,
    norm_smul, hj, mul_one, Real.norm_eq_abs, sq_abs] at hsplit
  rw [secantSq, hsplit, meridian_chord e j he hj hej]
  unfold quotient numerator denominator
  conv_rhs => rw [← div_div]
  congr 1
  field_simp [hp.ne', hq.ne']
  ring

/-- Every feasible scalar pair realizes the polynomial quotient by ordered congruence. -/
private theorem ordered_meridian_quotient (e j : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (hej : ⟪e, j⟫_ℝ = 0) {a b A B : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hB : 0 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    {p q : ℝ × ℝ} (hp : p ∈ circle A) (hq : q ∈ circle B) :
    let g := ordered e a b
    let x := meridian e j p
    let y := meridian e j q
    let k := axial (gain a b)
    let h := transverse (gain a b)
    ‖x‖ = A ∧ ‖y‖ = B ∧
    0 < (Matrix.trace (g * blochMatrix 1 x * gᴴ)).re ∧
    0 < (Matrix.trace (g * blochMatrix 1 y * gᴴ)).re ∧
    (A - B) ^ 2 ≤ chordSq p q ∧ 0 < denominator k p q ∧
    secant (blochFilter g) x y ^ 2 = quotient k h p q := by
  dsimp only
  obtain ⟨_, _, _, hk, hk₁, _, hh⟩ := aligned_parameters a b ha₀ ha₁ hb₀ hb₁
  have hp' := (meridian_mem e j he hj hej p (hB.trans hBA.le)).mp hp
  have hq' := (meridian_mem e j he hj hej q hB).mp hq
  have hd := circle_den_positive hk hk₁ (hB.trans hBA.le) hA hp
  have hd' := circle_den_positive hk hk₁ hB (hBA.le.trans hA) hq
  have hg := chord_gap e j he hj hej hB hBA hp hq
  have hch : 0 < chordSq p q := (sq_pos_of_pos (sub_pos.mpr hBA)).trans_le hg
  obtain ⟨htx, hfx⟩ := aligned_normalized e he a b ha₀ ha₁ hb₀ hb₁ _ (hp'.trans_le hA)
  obtain ⟨hty, hfy⟩ :=
    aligned_normalized e he a b ha₀ ha₁ hb₀ hb₁ _ (hq'.trans_le (hBA.le.trans hA))
  refine ⟨hp', hq', htx, hty, hg, mul_pos (sq_pos_of_pos (mul_pos hd hd')) hch, ?_⟩
  rw [secant_sq, secantSq, hfx, hfy]
  exact mapped_secant_sq e j he hj hej hh p q hd hd'

private theorem circle_compact {A : ℝ} (hA : 0 ≤ A) : IsCompact (circle A) := by
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (-A) A ×ˢ Set.Icc (-A) A)).of_isClosed_subset
  · exact isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  · intro p hp
    exact ⟨abs_le.mp (circle_bounds hA hp).1, abs_le.mp (circle_bounds hA hp).2⟩

private theorem quotient_continuous (k h A B : ℝ)
    (hd : ∀ p ∈ circle A ×ˢ circle B, 0 < denominator k p.1 p.2) :
    ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => quotient k h p.1 p.2)
      (circle A ×ˢ circle B) := by
  unfold quotient
  apply ContinuousOn.div
  · apply Continuous.continuousOn
    unfold numerator den
    fun_prop
  · apply Continuous.continuousOn
    unfold denominator den chordSq
    fun_prop
  · exact fun p hp => (hd p hp).ne'

/-- The sign-selected endpoint has the original heights and bounds its physical secant. -/
private theorem ordered_reduce_pair (e j x y : BlochVec) (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (hej : ⟪e, j⟫_ℝ = 0) {a b A B : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hBA : B < A) (hA : A ≤ 1) (hx : ‖x‖ = A) (hy : ‖y‖ = B) :
    let f := blochFilter (ordered e a b)
    let k := axial (gain a b)
    let h := transverse (gain a b)
    let K := correction h A B (axialDen e k x) (axialDen e k y)
    let p : ℝ × ℝ := (height e x, ‖perp e x‖)
    let q : ℝ × ℝ := (height e y, if 0 ≤ K then ‖perp e y‖ else -‖perp e y‖)
    0 < A - B ∧ A - B ≤ ‖x - y‖ ∧
    p ∈ circle A ∧ q ∈ circle B ∧
    secant f x y ^ 2 ≤ quotient k h p q := by
  dsimp only
  have hB : 0 ≤ B := hy ▸ norm_nonneg y
  obtain ⟨hp, hq, hcomp⟩ :=
    ordered_meridian_dominates e j x y he hj hej a b A B ha₀ ha₁ hb₀ hb₁ hBA hA hx hy
  let k := axial (gain a b)
  let h := transverse (gain a b)
  let K := correction h A B (axialDen e k x) (axialDen e k y)
  let p : ℝ × ℝ := (height e x, ‖perp e x‖)
  let q : ℝ × ℝ := (height e y, if 0 ≤ K then ‖perp e y‖ else -‖perp e y‖)
  change ‖meridian e j p‖ = A at hp
  change ‖meridian e j q‖ = B at hq
  have hp' := (meridian_mem e j he hj hej p (hB.trans hBA.le)).mpr hp
  have hq' := (meridian_mem e j he hj hej q hB).mpr hq
  have hvalue := (ordered_meridian_quotient e j he hj hej ha₀ ha₁ hb₀ hb₁
    hB hBA hA hp' hq').2.2.2.2.2.2
  refine ⟨sub_pos.mpr hBA, radius_gap x y hx hy, hp', hq', ?_⟩
  rw [secant_sq, ← hvalue, secant_sq]
  exact hcomp

private theorem circle_maximum (A B k h : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : ∀ p ∈ circle A, ∀ q ∈ circle B, 0 < denominator k p q) :
    ∃ p ∈ circle A, ∃ q ∈ circle B,
      ∀ r ∈ circle A, ∀ s ∈ circle B, quotient k h r s ≤ quotient k h p q := by
  let S := circle A ×ˢ circle B
  have hc : IsCompact S := (circle_compact hA).prod (circle_compact hB)
  have hn : S.Nonempty := by
    refine ⟨((A, 0), (B, 0)), ?_⟩
    change (A, 0) ∈ circle A ∧ (B, 0) ∈ circle B
    constructor <;> simp [circle]
  have hd' (v : (ℝ × ℝ) × (ℝ × ℝ)) (hv : v ∈ S) : 0 < denominator k v.1 v.2 := by
    change v.1 ∈ circle A ∧ v.2 ∈ circle B at hv
    exact hd v.1 hv.1 v.2 hv.2
  have hcont := quotient_continuous k h A B hd'
  obtain ⟨v, hv, hmax⟩ := hc.exists_isMaxOn hn hcont
  change v.1 ∈ circle A ∧ v.2 ∈ circle B at hv
  refine ⟨v.1, hv.1, v.2, hv.2, ?_⟩
  intro r hr s hs
  have hrs : (r, s) ∈ S := ⟨hr, hs⟩
  exact (isMaxOn_iff.mp hmax) (r, s) hrs

private theorem greatest_of_reduction (e j : BlochVec) (f : BlochVec → BlochVec)
    (A B k h : ℝ) (p q : ℝ × ℝ)
    (hmax : ∀ r ∈ circle A, ∀ s ∈ circle B, quotient k h r s ≤ quotient k h p q)
    (hp : ‖meridian e j p‖ = A) (hq : ‖meridian e j q‖ = B)
    (hval : secant f (meridian e j p) (meridian e j q) ^ 2 = quotient k h p q)
    (hdom : ∀ x y : BlochVec, ‖x‖ = A → ‖y‖ = B →
      ∃ r ∈ circle A, ∃ s ∈ circle B, secant f x y ^ 2 ≤ quotient k h r s) :
    IsGreatest {L : ℝ | ∃ x y : BlochVec, ‖x‖ = A ∧ ‖y‖ = B ∧ L = secant f x y}
      (Real.sqrt (quotient k h p q)) := by
  have hnonneg (x y : BlochVec) : 0 ≤ secant f x y :=
    div_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [← hval, Real.sqrt_sq (hnonneg _ _)]
  refine ⟨⟨_, _, hp, hq, rfl⟩, ?_⟩
  rintro L ⟨x, y, hx, hy, rfl⟩
  obtain ⟨r, hr, s, hs, hle⟩ := hdom x y hx hy
  exact (sq_le_sq₀ (hnonneg x y) (hnonneg _ _)).mp
    (hle.trans ((hmax r hr s hs).trans_eq hval.symm))

/-- The meridian quotient has an attained maximum that gives the least physical
secant constant at the two prescribed radii. -/
private theorem ordered_attained_meridian_reduction (e j : BlochVec)
    (he : ‖e‖ = 1) (hj : ‖j‖ = 1) (hej : ⟪e, j⟫_ℝ = 0)
    {a b A B : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hB : 0 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    let f := blochFilter (ordered e a b)
    let k := axial (gain a b)
    let h := transverse (gain a b)
    ∃ p ∈ circle A, ∃ q ∈ circle B,
      (∀ r ∈ circle A, ∀ s ∈ circle B, quotient k h r s ≤ quotient k h p q) ∧
      IsGreatest {L : ℝ | ∃ x y : BlochVec, ‖x‖ = A ∧ ‖y‖ = B ∧ L = secant f x y}
        (Real.sqrt (quotient k h p q)) := by
  dsimp only
  let k := axial (gain a b)
  let h := transverse (gain a b)
  let f := blochFilter (ordered e a b)
  have hrealize (p q : ℝ × ℝ) (hp : p ∈ circle A) (hq : q ∈ circle B) :
      ‖meridian e j p‖ = A ∧ ‖meridian e j q‖ = B ∧ 0 < denominator k p q ∧
        secant f (meridian e j p) (meridian e j q) ^ 2 = quotient k h p q := by
    obtain ⟨hx, hy, _, _, _, hd, hval⟩ :=
      ordered_meridian_quotient e j he hj hej ha₀ ha₁ hb₀ hb₁ hB hBA hA hp hq
    exact ⟨hx, hy, hd, hval⟩
  have hdom (x y : BlochVec) (hx : ‖x‖ = A) (hy : ‖y‖ = B) :
      ∃ r ∈ circle A, ∃ s ∈ circle B, secant f x y ^ 2 ≤ quotient k h r s := by
    let K := correction h A B (axialDen e k x) (axialDen e k y)
    let r : ℝ × ℝ := (height e x, ‖perp e x‖)
    let s : ℝ × ℝ := (height e y, if 0 ≤ K then ‖perp e y‖ else -‖perp e y‖)
    obtain ⟨_, _, hr, hs, hle⟩ :=
      ordered_reduce_pair e j x y he hj hej ha₀ ha₁ hb₀ hb₁ hBA hA hx hy
    exact ⟨r, hr, s, hs, hle⟩
  obtain ⟨p, hp, q, hq, hmax⟩ := circle_maximum A B k h (hB.trans hBA.le) hB
    (fun p hp q hq => (hrealize p q hp hq).2.2.1)
  obtain ⟨hnx, hny, _, hval⟩ := hrealize p q hp hq
  exact ⟨p, hp, q, hq, hmax,
    greatest_of_reduction e j f A B k h p q hmax hnx hny hval hdom⟩

/-- The attained Euclidean secant maximum of the ordered normalized action on
two prescribed distinct spheres, expressed by a signed-meridian quotient. -/
theorem aligned_mixed_radius_secant (e j : BlochVec)
    (he : ‖e‖ = 1) (hj : ‖j‖ = 1) (hej : ⟪e, j⟫_ℝ = 0)
    (a b A B : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hB : 0 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    let f := fun x : BlochVec => blochFilter (ordered e a b) x
    let k := axial (gain a b)
    let h := transverse (gain a b)
    ∃ p ∈ circle A, ∃ q ∈ circle B,
      (∀ r ∈ circle A, ∀ s ∈ circle B, quotient k h r s ≤ quotient k h p q) ∧
      IsGreatest {L : ℝ | ∃ x y : BlochVec, ‖x‖ = A ∧ ‖y‖ = B ∧
        L = ‖f x - f y‖ / ‖x - y‖}
        (Real.sqrt (quotient k h p q)) := by
  exact ordered_attained_meridian_reduction
    e j he hj hej ha₀ ha₁ hb₀ hb₁ hB hBA hA

end D5.S3.Geometry.Lorentz.QuaternionBlochMixedRadius
