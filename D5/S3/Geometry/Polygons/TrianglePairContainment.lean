/- GID: D5/S3/Geometry/Polygons/TrianglePairContainment
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/TrianglePairContainment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact triangle intersections with every pair of a planar sample in general position. -/

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A shallow parabola gives a single sample in general position. A longest-side
normalization of a noncollinear triangle lets each secant support a direct similarity
whose filled triangle intersects the sample exactly at the secant endpoints. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.TrianglePairContainment

namespace Directions

private def det (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

private def parabolaPoint (ε x : ℝ) : ℝ × ℝ :=
  (x, ε * x ^ 2)

private theorem ne_smul_of_det_ne_zero {u d : ℝ × ℝ} (h : det u d ≠ 0) (a : ℝ) :
    u ≠ a • d := by
  rintro rfl
  apply h
  change (a * d.1) * d.2 - (a * d.2) * d.1 = 0
  ring

private theorem det_parabola_secant (ε x y : ℝ) (d : ℝ × ℝ) :
    det (parabolaPoint ε y - parabolaPoint ε x) d =
      (y - x) * (d.2 - ε * (x + y) * d.1) := by
  simp only [det, parabolaPoint, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem det_parabola_three (ε x y z : ℝ) :
    det (parabolaPoint ε y - parabolaPoint ε x) (parabolaPoint ε z - parabolaPoint ε x) =
      ε * (y - x) * (z - x) * (z - y) := by
  rw [det_parabola_secant]
  simp only [parabolaPoint, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem det_sub_eq_zero_of_collinear {p q r : ℝ × ℝ}
    (h : Collinear ℝ ({p, q, r} : Set (ℝ × ℝ))) :
    det (q - p) (r - p) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := p) (by simp)).mp h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  change q = a • v + p at ha
  change r = b • v + p at hb
  rw [ha, hb, add_sub_cancel_right, add_sub_cancel_right]
  change (a * v.1) * (b * v.2) - (a * v.2) * (b * v.1) = 0
  ring

private theorem parabola_not_collinear {ε x y z : ℝ} (hε : ε ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Collinear ℝ ({parabolaPoint ε x, parabolaPoint ε y, parabolaPoint ε z} :
      Set (ℝ × ℝ)) := by
  intro h
  have hz := det_sub_eq_zero_of_collinear h
  rw [det_parabola_three] at hz
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero hε (sub_ne_zero.mpr hxy.symm)) (sub_ne_zero.mpr hxz.symm))
    (sub_ne_zero.mpr hyz.symm) hz

private noncomputable def directionEps (cap R : ℝ) (d : ℝ × ℝ) : ℝ := by
  classical
  exact if d.2 = 0 then cap else |d.2| / (2 * R * (|d.1| + 1))

private noncomputable def epsBounds (cap R : ℝ) (dirs : Finset (ℝ × ℝ)) : Finset ℝ := by
  classical
  exact insert cap (dirs.image (directionEps cap R))

/-- Half the minimum of the cap and the directional bounds for abscissas in `[0, R]`. -/
private noncomputable def parabolaEps (cap R : ℝ) (dirs : Finset (ℝ × ℝ)) : ℝ := by
  classical
  exact (epsBounds cap R dirs).min' (Finset.insert_nonempty _ _) / 2

private theorem parabolaEps_pos {cap R : ℝ} (hcap : 0 < cap) (hR : 0 < R)
    (dirs : Finset (ℝ × ℝ)) : 0 < parabolaEps cap R dirs := by
  classical
  unfold parabolaEps
  refine half_pos ((Finset.lt_min'_iff _ _).mpr ?_)
  intro b hb
  rw [epsBounds, Finset.mem_insert, Finset.mem_image] at hb
  rcases hb with rfl | ⟨d, _, rfl⟩
  · exact hcap
  · unfold directionEps
    split
    · exact hcap
    · exact div_pos (abs_pos.mpr ‹d.2 ≠ 0›) (by positivity)

private theorem two_mul_parabolaEps_le {cap R : ℝ} {dirs : Finset (ℝ × ℝ)}
    {b : ℝ} (hb : b ∈ epsBounds cap R dirs) :
    2 * parabolaEps cap R dirs ≤ b := by
  unfold parabolaEps
  rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ≠ 0)]
  exact Finset.min'_le _ _ hb

private theorem parabolaEps_lt_cap {cap R : ℝ} (hcap : 0 < cap) (hR : 0 < R)
    (dirs : Finset (ℝ × ℝ)) : parabolaEps cap R dirs < cap := by
  classical
  have hε := parabolaEps_pos hcap hR dirs
  have hb := two_mul_parabolaEps_le
    (Finset.mem_insert_self cap (dirs.image (directionEps cap R)))
  linarith

/-- A nonzero determinant excludes parallelism with the given direction. -/
private theorem det_parabola_secant_ne_zero {cap R ε x y : ℝ} {dirs : Finset (ℝ × ℝ)}
    {d : ℝ × ℝ} (hd : d ∈ dirs) (hd_ne : d ≠ 0) (hε : 0 < ε)
    (hε_le : ε ≤ parabolaEps cap R dirs) (hxy : x ≠ y)
    (hsum : 0 < x + y) (hsum_le : x + y ≤ 2 * R) :
    det (parabolaPoint ε y - parabolaPoint ε x) d ≠ 0 := by
  classical
  rw [det_parabola_secant]
  refine mul_ne_zero (sub_ne_zero.mpr hxy.symm) ?_
  by_cases hdy : d.2 = 0
  · have hdx : d.1 ≠ 0 := fun h => hd_ne (Prod.ext h hdy)
    rw [hdy, zero_sub, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero hε.ne' hsum.ne') hdx
  · have hbound := two_mul_parabolaEps_le
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (directionEps cap R) hd))
    have hε_bound : ε ≤ |d.2| / (2 * R * (|d.1| + 1)) := by
      rw [directionEps, ite_eq_right hdy] at hbound
      linarith
    have htwiceR : 0 < 2 * R := hsum.trans_le hsum_le
    have hscaled := (le_div_iff₀ (show 0 < 2 * R * (|d.1| + 1) by positivity)).mp hε_bound
    have habs : |ε * (x + y) * d.1| < |d.2| := calc
      _ = ε * (x + y) * |d.1| := by rw [abs_mul, abs_of_pos (mul_pos hε hsum)]
      _ ≤ ε * (2 * R) * |d.1| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hε.le) (abs_nonneg _)
      _ < ε * (2 * R) * (|d.1| + 1) :=
        mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) (mul_pos hε htwiceR)
      _ = ε * (2 * R * (|d.1| + 1)) := mul_assoc _ _ _
      _ ≤ _ := hscaled
    exact sub_ne_zero.mpr (fun h => habs.ne (congrArg abs h.symm))

/-- Distinct shallow-parabola points avoid the given directions and have no collinear triple. -/
private theorem parabola_generalPosition (n : ℕ) {cap : ℝ} (hcap : 0 < cap)
    (dirs : Finset (ℝ × ℝ)) (hdirs : ∀ d ∈ dirs, d ≠ 0) :
    let ε := parabolaEps cap ((n : ℝ) + 1) dirs
    let p := fun i : Fin n => parabolaPoint ε (i.val : ℝ)
    0 < ε ∧ ε < cap ∧ Function.Injective p ∧
      (∀ i j : Fin n, i ≠ j → ∀ d ∈ dirs, ∀ a : ℝ, p j - p i ≠ a • d) ∧
      (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        ¬ Collinear ℝ ({p i, p j, p k} : Set (ℝ × ℝ))) := by
  let ε := parabolaEps cap ((n : ℝ) + 1) dirs
  have hR : 0 < (n : ℝ) + 1 := by positivity
  have hε : 0 < ε := parabolaEps_pos hcap hR dirs
  have hinj : Function.Injective (fun i : Fin n => (i.val : ℝ)) :=
    fun _ _ h => Fin.ext (Nat.cast_injective h)
  have hlt (i : Fin n) : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
  refine ⟨hε, parabolaEps_lt_cap hcap hR dirs, ?_, ?_, ?_⟩
  · intro i j hij
    exact hinj (congrArg Prod.fst hij)
  · intro i j hij d hd a
    have hxy := hinj.ne hij
    have hi : (0 : ℝ) ≤ i.val := by positivity
    have hj : (0 : ℝ) ≤ j.val := by positivity
    have hsum : 0 < (i.val : ℝ) + j.val := by
      by_contra! h
      exact hxy (by linarith)
    exact ne_smul_of_det_ne_zero
      (det_parabola_secant_ne_zero hd (hdirs d hd) hε le_rfl hxy hsum
        (by linarith [hlt i, hlt j])) a
  · intro i j k hij hik hjk
    exact parabola_not_collinear hε.ne' (hinj.ne hij) (hinj.ne hik) (hinj.ne hjk)

end Directions

open Complex

noncomputable section

/-- The real affine map given by complex multiplication followed by translation. -/
private def complexAffine (factor offset : ℂ) : ℂ →ᵃ[ℝ] ℂ :=
  (DistribSMul.toLinearMap ℝ ℂ factor).toAffineMap + AffineMap.const ℝ ℂ offset

@[simp] private theorem complexAffine_apply (factor offset z : ℂ) :
    complexAffine factor offset z = factor * z + offset := rfl

private theorem complexAffine_eq_scaled_rotation (factor offset : ℂ) (hf : factor ≠ 0) :
    ∃ turn : Circle, 0 < ‖factor‖ ∧
      ∀ z, complexAffine factor offset z = ‖factor‖ • rotation turn z + offset := by
  obtain ⟨unit, hunit, hfactor⟩ := Complex.exists_norm_mul_eq_self factor
  let turn : Circle := ⟨unit, by simpa [Submonoid.unitSphere] using hunit⟩
  refine ⟨turn, norm_pos_iff.mpr hf, fun z => ?_⟩
  rw [complexAffine_apply, rotation_apply, Complex.real_smul, ← mul_assoc]
  change factor * z + offset = ((‖factor‖ : ℂ) * unit) * z + offset
  rw [mul_comm _ unit, hfactor]

private def filledTriangle (x y z : ℂ) : Set ℂ :=
  convexHull ℝ {x, y, z}

private theorem image_filledTriangle (f : ℂ →ᵃ[ℝ] ℂ) (x y z : ℂ) :
    f '' filledTriangle x y z = filledTriangle (f x) (f y) (f z) := by
  rw [filledTriangle, f.image_convexHull]
  simp [filledTriangle, Set.image_insert_eq]

/-- The map sending the unit base endpoints to the ordered pair `p, q`. -/
private def baseMap (p q : ℂ) : ℂ →ᵃ[ℝ] ℂ :=
  complexAffine (q - p) p

@[simp] private theorem baseMap_zero (p q : ℂ) : baseMap p q 0 = p := by simp [baseMap]

@[simp] private theorem baseMap_one (p q : ℂ) : baseMap p q 1 = q := by simp [baseMap]

/-- The map sending the ordered base endpoints to zero and one when they are distinct. -/
private def normalizeBase (u v : ℂ) : ℂ →ᵃ[ℝ] ℂ :=
  complexAffine (v - u)⁻¹ (-((v - u)⁻¹ * u))

@[simp] private theorem normalizeBase_apply (u v z : ℂ) : normalizeBase u v z = (z - u) / (v - u) := by
  rw [normalizeBase, complexAffine_apply, div_eq_mul_inv]
  ring

@[simp] private theorem normalizeBase_left (u v : ℂ) : normalizeBase u v u = 0 := by simp

@[simp] private theorem normalizeBase_right {u v : ℂ} (huv : u ≠ v) : normalizeBase u v v = 1 := by
  simp [sub_ne_zero.mpr huv.symm]

private theorem normalizeBase_sub_one {u v : ℂ} (huv : u ≠ v) (w : ℂ) :
    normalizeBase u v w - 1 = (w - v) / (v - u) := by
  have hd := sub_ne_zero.mpr huv.symm
  rw [normalizeBase_apply, ← div_self hd, ← sub_div]
  congr 1
  ring

private theorem normalizeBase_swap {u v : ℂ} (huv : u ≠ v) (w : ℂ) :
    normalizeBase v u w = 1 - normalizeBase u v w := by
  rw [← neg_sub, normalizeBase_sub_one huv, normalizeBase_apply,
    show u - v = -(v - u) by ring, div_neg]

private theorem normalizeBase_im_ne_zero {u v w : ℂ}
    (h : ¬ Collinear ℝ ({u, v, w} : Set ℂ)) (huv : u ≠ v) :
    (normalizeBase u v w).im ≠ 0 := by
  intro him
  let a := normalizeBase u v w
  have ha : (a.re : ℂ) = a := by
    apply Complex.ext
    · simp
    · simpa [a] using him.symm
  have hw : w = a.re • (v - u) + u := by
    rw [Complex.real_smul, ha]
    dsimp only [a]
    rw [normalizeBase_apply,
      div_mul_cancel₀ _ (sub_ne_zero.mpr huv.symm), sub_add_cancel]
  apply h
  refine (collinear_iff_of_mem (k := ℝ) (p₀ := u) (by simp)).2 ⟨v - u, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨a.re, hw⟩

/-- A longest side can be ordered so that its exact unit-base image has positive height.
The map sends the entire original filled triangle to the specified convex hull. -/
private theorem exists_longest_side_normalization {x y z : ℂ}
    (hnc : ¬ Collinear ℝ ({x, y, z} : Set ℂ)) :
    ∃ u v w : ℂ, u ≠ v ∧
      let a := normalizeBase u v w
      0 < a.re ∧ a.re < 1 ∧ 0 < a.im ∧
        (normalizeBase u v) '' filledTriangle x y z = filledTriangle 0 1 a := by
  have longest : ∃ u v w : ℂ, ({u, v, w} : Set ℂ) = {x, y, z} ∧
      ‖w - u‖ ≤ ‖v - u‖ ∧ ‖w - v‖ ≤ ‖v - u‖ := by
    rcases le_total ‖z - y‖ (max ‖y - x‖ ‖z - x‖) with hyz | hyz
    · rcases le_total ‖z - x‖ ‖y - x‖ with hxz | hxy
      · exact ⟨x, y, z, rfl, hxz, (max_eq_left hxz) ▸ hyz⟩
      · refine ⟨x, z, y, congrArg (insert x) (Set.pair_comm z y), hxy, ?_⟩
        rw [norm_sub_rev y z, ← max_eq_right hxy]
        exact hyz
    · refine ⟨y, z, x, ?_, ?_, ?_⟩
      · ext p
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      · rw [norm_sub_rev x y]
        exact (le_max_left _ _).trans hyz
      · rw [norm_sub_rev x z]
        exact (le_max_right _ _).trans hyz
  have finish {u v w : ℂ} (hset : ({u, v, w} : Set ℂ) = {x, y, z}) (huv : u ≠ v)
      (hleft : ‖w - u‖ ≤ ‖v - u‖) (hright : ‖w - v‖ ≤ ‖v - u‖)
      (him : 0 < (normalizeBase u v w).im) :
      let a := normalizeBase u v w
      0 < a.re ∧ a.re < 1 ∧ 0 < a.im ∧
        (normalizeBase u v) '' filledTriangle x y z = filledTriangle 0 1 a := by
    let a := normalizeBase u v w
    have hd : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm)
    have hnorm : ‖a‖ ≤ 1 := by
      dsimp only [a]
      rw [normalizeBase_apply, norm_div, div_le_iff₀ hd, one_mul]
      exact hleft
    have hnorm' : ‖a - 1‖ ≤ 1 := by
      dsimp only [a]
      rw [normalizeBase_sub_one huv, norm_div, div_le_iff₀ hd, one_mul]
      exact hright
    have hre : |a.re| < 1 := (Complex.abs_re_lt_norm.mpr him.ne').trans_le hnorm
    have him' : (a - 1).im ≠ 0 := by
      simpa only [sub_im, one_im, sub_zero] using him.ne'
    have hre' : |(a - 1).re| < 1 := (Complex.abs_re_lt_norm.mpr him').trans_le hnorm'
    have hlo : 0 < a.re := by
      have hl := (abs_lt.mp hre').1
      simp only [sub_re, one_re] at hl
      linarith
    have hhi := (abs_lt.mp hre).2
    refine ⟨hlo, hhi, him, ?_⟩
    have htri : filledTriangle x y z = filledTriangle u v w := by
      unfold filledTriangle
      rw [hset]
    rw [htri, image_filledTriangle, normalizeBase_left, normalizeBase_right huv]
  obtain ⟨u, v, w, hset, hleft, hright⟩ := longest
  have h : ¬ Collinear ℝ ({u, v, w} : Set ℂ) := hset ▸ hnc
  have huv := ne₁₂_of_not_collinear h
  rcases lt_or_gt_of_ne (normalizeBase_im_ne_zero h huv) with him | him
  · have hset' : ({v, u, w} : Set ℂ) = {x, y, z} := (Set.insert_comm v u _).trans hset
    have him' : 0 < (normalizeBase v u w).im := by
      rw [normalizeBase_swap huv, sub_im, one_im, zero_sub]
      exact neg_pos.mpr him
    rw [norm_sub_rev v u] at hleft hright
    exact ⟨v, u, w, huv.symm, finish hset' huv.symm hright hleft him'⟩
  · exact ⟨u, v, w, huv, finish hset huv hleft hright him⟩

private theorem baseMap_apply_coordinates (p q a : ℂ) :
    baseMap p q a = p + a.re • (q - p) + a.im • (I * (q - p)) := by
  rw [baseMap, complexAffine_apply, Complex.real_smul, Complex.real_smul]
  nth_rw 1 [← Complex.re_add_im a]
  ring

/-- The composition has real scale `‖(q - p) / (v - u)‖` and sends the filled
triangle to the convex hull of the target base and the corresponding apex. -/
private theorem place_normalized_triangle {x y z u v a p q : ℂ} (huv : u ≠ v) (hpq : p ≠ q)
    (hnorm : (normalizeBase u v) '' filledTriangle x y z = filledTriangle 0 1 a) :
    let f := (baseMap p q).comp (normalizeBase u v)
    let factor := (q - p) / (v - u)
    (∃ turn : Circle, 0 < ‖factor‖ ∧
      ∀ w, f w = ‖factor‖ • rotation turn w + (p - factor * u)) ∧
    f '' filledTriangle x y z =
      filledTriangle p q (p + a.re • (q - p) + a.im • (I * (q - p))) := by
  let f := (baseMap p q).comp (normalizeBase u v)
  let factor := (q - p) / (v - u)
  have hf : f = complexAffine factor (p - factor * u) := by
    ext w
    simp only [f, AffineMap.comp_apply, normalizeBase_apply, baseMap, complexAffine_apply,
      factor, div_eq_mul_inv]
    ring
  refine ⟨?_, ?_⟩
  · change ∃ turn : Circle, 0 < ‖factor‖ ∧
        ∀ w, f w = ‖factor‖ • rotation turn w + (p - factor * u)
    rw [hf]
    exact complexAffine_eq_scaled_rotation _ _
      (div_ne_zero (sub_ne_zero.mpr hpq.symm) (sub_ne_zero.mpr huv.symm))
  · rw [AffineMap.coe_comp, Set.image_comp, hnorm, image_filledTriangle,
      baseMap_zero, baseMap_one, baseMap_apply_coordinates]

end

namespace Parabola

noncomputable section

private abbrev Plane := ℝ × ℝ

private def point (ε : ℝ) (i : ℕ) : Plane := ((i : ℝ), ε * (i : ℝ) ^ 2)

private def sample (n : ℕ) (ε : ℝ) : Set Plane := Set.range (fun i : Fin n => point ε i.val)

private def slope (ε : ℝ) (i j : ℕ) : ℝ := ε * ((i : ℝ) + (j : ℝ))

private def xCoordinate : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
private def yCoordinate : Plane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

private def secantCoordinate (m : ℝ) : Plane →ₗ[ℝ] ℝ := yCoordinate - m • xCoordinate

/-- Vertical displacement from the base line through the sample endpoints. -/
private def secantHeight (ε : ℝ) (i j : ℕ) (z : Plane) : ℝ :=
  secantCoordinate (slope ε i j) z - secantCoordinate (slope ε i j) (point ε i)

private theorem secantHeight_point (ε : ℝ) (i j k : ℕ) :
    secantHeight ε i j (point ε k) = ε * ((k : ℝ) - i) * ((k : ℝ) - j) := by
  let m := slope ε i j
  change ε * (k : ℝ) ^ 2 - m * k - (ε * (i : ℝ) ^ 2 - m * i) = _
  dsimp [m, slope]
  ring

private theorem interior_index_below_secant {ε : ℝ} (hε : 0 < ε) {i j k : ℕ}
    (hik : i < k) (hkj : k < j) : secantHeight ε i j (point ε k) < 0 := by
  rw [secantHeight_point]
  have hix : (i : ℝ) < (k : ℝ) := by exact_mod_cast hik
  have hxj : (k : ℝ) < (j : ℝ) := by exact_mod_cast hkj
  exact mul_neg_of_pos_of_neg (mul_pos hε (sub_pos.mpr hix)) (sub_neg.mpr hxj)

/-- The normalized base is sent to the secant endpoints in increasing index order. -/
private def baseSimilarity (ε : ℝ) (i j : ℕ) : Plane →ᵃ[ℝ] Plane :=
  let dx : ℝ := (j : ℝ) - i
  let dy := dx * slope ε i j
  let linear := (dx • xCoordinate - dy • yCoordinate).prod
    (dy • xCoordinate + dx • yCoordinate)
  AffineMap.const ℝ Plane (point ε i) + linear.toAffineMap

@[simp] private theorem baseSimilarity_left (ε : ℝ) (i j : ℕ) :
    baseSimilarity ε i j (0, 0) = point ε i := by
  let dx : ℝ := (j : ℝ) - i
  let dy := dx * slope ε i j
  change ((i : ℝ) + (dx * 0 - dy * 0), ε * (i : ℝ) ^ 2 + (dy * 0 + dx * 0)) =
    ((i : ℝ), ε * (i : ℝ) ^ 2)
  simp

@[simp] private theorem baseSimilarity_right (ε : ℝ) (i j : ℕ) :
    baseSimilarity ε i j (1, 0) = point ε j := by
  let dx : ℝ := (j : ℝ) - i
  let dy := dx * slope ε i j
  change ((i : ℝ) + (dx * 1 - dy * 0), ε * (i : ℝ) ^ 2 + (dy * 1 + dx * 0)) =
    ((j : ℝ), ε * (j : ℝ) ^ 2)
  apply Prod.ext <;> dsimp [dx, dy, slope] <;> ring

private def filledTriangle (a b : ℝ) : Set Plane := convexHull ℝ {(0, 0), (1, 0), (a, b)}

private theorem image_filledTriangle (ε a b : ℝ) (i j : ℕ) :
    baseSimilarity ε i j '' filledTriangle a b =
      convexHull ℝ {point ε i, point ε j, baseSimilarity ε i j (a, b)} := by
  rw [filledTriangle, AffineMap.image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton, baseSimilarity_left, baseSimilarity_right]

private def stripAbove (ε : ℝ) (i j : ℕ) : Set Plane :=
  {z | (i : ℝ) ≤ z.1 ∧ z.1 ≤ (j : ℝ) ∧
    secantCoordinate (slope ε i j) (point ε i) ≤ secantCoordinate (slope ε i j) z}

private theorem convex_stripAbove (ε : ℝ) (i j : ℕ) : Convex ℝ (stripAbove ε i j) :=
  (convex_halfSpace_ge xCoordinate.isLinear (i : ℝ)).inter
    ((convex_halfSpace_le xCoordinate.isLinear (j : ℝ)).inter
      (convex_halfSpace_ge (secantCoordinate (slope ε i j)).isLinear
        (secantCoordinate (slope ε i j) (point ε i))))

private theorem apex_x (ε a b : ℝ) (i j : ℕ) :
    (baseSimilarity ε i j (a, b)).1 = (i : ℝ) + ((j : ℝ) - i) * (a - b * slope ε i j) := by
  let dx : ℝ := (j : ℝ) - i
  let m := slope ε i j
  change (i : ℝ) + (dx * a - (dx * m) * b) = (i : ℝ) + dx * (a - b * m)
  ring

private theorem apex_height (ε a b : ℝ) (i j : ℕ) :
    secantHeight ε i j (baseSimilarity ε i j (a, b)) =
      ((j : ℝ) - i) * b * (1 + slope ε i j ^ 2) := by
  let dx : ℝ := (j : ℝ) - i
  let m := slope ε i j
  let dy := dx * m
  change ε * (i : ℝ) ^ 2 + (dy * a + dx * b) -
      m * ((i : ℝ) + (dx * a - dy * b)) - (ε * (i : ℝ) ^ 2 - m * i) =
    dx * b * (1 + m ^ 2)
  dsimp [dy]
  ring

private theorem hull_subset_stripAbove {ε a b : ℝ} {i j : ℕ}
    (hij : i < j) (hb : 0 < b) (ha : 0 ≤ a - b * slope ε i j)
    (ha' : a - b * slope ε i j ≤ 1) :
    convexHull ℝ {point ε i, point ε j, baseSimilarity ε i j (a, b)} ⊆ stripAbove ε i j := by
  have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij.le
  have hgap : 0 ≤ (j : ℝ) - (i : ℝ) := sub_nonneg.mpr hij'
  apply convexHull_min ?_ (convex_stripAbove ε i j)
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨le_rfl, hij', le_rfl⟩
  · refine ⟨hij', le_rfl, sub_nonneg.mp ?_⟩
    change 0 ≤ secantHeight ε i j (point ε j)
    simp [secantHeight_point]
  · refine ⟨?_, ?_, sub_nonneg.mp ?_⟩
    · rw [apex_x]
      exact le_add_of_nonneg_right (mul_nonneg hgap ha)
    · rw [apex_x]
      have h := mul_le_mul_of_nonneg_left ha' hgap
      linarith only [h]
    · change 0 ≤ secantHeight ε i j (baseSimilarity ε i j (a, b))
      rw [apex_height]
      exact mul_nonneg (mul_nonneg hgap hb.le) (add_nonneg zero_le_one (sq_nonneg _))

/-- The moved filled triangle contains exactly the two endpoint indices, even among
all natural-number points on the parabola. -/
private theorem point_mem_image_iff {ε a b : ℝ} {i j k : ℕ}
    (hε : 0 < ε) (hij : i < j) (hb : 0 < b) (ha : 0 ≤ a - b * slope ε i j)
    (ha' : a - b * slope ε i j ≤ 1) :
    point ε k ∈ baseSimilarity ε i j '' filledTriangle a b ↔ k = i ∨ k = j := by
  rw [image_filledTriangle]
  constructor
  · intro hk
    have hs := hull_subset_stripAbove hij hb ha ha' hk
    have hik : i ≤ k := by
      have h : (i : ℝ) ≤ (k : ℝ) := hs.1
      exact_mod_cast h
    have hkj : k ≤ j := by
      have h : (k : ℝ) ≤ (j : ℝ) := hs.2.1
      exact_mod_cast h
    by_cases hki : k = i
    · exact Or.inl hki
    by_cases hkj' : k = j
    · exact Or.inr hkj'
    have hheight : 0 ≤ secantHeight ε i j (point ε k) := sub_nonneg.mpr hs.2.2
    have hik' : i < k := lt_of_le_of_ne hik (fun h => hki h.symm)
    exact False.elim ((not_lt_of_ge hheight)
      (interior_index_below_secant hε hik' (lt_of_le_of_ne hkj hkj')))
  · rintro (rfl | rfl) <;> apply subset_convexHull ℝ <;> simp

/-- A single bound on `ε` works for every pair of the same finite sample. -/
private theorem all_pairs_exact_intersection {a b ε : ℝ} {n : ℕ}
    (ha : a < 1) (hb : 0 < b) (hε : 0 < ε)
    (hsmall : ε * (2 * (n : ℝ) * b) < a) (i j : Fin n) (hij : i < j) :
    sample n ε ∩ (baseSimilarity ε i.val j.val '' filledTriangle a b) =
      {point ε i.val, point ε j.val} := by
  have hijNat : i.val < j.val := hij
  have hi : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < (n : ℝ) := by exact_mod_cast j.isLt
  have hsum : (i.val : ℝ) + (j.val : ℝ) ≤ 2 * (n : ℝ) := by linarith only [hi, hj]
  have hm : 0 ≤ slope ε i.val j.val :=
    mul_nonneg hε.le (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hbm : b * slope ε i.val j.val ≤ ε * (2 * (n : ℝ) * b) := calc
    _ ≤ b * (ε * (2 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hε.le) hb.le
    _ = _ := by ring
  have hleft : 0 ≤ a - b * slope ε i.val j.val := (sub_pos.mpr (hbm.trans_lt hsmall)).le
  have hright : a - b * slope ε i.val j.val ≤ 1 :=
    (sub_le_self _ (mul_nonneg hb.le hm)).trans ha.le
  have hpoint := fun k : ℕ =>
    point_mem_image_iff (k := k) hε hijNat hb hleft hright
  ext z
  constructor
  · rintro ⟨⟨k, rfl⟩, hk⟩
    rcases (hpoint k.val).mp hk with h | h <;> simp [h]
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨⟨i, rfl⟩, (hpoint i.val).mpr (Or.inl rfl)⟩
    · exact ⟨⟨j, rfl⟩, (hpoint j.val).mpr (Or.inr rfl)⟩

/-- The bound `a / (2 * (n + 1) * b)` works uniformly for all pairs. -/
private theorem exists_small_epsilon_all_pairs {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b)
    (n : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ i j : Fin n, i < j →
      sample n ε ∩ (baseSimilarity ε i.val j.val '' filledTriangle a b) =
        {point ε i.val, point ε j.val} := by
  let denominator : ℝ := 2 * ((n : ℝ) + 1) * b
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hden : 0 < denominator := mul_pos (mul_pos (by norm_num) (by linarith only [hn])) hb
  refine ⟨a / denominator, div_pos ha hden, ?_⟩
  intro ε hε hε₀ i j hij
  have hbound : ε * denominator < a := (lt_div_iff₀ hden).mp hε₀
  have hfactor : 2 * (n : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith
  have hsmall : ε * (2 * (n : ℝ) * b) < a :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfactor hb.le) hε.le).trans_lt hbound
  exact all_pairs_exact_intersection ha' hb hε hsmall i j hij


end

end Parabola

private theorem parabola_apex_coordinates (ε : ℝ) (i j : ℕ) (a : ℂ) :
    let p := equivRealProdLm.symm (Parabola.point ε i)
    let q := equivRealProdLm.symm (Parabola.point ε j)
    equivRealProdLm.symm (Parabola.baseSimilarity ε i j (a.re, a.im)) =
      p + a.re • (q - p) + a.im • (I * (q - p)) := by
  dsimp only
  apply Complex.ext
  · simp only [equivRealProdLm_symm_apply_re, add_re, smul_re, smul_eq_mul, sub_re,
      mul_re, I_re, I_im, sub_im, equivRealProdLm_symm_apply_im,
      Parabola.point]
    change (i : ℝ) + (((j : ℝ) - i) * a.re -
      (((j : ℝ) - i) * Parabola.slope ε i j) * a.im) = _
    simp only [Parabola.slope]
    ring
  · simp only [equivRealProdLm_symm_apply_im, add_im, smul_im, smul_eq_mul, sub_im,
      mul_im, I_re, I_im, sub_re, equivRealProdLm_symm_apply_re,
      Parabola.point]
    change ε * (i : ℝ) ^ 2 + ((((j : ℝ) - i) * Parabola.slope ε i j) * a.re +
      ((j : ℝ) - i) * a.im) = _
    simp only [Parabola.slope]
    ring

/-- One sample in general position realizes every pair by a direct similarity of the triangle. -/
theorem exists_generalPosition_exact_pair_intersections {x y z : ℂ}
    (hnc : ¬ Collinear ℝ ({x, y, z} : Set ℂ)) (n : ℕ) (_hn : 2 ≤ n) :
    ∃ p : Fin n → ℂ, Function.Injective p ∧
      (∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
        ¬ Collinear ℝ ({p i, p j, p k} : Set ℂ)) ∧
      (∀ i j : Fin n, i ≠ j → ∀ d ∈ ({y - x, z - y, x - z} : Set ℂ),
        ∀ r : ℝ, p j - p i ≠ r • d) ∧
      (∀ i j : Fin n, i ≠ j →
        ∃ (scale : ℝ) (turn : Circle) (offset : ℂ), 0 < scale ∧
          Set.range p ∩
            ((fun w => rotation turn (scale • w) + offset) ''
              convexHull ℝ ({x, y, z} : Set ℂ)) = {p i, p j}) := by
  classical
  obtain ⟨u, v, w, huv, hnorm⟩ := exists_longest_side_normalization hnc
  let a := normalizeBase u v w
  change 0 < a.re ∧ a.re < 1 ∧ 0 < a.im ∧
    (normalizeBase u v) '' filledTriangle x y z = filledTriangle 0 1 a at hnorm
  obtain ⟨ha, ha', hb, hnorm⟩ := hnorm
  obtain ⟨cap, hcap, hpairs⟩ := Parabola.exists_small_epsilon_all_pairs ha ha' hb n
  let sides : Finset ℂ := {y - x, z - y, x - z}
  let dirs := sides.image equivRealProdLm
  have hdirs : ∀ d ∈ dirs, d ≠ 0 := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
    have hs_ne : s ≠ 0 := by
      simp only [sides, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact sub_ne_zero.mpr (ne₁₂_of_not_collinear hnc).symm
      · exact sub_ne_zero.mpr (ne₂₃_of_not_collinear hnc).symm
      · exact sub_ne_zero.mpr (ne₁₃_of_not_collinear hnc)
    exact fun h => hs_ne (equivRealProdLm.injective (h.trans (map_zero _).symm))
  let ε := Directions.parabolaEps cap ((n : ℝ) + 1) dirs
  let p := fun i : Fin n => equivRealProdLm.symm (Parabola.point ε i.val)
  obtain ⟨hε, hεcap, hinj, hsecant, htriple⟩ :=
    Directions.parabola_generalPosition n hcap dirs hdirs
  have hp_inj : Function.Injective p := fun _ _ h => hinj (equivRealProdLm.symm.injective h)
  have hp_coord (i : Fin n) :
      equivRealProdLm (p i) = Directions.parabolaPoint ε (i.val : ℝ) :=
    equivRealProdLm.apply_symm_apply _
  refine ⟨p, hp_inj, ?_, ?_, ?_⟩
  · intro i j k hij hik hjk hcol
    let triple : Set ℂ := {p i, p j, p k}
    obtain ⟨d, hd⟩ := (collinear_iff_of_mem (k := ℝ) (s := triple) (p₀ := p i) (by
      simp [triple])).mp hcol
    have hcol_image : Collinear ℝ (equivRealProdLm '' triple) := by
      refine (collinear_iff_of_mem (p₀ := equivRealProdLm (p i))
        (Set.mem_image_of_mem _ (by simp [triple]))).mpr ⟨equivRealProdLm d, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨r, hr⟩ := hd t ht
      change t = r • d + p i at hr
      refine ⟨r, ?_⟩
      change equivRealProdLm t = r • equivRealProdLm d + equivRealProdLm (p i)
      simpa only [map_add, map_smul] using congrArg equivRealProdLm hr
    apply htriple i j k hij hik hjk
    simpa only [triple, Set.image_insert_eq, Set.image_singleton, hp_coord] using hcol_image
  · intro i j hij d hd r h
    have hd_sides : d ∈ sides := by
      simpa only [sides, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] using hd
    apply hsecant i j hij (equivRealProdLm d) (Finset.mem_image_of_mem _ hd_sides) r
    simpa only [map_sub, map_smul, hp_coord] using congrArg equivRealProdLm h
  · have ordered (i j : Fin n) (hij : i < j) :
        ∃ (scale : ℝ) (turn : Circle) (offset : ℂ), 0 < scale ∧
          Set.range p ∩
            ((fun w => rotation turn (scale • w) + offset) ''
              filledTriangle x y z) = {p i, p j} := by
      let f := (baseMap (p i) (p j)).comp (normalizeBase u v)
      let factor := (p j - p i) / (v - u)
      obtain ⟨⟨turn, hscale, hf⟩, hplaced⟩ :=
        place_normalized_triangle huv (hp_inj.ne hij.ne) hnorm
      have htriangle :
          equivRealProdLm.symm ''
            (Parabola.baseSimilarity ε i.val j.val '' Parabola.filledTriangle a.re a.im) =
              f '' filledTriangle x y z := by
        rw [Parabola.image_filledTriangle]
        change equivRealProdLm.symm.toLinearMap '' convexHull ℝ
          {Parabola.point ε i.val, Parabola.point ε j.val,
            Parabola.baseSimilarity ε i.val j.val (a.re, a.im)} = _
        rw [LinearMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq,
          Set.image_singleton]
        change filledTriangle (p i) (p j)
          (equivRealProdLm.symm (Parabola.baseSimilarity ε i.val j.val (a.re, a.im))) = _
        rw [parabola_apex_coordinates, hplaced]
      have hrange : equivRealProdLm.symm '' Parabola.sample n ε = Set.range p :=
        (Set.range_comp' _ _).symm
      have hintersection := congrArg (fun s : Set (ℝ × ℝ) => equivRealProdLm.symm '' s)
        (hpairs ε hε hεcap i j hij)
      rw [Set.image_inter equivRealProdLm.symm.injective, hrange, htriangle, Set.image_pair]
        at hintersection
      have htransform (t : ℂ) :
          f t = rotation turn (‖factor‖ • t) + (p i - factor * u) := by
        rw [map_smul]
        exact hf t
      refine ⟨‖factor‖, turn, p i - factor * u, hscale, ?_⟩
      rw [← Set.image_congr' htransform]
      exact hintersection
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ordered i j hlt
    · rw [Set.pair_comm (p i) (p j)]
      exact ordered j i hgt

end D5.S3.Geometry.Polygons.TrianglePairContainment
