/- GID: D5/S3/Geometry/ProbabilityTransport/FirstPrimeSweptLowerBoundary
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/FirstPrimeSweptLowerBoundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The fastest final ray is the exact lower boundary of the swept first-prime hull. -/

module

public import D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
import all D5.S3.Geometry.ProbabilityTransport.ClockReadoutBox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The normalized two-readout sweep attains its lower support along one ray. -/

set_option autoImplicit false

namespace D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary

open Real Set
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
  (X Y response sweptVertices sinh_band)

noncomputable section

private theorem cosh_band : cosh (log 3 - log 2) = 13 / 12 := by
  rw [← Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.cosh_log (by norm_num : 0 < (3 : ℝ) / 2)]
  norm_num

private theorem x_pos {s t : ℝ} (h : log 2 < s * t) : 0 < X s t :=
  sinh_pos_iff.mpr (sub_pos.mpr h)

private theorem rate_ray_antitone {a b d t : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hlo : log 2 < a * t) (hhi : b * (t + d) ≤ log 3) :
    StrictAntiOn (fun s => Y s d t / X s t) (Icc a b) := by
  have hDeriv (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun r => Y r d t / X r t)
        (((t + d) * cosh (s * (t + d) - log 2) * X s t -
          Y s d t * (t * cosh (s * t - log 2))) / X s t ^ 2) s := by
    have hx : HasDerivAt (fun r => X r t) (t * cosh (s * t - log 2)) s := by
      simpa [X, mul_comm, Function.comp_def] using (hasDerivAt_sinh (s * t - log 2)).comp s
        (((hasDerivAt_id s).mul_const t).sub_const (log 2))
    have hy : HasDerivAt (fun r => Y r d t)
        ((t + d) * cosh (s * (t + d) - log 2)) s := by
      simpa [Y, mul_comm, Function.comp_def] using
        (hasDerivAt_sinh (s * (t + d) - log 2)).comp s
          (((hasDerivAt_id s).mul_const (t + d)).sub_const (log 2))
    exact hy.div hx (x_pos (hlo.trans_le (mul_le_mul_of_nonneg_right hs.1 ht.le))).ne'
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun s hs => (hDeriv s hs).continuousAt.continuousWithinAt)
  intro s hs
  have hs' := interior_subset hs
  have hlow := hlo.trans_le (mul_le_mul_of_nonneg_right hs'.1 ht.le)
  have hhigh := (mul_le_mul_of_nonneg_right hs'.2 (add_nonneg ht.le hd.le)).trans hhi
  have hspos : 0 < s := pos_of_mul_pos_left ((log_pos (by norm_num : (1 : ℝ) < 2)).trans hlow) ht.le
  let u := s * t - log 2
  let v := s * (t + d) - log 2
  have huv : v - u = s * d := by dsimp [u, v]; ring
  have hu : 0 < u := sub_pos.mpr hlow
  have hdu : u ≤ v := by linarith only [huv, mul_pos hspos hd]
  have hv : v ≤ log 3 - log 2 := sub_le_sub_right hhigh _
  have hcosh : cosh v ≤ 13 / 12 := by
    rw [← cosh_band]
    exact cosh_le_cosh.mpr
      (by simpa [abs_of_nonneg (hu.le.trans hdu), abs_of_nonneg ((hu.le.trans hdu).trans hv)] using hv)
  have hsinh : sinh u ≤ 5 / 12 := by
    rw [← sinh_band]
    exact sinh_strictMono.monotone (hdu.trans hv)
  have hprod : cosh v * sinh u ≤ 65 / 144 := by
    calc
      cosh v * sinh u ≤ (13 / 12) * (5 / 12) :=
        mul_le_mul hcosh hsinh (sinh_nonneg_iff.mpr hu.le) (by norm_num)
      _ = _ := by norm_num
  have hlog : (65 : ℝ) / 144 < log 2 := by linarith only [log_two_gt_d9]
  have hct := mul_lt_mul_of_pos_left (hprod.trans_lt (hlog.trans hlow)) hd
  have hst := mul_le_mul_of_nonneg_left
    (self_le_sinh_iff.mpr (mul_nonneg hspos.le hd.le)) ht.le
  have hsub : sinh v * cosh u - cosh v * sinh u = sinh (s * d) := by
    rw [← sinh_sub, huv]
  rw [(hDeriv s hs').deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (x_pos hlow))
  change (t + d) * cosh v * sinh u - sinh v * (t * cosh u) < 0
  calc
    _ = d * (cosh v * sinh u) - t * sinh (s * d) := by rw [← hsub]; ring
    _ < 0 := by nlinarith only [hct, hst]

/-- The ray through zero and the fastest final response. -/
@[expose] public def lowerRay (b d t x : ℝ) : ℝ :=
  let F := response b d t
  F.2 / F.1 * x

/-- The fastest final response attains the swept lower boundary across the horizontal projection. -/
public theorem lower_boundary {rates : Set ℝ} {a b d t₀ t₁ : ℝ}
    (hd : 0 < d) (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁)
    (hlo : log 2 < a * t₀) (hhi : b * (t₁ + d) ≤ log 3)
    (hbS : b ∈ rates) (hS : rates ⊆ Icc a b) :
    let F := response b d t₁
    let L := lowerRay b d t₁
    let K := convexHull ℝ (sweptVertices rates d t₀ t₁)
    0 < F.1 ∧
      (∀ p ∈ K, p.1 ∈ Icc 0 F.1 ∧ L p.1 ≤ p.2) ∧
      ∀ x ∈ Icc 0 F.1, (x, L x) ∈ segment ℝ 0 F ∧ (x, L x) ∈ K := by
  have ha : 0 < a := pos_of_mul_pos_left ((log_pos (by norm_num : (1 : ℝ) < 2)).trans hlo) ht₀.le
  have ht₁ : 0 < t₁ := ht₀.trans_le h01
  have hab' : a ≤ b := (hS hbS).1
  have halo : log 2 < a * t₁ := hlo.trans_le (mul_le_mul_of_nonneg_left h01 ha.le)
  let F := response b d t₁
  let m := F.2 / F.1
  let K := convexHull ℝ (sweptVertices rates d t₀ t₁)
  have hF : 0 < F.1 := x_pos (halo.trans_le (mul_le_mul_of_nonneg_right hab' ht₁.le))
  have hvertices : ∀ p ∈ sweptVertices rates d t₀ t₁,
      p.1 ∈ Icc 0 F.1 ∧ m * p.1 ≤ p.2 := by
    intro p hp
    rcases hp with rfl | ⟨s, hs, t, ht, rfl⟩
    · exact ⟨⟨le_rfl, hF.le⟩, by simp⟩
    have hs' := hS hs
    have hspos := ha.trans_le hs'.1
    have hloₛ := hlo.trans_le (mul_le_mul_of_nonneg_right hs'.1 ht₀.le)
    have hloₜ := hloₛ.trans_le (mul_le_mul_of_nonneg_left ht.1 hspos.le)
    have hx := x_pos hloₜ
    have hXle : X s t ≤ F.1 := sinh_strictMono.monotone (sub_le_sub_right
      ((mul_le_mul_of_nonneg_left ht.2 hspos.le).trans
        (mul_le_mul_of_nonneg_right hs'.2 ht₁.le)) _)
    have hlo₁ := hloₜ.trans_le (mul_le_mul_of_nonneg_left ht.2 hspos.le)
    have hshift (v : ℝ) : s * v - log 2 + s * d = s * (v + d) - log 2 := by ring
    have htanti : Y s d t₁ / X s t₁ ≤ Y s d t / X s t := by
      have h := ClockReadoutBox.slope_anti (s * d) (mul_pos hspos hd)
        (show s * t - log 2 ∈ Ioi 0 from sub_pos.mpr hloₜ)
        (show s * t₁ - log 2 ∈ Ioi 0 from sub_pos.mpr hlo₁)
        (sub_le_sub_right (mul_le_mul_of_nonneg_left ht.2 hspos.le) _)
      simpa only [ClockReadoutBox.responseRatio, hshift, X, Y] using h
    have hsanti := (rate_ray_antitone ht₁ hd halo hhi).antitoneOn hs' ⟨hab', le_rfl⟩ hs'.2
    exact ⟨⟨hx.le, hXle⟩, (le_div_iff₀ hx).mp (hsanti.trans htanti)⟩
  have hf : IsLinearMap ℝ (fun p : ℝ × ℝ => p.1) :=
    (LinearMap.fst ℝ ℝ ℝ).isLinear
  have hg : IsLinearMap ℝ (fun p : ℝ × ℝ => p.2 - m * p.1) := by
    constructor
    · intro p q
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    · intro u p
      change u * p.2 - m * (u * p.1) = u * (p.2 - m * p.1)
      ring
  have hhalf : Convex ℝ {p : ℝ × ℝ | p.1 ∈ Icc 0 F.1 ∧ m * p.1 ≤ p.2} := by
    convert ((convex_halfSpace_ge hf 0).inter (convex_halfSpace_le hf F.1)).inter
      (convex_halfSpace_ge hg 0) using 1
    ext p
    simp [sub_nonneg]
  refine ⟨hF, fun p hp => convexHull_min hvertices hhalf hp, ?_⟩
  have h0 : (0 : ℝ × ℝ) ∈ sweptVertices rates d t₀ t₁ := mem_insert 0 _
  have hFmem : F ∈ sweptVertices rates d t₀ t₁ :=
    mem_insert_of_mem _ ⟨b, hbS, t₁, ⟨h01, le_rfl⟩, rfl⟩
  have hsegK : segment ℝ (0 : ℝ × ℝ) F ⊆ K := segment_subset_convexHull h0 hFmem
  intro x hx
  let θ := x / F.1
  have hθ : θ ∈ Icc 0 1 := ⟨div_nonneg hx.1 hF.le, (div_le_iff₀ hF).2 (by simpa using hx.2)⟩
  have hθx : θ * F.1 = x := div_mul_cancel₀ _ hF.ne'
  have hw : AffineMap.lineMap (0 : ℝ × ℝ) F θ = (x, m * x) := by
    rw [AffineMap.lineMap_apply_module]
    apply Prod.ext
    · change (1 - θ) * 0 + θ * F.1 = x
      simpa using hθx
    · change (1 - θ) * 0 + θ * F.2 = m * x
      simp only [mul_zero, zero_add, θ, m]
      ring
  have hxseg := hw ▸ lineMap_mem_segment ℝ (0 : ℝ × ℝ) F hθ
  exact ⟨hxseg, hsegK hxseg⟩

end

end D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary
