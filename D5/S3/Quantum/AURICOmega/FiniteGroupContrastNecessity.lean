/- GID: D5/S3/Quantum/AURICOmega/FiniteGroupContrastNecessity
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteGroupContrastNecessity
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Classify rational boundary contrasts using the sign of the reflected overlap. -/

import OmegaBuild.Commands
import D5.S3.Quantum.AURICOmega.FiniteOrderContrast
import Mathlib.Analysis.Matrix.Order
import Mathlib.GroupTheory.OrderOfElement

/-!
Equality in the bilateral contrast bound gives a translated identity on
the span of the kernel rows. Finite order then restricts the rational contrast.
-/

compile_only_with_mathlib

namespace D5.S3.Quantum.AURICOmega.FiniteGroupContrastNecessity

open FiniteOrderContrast (abs_rational_coefficient_of_endomorphisms)
open Module
open scoped InnerProductSpace MatrixOrder

section Reflection

/-- Left and right invariance and symmetry swap the two readings, even on a nonabelian group. -/
private theorem reflection_swaps {G : Type*} [Group G] (K : G → G → ℝ)
    (hs : ∀ a b, K a b = K b a)
    (hl : ∀ c a b, K (c * a) (c * b) = K a b)
    (hr : ∀ c a b, K (a * c) (b * c) = K a b) (g h : G) :
    K 1 (h⁻¹ * g) = K g h ∧ K g (h⁻¹ * g) = K 1 h := by
  constructor
  · calc
      K 1 (h⁻¹ * g) = K h g := by simpa [mul_assoc] using (hl h 1 (h⁻¹ * g)).symm
      _ = K g h := hs h g
  · calc
      K g (h⁻¹ * g) = K 1 h⁻¹ := by simpa [mul_assoc] using (hr g⁻¹ g (h⁻¹ * g)).symm
      _ = K h 1 := by simpa using (hl h 1 h⁻¹).symm
      _ = K 1 h := hs h 1

/-- Equality in the four-point Gram estimate forces a zero entry and a vector identity. -/
private theorem reflection_equality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z w : E} {d : ℝ} (hd : d ≠ 0)
    (hx : ‖x‖ ^ 2 = 1) (hy : ‖y‖ ^ 2 = 1) (hz : ‖z‖ ^ 2 = 1) (hw : ‖w‖ ^ 2 = 1)
    (ha : ⟪y, w⟫_ℝ = ⟪x, z⟫_ℝ) (hb : ⟪x, w⟫_ℝ = ⟪y, z⟫_ℝ)
    (hd_def : d = ⟪x, z⟫_ℝ - ⟪y, z⟫_ℝ)
    (hk : 0 ≤ ⟪z, w⟫_ℝ) (heq : d ^ 2 = 1 - ⟪x, y⟫_ℝ) :
    ⟪z, w⟫_ℝ = 0 ∧ x - y = d • (z - w) := by
  have hnorm : ‖(x - y) - d • (z - w)‖ ^ 2 = -2 * d ^ 2 * ⟪z, w⟫_ℝ := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_sub_sq_real x y, norm_sub_sq_real z w, hx, hy, hz, hw, real_inner_smul_right,
      inner_sub_left, inner_sub_right, inner_sub_right, ha, hb]
    have hd' : ⟪x, z⟫_ℝ - ⟪y, z⟫_ℝ = d := hd_def.symm
    linear_combination -4 * d * hd' - 2 * heq
  have hzero : ⟪z, w⟫_ℝ = 0 := by
    by_contra hk0
    have hpos : 0 < d ^ 2 * ⟪z, w⟫_ℝ :=
      mul_pos (sq_pos_of_ne_zero hd) (lt_of_le_of_ne hk (Ne.symm hk0))
    nlinarith only [hnorm, hpos, sq_nonneg ‖(x - y) - d • (z - w)‖]
  refine ⟨hzero, sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  simpa [hzero] using hnorm

end Reflection

section TranslatedProfiles

private def shift {G : Type*} [Group G] (a : G) : End ℂ (G → ℂ) where
  toFun f b := f (a⁻¹ * b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_profile {G : Type*} [Group G] {K : G → G → ℝ}
    (hl : ∀ c a b, K (c * a) (c * b) = K a b) (a k : G) :
    shift a (fun b ↦ (K k b : ℂ)) = fun b ↦ (K (a * k) b : ℂ) := by
  funext b
  exact congrArg (fun r : ℝ => (r : ℂ)) (by simpa [mul_assoc] using (hl a k (a⁻¹ * b)).symm)

private def profileSpan {G : Type*} (K : G → G → ℝ) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range fun k b ↦ (K k b : ℂ))

private def profile {G : Type*} (K : G → G → ℝ) (k : G) : profileSpan K :=
  ⟨fun b ↦ (K k b : ℂ), Submodule.subset_span (Set.mem_range_self k)⟩

private def act {G : Type*} [Group G] {K : G → G → ℝ}
    (hl : ∀ c a b, K (c * a) (c * b) = K a b) : G →* End ℂ (profileSpan K) where
  toFun a := (shift a).restrict (by
    intro f hf
    have hle : profileSpan K ≤ (profileSpan K).comap (shift a) := by
      rw [profileSpan, Submodule.span_le]
      rintro - ⟨k, rfl⟩
      change shift a (fun b ↦ (K k b : ℂ)) ∈ profileSpan K
      rw [shift_profile hl]
      exact (profile K (a * k)).property
    exact hle hf)
  map_one' := by ext f b; change (f : G → ℂ) (1⁻¹ * b) = f.val b; simp
  map_mul' a c := by
    ext f b
    change (f : G → ℂ) ((a * c)⁻¹ * b) = f.val (c⁻¹ * (a⁻¹ * b))
    simp [mul_assoc]

private theorem act_profile {G : Type*} [Group G] {K : G → G → ℝ}
    (hl : ∀ c a b, K (c * a) (c * b) = K a b) (a k : G) :
    act hl a (profile K k) = profile K (a * k) :=
  Subtype.ext (shift_profile hl a k)

private theorem half_of_profile_relation {G : Type*} [Group G] [Finite G]
    {K : G → G → ℝ} (hdiag : ∀ a, K a a = 1)
    (hl : ∀ c a b, K (c * a) (c * b) = K a b)
    {g h : G} {d : ℚ} (hd : 0 < d) (hdUpper : d < 2) (hdOne : d ≠ 1)
    (ht : K 1 g ≠ 1)
    (heq : ∀ a b, K a b - K (g * a) b =
      (d : ℝ) * (K (h * a) b - K ((h⁻¹ * g) * a) b)) : d = 1 / 2 := by
  let A := act hl
  let U := A g
  let V := A h
  have hu : U ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hv : V ^ orderOf h = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hu1 : U ≠ 1 := by
    intro he
    apply ht
    have hv' : profile K g = profile K 1 := by
      simpa [U, A, act_profile] using congrArg (fun L : End ℂ (profileSpan K) =>
        L (profile K 1)) he
    exact Complex.ofReal_injective (by
      have hg := congrArg (fun x : profileSpan K => x.val g) hv'
      simpa [profile, hdiag] using hg.symm)
  let L : End ℂ (profileSpan K) := V * U - (d : ℂ) • U - (V - (d : ℂ) • (V * V))
  have hzero : ∀ a, L (profile K a) = 0 := by
    intro a
    apply Subtype.ext
    funext b
    have he' := heq a (h⁻¹ * b)
    have htranslate (curr : G) : K curr (h⁻¹ * b) = K (h * curr) b := by
      simpa [mul_assoc] using (hl h curr (h⁻¹ * b)).symm
    simp only [htranslate, ← mul_assoc, mul_inv_cancel, one_mul] at he'
    have heC := congrArg (fun r : ℝ => (r : ℂ)) he'
    push_cast at heC
    simp only [L, U, V, A, LinearMap.sub_apply, End.mul_apply, LinearMap.smul_apply,
      act_profile]
    change (K (h * (g * a)) b : ℂ) - (d : ℂ) * (K (g * a) b : ℂ) -
      ((K (h * a) b : ℂ) - (d : ℂ) * (K (h * (h * a)) b : ℂ)) = 0
    rw [← mul_assoc h g a, ← mul_assoc h h a]
    linear_combination -heC
  have hL_aux (f : G → ℂ) (hf : f ∈ profileSpan K) :
      L ⟨f, hf⟩ = 0 := by
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨a, rfl⟩ := hf; exact hzero a
    | zero => exact map_zero L
    | add f g hf hg ihf ihg =>
      change L (⟨f, hf⟩ + ⟨g, hg⟩) = 0
      rw [map_add, ihf, ihg, add_zero]
    | smul c f hf ihf =>
      change L (c • ⟨f, hf⟩) = 0
      rw [map_smul, ihf, smul_zero]
  have hL : ∀ x : profileSpan K, L x = 0 := fun x ↦ hL_aux x.val x.property
  have hcases := abs_rational_coefficient_of_endomorphisms (d := d)
    (orderOf_pos g).ne' (orderOf_pos h).ne' hu hv hu1 (fun x ↦ by
      apply sub_eq_zero.mp
      simpa [L] using hL x)
  rw [abs_of_pos hd] at hcases
  rcases hcases with hone | hhalf | htwo
  · exact (hdOne hone).elim
  · exact hhalf
  · linarith

end TranslatedProfiles

section BoundaryClassification

private theorem gram_vectors {G : Type*} [Fintype G] {K : Matrix G G ℝ}
    (hPSD : K.PosSemidef) :
    ∃ v : G → EuclideanSpace ℝ G, ∀ a b, ⟪v a, v b⟫_ℝ = K a b := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hPSD.nonneg
  refine ⟨fun a ↦ WithLp.toLp 2 fun i ↦ B i a, ?_⟩
  intro a b
  rw [EuclideanSpace.inner_toLp_toLp]
  have hab := congrArg (fun M : Matrix G G ℝ => M a b) hB
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial] at hab
  rw [hab, dotProduct]
  simp [mul_comm]

/-- Positive boundary rigidity for real PSD bi-invariant kernels with rational contrast. -/
private theorem positive_boundary_of_psd {G : Type*} [Group G] [Finite G] (K : Matrix G G ℝ)
    (hPSD : K.PosSemidef) (hdiag : ∀ a, K a a = 1)
    (hl : ∀ c a b, K (c * a) (c * b) = K a b)
    (hr : ∀ c a b, K (a * c) (b * c) = K a b)
    {g h : G} {d : ℚ} (hreflect : 0 ≤ K h (h⁻¹ * g))
    (hd : 0 < d) (hdUpper : d < 2) (hdOne : d ≠ 1)
    (hd_def : (d : ℝ) = K 1 h - K g h) (heq : (d : ℝ) ^ 2 = 1 - K 1 g) :
    d = 1 / 2 ∧ K 1 g = 3 / 4 := by
  let := Fintype.ofFinite G
  obtain ⟨v, hgram⟩ := gram_vectors hPSD
  have hsymm (a b : G) : K a b = K b a := by
    rw [← hgram a b, ← hgram b a, real_inner_comm]
  obtain ⟨hb, ha⟩ := reflection_swaps K hsymm hl hr g h
  have hunit (a : G) : ‖v a‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hgram, hdiag]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨_, hv⟩ := reflection_equality (x := v 1) (y := v g) (z := v h) (w := v (h⁻¹ * g))
    hdR.ne' (hunit 1) (hunit g) (hunit h) (hunit (h⁻¹ * g))
    (by simpa only [hgram] using ha) (by simpa only [hgram] using hb)
    (by simpa only [hgram] using hd_def) (by simpa only [hgram] using hreflect)
    (by simpa only [hgram] using heq)
  have ht : K 1 g ≠ 1 := by nlinarith only [heq, sq_pos_of_ne_zero hdR.ne']
  have hhalf := half_of_profile_relation (h := h) hdiag hl hd hdUpper hdOne ht (fun a b ↦ by
    have hrow := congrArg (fun x => ⟪x, v (b * a⁻¹)⟫_ℝ) hv
    simp only [inner_sub_left, real_inner_smul_left, hgram] at hrow
    have hr' (c : G) : K (c * a) b = K c (b * a⁻¹) := by
      simpa [mul_assoc] using hr a c (b * a⁻¹)
    have hr1 : K a b = K 1 (b * a⁻¹) := by simpa only [one_mul] using hr' 1
    rw [hr1, hr' g, hr' h, hr' (h⁻¹ * g)]
    exact hrow)
  refine ⟨hhalf, ?_⟩
  rw [hhalf] at heq
  norm_num at heq
  linarith

private theorem classified_signed_boundary {G : Type*} [Group G] [Finite G]
    (K : Matrix G G ℝ) (hPSD : K.PosSemidef) (hdiag : ∀ a, K a a = 1)
    (hl : ∀ c a b, K (c * a) (c * b) = K a b)
    (hr : ∀ c a b, K (a * c) (b * c) = K a b)
    {g h : G} {d : ℚ} (hreflect : 0 ≤ K h (h⁻¹ * g))
    (hd_def : (d : ℝ) = K 1 h - K g h) (heq : (d : ℝ) ^ 2 = 1 - K 1 g) :
    (K 1 g = 0 ∧ (d = -1 ∨ d = 1)) ∨
    (K 1 g = 3 / 4 ∧ (d = -1 / 2 ∨ d = 1 / 2)) ∨ (K 1 g = 1 ∧ d = 0) := by
  by_cases hd0 : d = 0
  · right; right
    refine ⟨?_, hd0⟩
    rw [hd0] at heq
    norm_num at heq
    linarith
  by_cases hneg : d = -1
  · left
    refine ⟨?_, Or.inl hneg⟩
    rw [hneg] at heq
    norm_num at heq
    linarith
  by_cases hpos : d = 1
  · left
    refine ⟨?_, Or.inr hpos⟩
    rw [hpos] at heq
    norm_num at heq
    linarith
  have hK : -1 ≤ K 1 g := by
    let := Fintype.ofFinite G
    obtain ⟨v, hgram⟩ := gram_vectors hPSD
    have hunit (a : G) : ‖v a‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hgram, hdiag]
    have hsum := norm_add_sq_real (v 1) (v g)
    rw [hunit, hunit, hgram] at hsum
    linarith only [hsum, sq_nonneg ‖v 1 + v g‖]
  have habs : |d| < (2 : ℚ) := by
    have hreal : |(d : ℝ)| < (2 : ℝ) := by
      apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
      rw [sq_abs, heq]
      linarith only [hK]
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa only [Rat.cast_abs, Rat.cast_ofNat] using hreal
  right; left
  rcases lt_or_gt_of_ne hd0 with hd | hd
  · have hsymm (a b : G) : K a b = K b a := by
      simpa using (hPSD.isHermitian.apply b a)
    obtain ⟨hb, ha⟩ := reflection_swaps K hsymm hl hr g h
    have hdneg : ((-d : ℚ) : ℝ) = K 1 (h⁻¹ * g) - K g (h⁻¹ * g) := by
      rw [hb, ha, Rat.cast_neg, hd_def, neg_sub]
    let w := h⁻¹ * g
    have hsame : K w (w⁻¹ * g) = K h w := by
      calc
        K w (w⁻¹ * g) = K h⁻¹ (g⁻¹ * h) := by
          simpa [w, mul_assoc] using (hr g⁻¹ w (w⁻¹ * g)).symm
        _ = K 1 (h * (g⁻¹ * h)) := by
          simpa using (hl h h⁻¹ (g⁻¹ * h)).symm
        _ = K w h := by
          simpa [w, mul_assoc] using (hr w 1 (h * (g⁻¹ * h))).symm
        _ = K h w := hsymm w h
    have hreflect' : 0 ≤ K w (w⁻¹ * g) := hsame.symm ▸ hreflect
    obtain ⟨hhalf, ht⟩ := positive_boundary_of_psd K hPSD hdiag hl hr hreflect'
      (neg_pos.mpr hd) (by linarith only [(abs_lt.mp habs).1])
      (by intro he; apply hneg; linarith) hdneg (by simpa using heq)
    exact ⟨ht, Or.inl (by linarith only [hhalf])⟩
  · obtain ⟨hhalf, ht⟩ :=
      positive_boundary_of_psd K hPSD hdiag hl hr hreflect hd (abs_lt.mp habs).2 hpos hd_def heq
    exact ⟨ht, Or.inr hhalf⟩

/-- On the rational equality boundary, a nonnegative reflected overlap at nonzero
contrast is equivalent to its vanishing together with the five signed possibilities. -/
theorem signed_boundary_iff_of_psd {G : Type*} [Group G] [Finite G]
    (K : Matrix G G ℝ) (hPSD : K.PosSemidef) (hdiag : ∀ a, K a a = 1)
    (hl : ∀ c a b, K (c * a) (c * b) = K a b)
    (hr : ∀ c a b, K (a * c) (b * c) = K a b)
    {g h : G} {d : ℚ}
    (hd_def : (d : ℝ) = K 1 h - K g h) (heq : (d : ℝ) ^ 2 = 1 - K 1 g) :
    (d ≠ 0 → 0 ≤ K h (h⁻¹ * g)) ↔
    (((K 1 g = 0 ∧ (d = -1 ∨ d = 1)) ∨
      (K 1 g = 3 / 4 ∧ (d = -1 / 2 ∨ d = 1 / 2)) ∨ (K 1 g = 1 ∧ d = 0))) ∧
      (d ≠ 0 → K h (h⁻¹ * g) = 0) := by
  constructor
  · intro hreflect
    by_cases hd0 : d = 0
    · refine ⟨Or.inr (Or.inr ⟨?_, hd0⟩), fun h ↦ (h hd0).elim⟩
      rw [hd0] at heq
      norm_num at heq
      linarith
    have href := hreflect hd0
    refine ⟨classified_signed_boundary K hPSD hdiag hl hr href hd_def heq, ?_⟩
    intro hd
    let := Fintype.ofFinite G
    obtain ⟨v, hgram⟩ := gram_vectors hPSD
    have hsymm (a b : G) : K a b = K b a := by
      rw [← hgram a b, ← hgram b a, real_inner_comm]
    obtain ⟨hb, ha⟩ := reflection_swaps K hsymm hl hr g h
    have hunit (a : G) : ‖v a‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hgram, hdiag]
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    obtain ⟨hz, _⟩ := reflection_equality (x := v 1) (y := v g) (z := v h) (w := v (h⁻¹ * g))
      hdR (hunit 1) (hunit g) (hunit h) (hunit (h⁻¹ * g))
      (by simpa only [hgram] using ha) (by simpa only [hgram] using hb)
      (by simpa only [hgram] using hd_def) (by simpa only [hgram] using href)
      (by simpa only [hgram] using heq)
    simpa only [hgram] using hz

  · rintro ⟨_, hzero⟩ hd
    exact (hzero hd).ge

end BoundaryClassification

end D5.S3.Quantum.AURICOmega.FiniteGroupContrastNecessity
