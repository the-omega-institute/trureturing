/- GID: D5/S3/Algebra/QuadraticCayleyTorus
   generality: G
   mirror-B: D5/B/S3/Algebra/QuadraticCayleyTorus
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The kernel and the range of the Cayley map of a quadratic algebra over any field. -/

import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.LinearCombination

/-!
For a quadratic algebra over a field, the Cayley map sends a unit `z` to `z / star z`.
Units modulo nonzero scalars are the points of the projective line over the field where the
norm does not vanish. They fill the whole line exactly when the norm is anisotropic.
The split algebra and characteristic two are included.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Algebra.QuadraticCayleyTorus

open QuadraticAlgebra

variable {K : Type*} [Field K] {a b : K}

/-- The normalized Cayley map `z ↦ z / star z` into the norm-one elements. -/
def cayley (a b : K) : (QuadraticAlgebra K a b)ˣ →* unitary (QuadraticAlgebra K a b) where
  toFun z := ⟨z * star (↑z⁻¹ : QuadraticAlgebra K a b), by
    have h : (z : QuadraticAlgebra K a b) * ↑z⁻¹ = 1 := z.mul_inv
    have hs : star (z : QuadraticAlgebra K a b) * star (↑z⁻¹ : QuadraticAlgebra K a b) = 1 := by
      rw [← star_mul', h, star_one]
    rw [Unitary.mem_iff_self_mul_star, star_mul', star_star]
    linear_combination (star (z : QuadraticAlgebra K a b) * star (↑z⁻¹)) * h + hs⟩
  map_one' := by ext1; simp
  map_mul' x y := by
    ext1
    simp only [mul_inv_rev, Units.val_mul, star_mul', Submonoid.coe_mul]
    ring

/-- The nonzero scalars inside the unit group. -/
def scalars (a b : K) : Subgroup (QuadraticAlgebra K a b)ˣ :=
  (Units.map (algebraMap K (QuadraticAlgebra K a b) : K →* QuadraticAlgebra K a b)).range

private theorem cayley_mul_star (z : (QuadraticAlgebra K a b)ˣ) :
    (cayley a b z : QuadraticAlgebra K a b) * star (z : QuadraticAlgebra K a b) = z := by
  have hs : star (z : QuadraticAlgebra K a b) * star (↑z⁻¹ : QuadraticAlgebra K a b) = 1 := by
    rw [← star_mul', z.mul_inv, star_one]
  change (z : QuadraticAlgebra K a b) * star (↑z⁻¹) * star (z : QuadraticAlgebra K a b) = z
  linear_combination (z : QuadraticAlgebra K a b) * hs

private theorem cayley_eq_iff (z : (QuadraticAlgebra K a b)ˣ)
    (w : unitary (QuadraticAlgebra K a b)) :
    cayley a b z = w ↔
      (w : QuadraticAlgebra K a b) * star (z : QuadraticAlgebra K a b) = z := by
  constructor
  · rintro rfl
    exact cayley_mul_star z
  · intro h
    ext1
    have hu : IsUnit (star (z : QuadraticAlgebra K a b)) := z.isUnit.star
    exact hu.mul_right_cancel ((cayley_mul_star z).trans h.symm)

private theorem mem_ker_iff (z : (QuadraticAlgebra K a b)ˣ) :
    z ∈ (cayley a b).ker ↔ star (z : QuadraticAlgebra K a b) = z := by
  rw [MonoidHom.mem_ker, cayley_eq_iff]
  simp

private theorem mem_scalars_iff (z : (QuadraticAlgebra K a b)ˣ) :
    z ∈ scalars a b ↔ (z : QuadraticAlgebra K a b).im = 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    simp
  · intro h
    have hr : (z : QuadraticAlgebra K a b).re ≠ 0 := by
      intro hr
      exact z.ne_zero (QuadraticAlgebra.ext hr h)
    refine ⟨Units.mk0 _ hr, ?_⟩
    ext <;> simp [h]

/-- A norm-one element other than `-1` has invertible sum with `1`, also in the split algebra. -/
private theorem isUnit_one_add (hd : discr a b ≠ 0) (w : unitary (QuadraticAlgebra K a b))
    (hw : (w : QuadraticAlgebra K a b) ≠ -1) :
    IsUnit (1 + (w : QuadraticAlgebra K a b)) := by
  rw [isUnit_iff_norm_isUnit, isUnit_iff_ne_zero]
  intro h0
  apply hw
  have h1 : (w : QuadraticAlgebra K a b).norm = 1 := norm_eq_one_iff_mem_unitary.mpr w.property
  have ht : trace (w : QuadraticAlgebra K a b) = -2 := by
    simp only [norm_def, trace_def, re_add, im_add, re_one, im_one] at h0 h1 ⊢
    linear_combination h0 - h1
  have him : (w : QuadraticAlgebra K a b).im = 0 := by
    have h := im_sq_mul_discr (w : QuadraticAlgebra K a b)
    rw [ht, h1] at h
    have h' : (w : QuadraticAlgebra K a b).im ^ 2 * discr a b = 0 := by rw [h]; ring
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h').resolve_right hd)
  have hre : ((w : QuadraticAlgebra K a b).re + 1) ^ 2 = 0 := by
    simp only [norm_def, re_add, im_add, re_one, im_one, him] at h0
    linear_combination h0
  ext
  · simpa using eq_neg_of_add_eq_zero_left (pow_eq_zero_iff two_ne_zero |>.mp hre)
  · simpa using him

private theorem cayley_one_add (w : unitary (QuadraticAlgebra K a b))
    (u : (QuadraticAlgebra K a b)ˣ) (hu : (u : QuadraticAlgebra K a b) = 1 + w) :
    cayley a b u = w := by
  rw [cayley_eq_iff, hu, star_add, star_one, mul_add, mul_one,
    Unitary.mul_star_self_of_mem w.property, add_comm]

private theorem different_isUnit (hd : discr a b ≠ 0) :
    IsUnit ((ω : QuadraticAlgebra K a b) - star ω) := by
  have h := (isUnit_iff_ne_zero.mpr hd).map (algebraMap K (QuadraticAlgebra K a b))
  rw [algebraMap_discr] at h
  exact isUnit_pow_iff two_ne_zero |>.mp h

private theorem cayley_different (u : (QuadraticAlgebra K a b)ˣ)
    (hu : (u : QuadraticAlgebra K a b) = ω - star ω) : cayley a b u = -1 := by
  rw [cayley_eq_iff, hu, star_sub, star_star, Unitary.coe_neg, OneMemClass.coe_one]
  ring

private theorem cayley_surjective (hd : discr a b ≠ 0) : Function.Surjective (cayley a b) := by
  intro w
  by_cases hw : (w : QuadraticAlgebra K a b) = -1
  · obtain ⟨u, hu⟩ := different_isUnit (a := a) (b := b) hd
    exact ⟨u, (cayley_different u hu).trans (Subtype.ext hw.symm)⟩
  · obtain ⟨u, hu⟩ := isUnit_one_add hd w hw
    exact ⟨u, cayley_one_add w u hu⟩

private theorem neg_one_not_mem_range (h2 : (2 : K) ≠ 0) (hd : discr a b = 0)
    (hsurj : Function.Surjective (cayley a b)) : False := by
  rw [discr_def] at hd
  obtain ⟨z, hz⟩ := hsurj (-1)
  rw [cayley_eq_iff] at hz
  have hre := congrArg re hz
  have him := congrArg im hz
  simp only [Unitary.coe_neg, OneMemClass.coe_one, neg_mul, one_mul, re_neg, im_neg,
    re_star, im_star] at hre him
  apply (isUnit_iff_ne_zero.mp (isUnit_iff_norm_isUnit.mp z.isUnit))
  have h4 : (4 : K) ≠ 0 := by
    intro h
    exact h2 (mul_self_eq_zero.mp (by linear_combination h))
  apply (mul_eq_zero.mp (?_ : (4 : K) * _ = 0)).resolve_left h4
  rw [norm_def]
  generalize (z : QuadraticAlgebra K a b).re = x at *
  generalize (z : QuadraticAlgebra K a b).im = y at *
  linear_combination (-(2 * x + b * y)) * hre - y ^ 2 * hd

/-- Only scalars lie in the kernel of the Cayley map, except in characteristic two with `b = 0`,
where conjugation is the identity. -/
theorem cayley_ker_eq_scalars_iff (a b : K) :
    (cayley a b).ker = scalars a b ↔ ¬ ((2 : K) = 0 ∧ b = 0) := by
  constructor
  · rintro hker ⟨h2, hb⟩
    obtain ⟨x, hx⟩ : ∃ x : K, x * x - a ≠ 0 := by
      by_contra! h
      exact one_ne_zero (α := K) (by linear_combination h 1 - h 0)
    have hu : IsUnit (⟨x, 1⟩ : QuadraticAlgebra K a b) := by
      rw [isUnit_iff_norm_isUnit, isUnit_iff_ne_zero, norm_def]
      simpa [hb] using hx
    obtain ⟨u, hu⟩ := hu
    have hk : u ∈ (cayley a b).ker := by
      rw [mem_ker_iff, hu]
      ext
      · simp [hb]
      · simp only [star_mk]
        linear_combination -h2
    rw [hker, mem_scalars_iff, hu] at hk
    exact one_ne_zero hk
  · intro h
    ext z
    rw [mem_ker_iff, mem_scalars_iff]
    constructor
    · intro hz
      have h1 := congrArg re hz
      have h2 := congrArg im hz
      simp only [re_star, im_star] at h1 h2
      by_contra hy
      refine h ⟨(mul_eq_zero.mp ?_).resolve_right hy, (mul_eq_zero.mp ?_).resolve_right hy⟩
      · linear_combination -h2
      · linear_combination h1
    · intro h
      ext <;> simp [h]

/-- The Cayley map reaches every norm-one element exactly when the discriminant is nonzero, or
the algebra is a purely inseparable quadratic extension, whose only norm-one element is `1`. -/
theorem cayley_surjective_iff (a b : K) : Function.Surjective (cayley a b) ↔
    discr a b ≠ 0 ∨ ((2 : K) = 0 ∧ ¬ IsSquare a) := by
  constructor
  · intro hs
    by_cases hd : discr a b = 0
    · right
      by_cases h2 : (2 : K) = 0
      · refine ⟨h2, ?_⟩
        rintro ⟨c, hc⟩
        have hb : b = 0 := by
          rw [discr_def] at hd
          exact pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hd - 2 * a * h2)
        have hw : (⟨1 + c, 1⟩ : QuadraticAlgebra K a b) ∈
            unitary (QuadraticAlgebra K a b) := by
          rw [← norm_eq_one_iff_mem_unitary, norm_def]
          simp only [hb, hc]
          linear_combination c * h2
        obtain ⟨z, hz⟩ := hs ⟨_, hw⟩
        rw [cayley_eq_iff] at hz
        have hst : star (z : QuadraticAlgebra K a b) = z := by
          ext
          · simp [hb]
          · simp only [im_star]
            linear_combination -(z : QuadraticAlgebra K a b).im * h2
        rw [hst] at hz
        have h1 : (⟨1 + c, 1⟩ : QuadraticAlgebra K a b) = 1 :=
          z.isUnit.mul_right_cancel (by rw [one_mul]; exact hz)
        have := congrArg im h1
        simp at this
      · exact (neg_one_not_mem_range h2 hd hs).elim
    · exact .inl hd
  · rintro (hd | ⟨h2, ha⟩)
    · exact cayley_surjective hd
    · by_cases hb : b = 0
      · intro w
        refine ⟨1, ?_⟩
        rw [map_one]
        ext1
        have h1 : (w : QuadraticAlgebra K a b).norm = 1 :=
          norm_eq_one_iff_mem_unitary.mpr w.property
        rw [norm_def] at h1
        generalize (w : QuadraticAlgebra K a b) = v at *
        have hy : v.im = 0 := by
          by_contra hy
          refine ha ⟨(v.re + 1) / v.im, ?_⟩
          field_simp
          subst hb
          linear_combination -h1 - (v.re + 1) * h2
        have hx : (v.re - 1) ^ 2 = 0 := by
          rw [hy] at h1
          linear_combination h1 + (1 - v.re) * h2
        ext
        · simpa using (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hx)).symm
        · simpa using hy.symm
      · refine cayley_surjective ?_
        rw [discr_def]
        intro h
        exact hb (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination h - 2 * a * h2))

private theorem ker_eq_scalars (hd : discr a b ≠ 0) : (cayley a b).ker = scalars a b := by
  refine (cayley_ker_eq_scalars_iff a b).mpr fun ⟨h2, hb⟩ => hd ?_
  rw [discr_def, hb]
  linear_combination 2 * a * h2

/-- The range of the Cayley map over every field. A norm-one element `w` is attained exactly
when `1 + w` is a unit, except that `-1` needs nonzero discriminant or characteristic two. -/
theorem mem_range_cayley_iff (a b : K) (w : unitary (QuadraticAlgebra K a b)) :
    w ∈ (cayley a b).range ↔ IsUnit (1 + (w : QuadraticAlgebra K a b)) ∨
      (w = -1 ∧ (discr a b ≠ 0 ∨ (2 : K) = 0)) := by
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hd : discr a b = 0
    · by_cases h2 : (2 : K) = 0
      · right
        have hb : b = 0 := by
          rw [discr_def] at hd
          exact pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hd - 2 * a * h2)
        refine ⟨?_, .inr h2⟩
        rw [cayley_eq_iff, Unitary.coe_neg, OneMemClass.coe_one]
        ext
        · simp [hb]; linear_combination -(z : QuadraticAlgebra K a b).re * h2
        · simp
      · left
        rw [isUnit_iff_norm_isUnit, isUnit_iff_ne_zero]
        intro h0
        have hz := isUnit_iff_ne_zero.mp (isUnit_iff_norm_isUnit.mp z.isUnit)
        have hs : (1 + (cayley a b z : QuadraticAlgebra K a b)) *
            star (z : QuadraticAlgebra K a b) = star (z : QuadraticAlgebra K a b) + z := by
          rw [add_mul, one_mul, cayley_mul_star]
        have hn := congrArg norm hs
        rw [map_mul, h0, zero_mul] at hn
        rw [discr_def] at hd
        have h4 : (4 : K) ≠ 0 := fun h => h2 (mul_self_eq_zero.mp (by linear_combination h))
        apply hz
        apply (mul_eq_zero.mp (?_ : (4 : K) * _ = 0)).resolve_left h4
        simp only [norm_def, re_add, im_add, re_star, im_star] at hn ⊢
        linear_combination -hn - (z : QuadraticAlgebra K a b).im ^ 2 * hd
    · by_cases hw : (cayley a b z : QuadraticAlgebra K a b) = -1
      · exact .inr ⟨Subtype.ext hw, .inl hd⟩
      · exact .inl (isUnit_one_add hd _ hw)
  · rintro (h | ⟨rfl, hd | h2⟩)
    · obtain ⟨u, hu⟩ := h
      exact ⟨u, cayley_one_add w u hu⟩
    · exact cayley_surjective hd _
    · refine ⟨1, ?_⟩
      rw [map_one]
      ext1
      rw [Unitary.coe_neg, OneMemClass.coe_one]
      ext
      · simp only [re_one, re_neg]; linear_combination h2
      · simp

/-- The kernel of the Cayley map over every field: the scalars, or every unit when `2 = 0` and
`b = 0`. -/
theorem mem_ker_cayley_iff (z : (QuadraticAlgebra K a b)ˣ) :
    z ∈ (cayley a b).ker ↔ z ∈ scalars a b ∨ ((2 : K) = 0 ∧ b = 0) := by
  by_cases h : (2 : K) = 0 ∧ b = 0
  · refine iff_of_true ?_ (.inr h)
    rw [mem_ker_iff]
    ext
    · simp [h.2]
    · simp only [im_star]
      linear_combination -(z : QuadraticAlgebra K a b).im * h.1
  · rw [(cayley_ker_eq_scalars_iff a b).mpr h]; simp [h]

/-- For nonzero discriminant the Cayley map is a group isomorphism from units modulo scalars
onto norm-one elements. It equals `z² / N(z)`, its inverse is `w ↦ [1 + w]` away from `-1`,
and the remaining point `-1` comes from `ω - star ω`. -/
theorem cayley_quotient_equiv (hd : discr a b ≠ 0) :
    ∃ e : (QuadraticAlgebra K a b)ˣ ⧸ scalars a b ≃* unitary (QuadraticAlgebra K a b),
      (∀ z : (QuadraticAlgebra K a b)ˣ, e (QuotientGroup.mk z) = cayley a b z ∧
        (e (QuotientGroup.mk z) : QuadraticAlgebra K a b) =
          (z : QuadraticAlgebra K a b).norm⁻¹ • ((z : QuadraticAlgebra K a b) * z)) ∧
      (∀ w : unitary (QuadraticAlgebra K a b), (w : QuadraticAlgebra K a b) ≠ -1 →
        ∃ u : (QuadraticAlgebra K a b)ˣ, (u : QuadraticAlgebra K a b) = 1 + w ∧
          e.symm w = QuotientGroup.mk u) ∧
      ∃ u : (QuadraticAlgebra K a b)ˣ, (u : QuadraticAlgebra K a b) = ω - star ω ∧
        e.symm (-1) = QuotientGroup.mk u := by
  let e : (QuadraticAlgebra K a b)ˣ ⧸ scalars a b ≃* unitary (QuadraticAlgebra K a b) :=
    (QuotientGroup.quotientMulEquivOfEq (ker_eq_scalars hd).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (cayley_surjective hd))
  have he (z : (QuadraticAlgebra K a b)ˣ) : e (QuotientGroup.mk z) = cayley a b z := rfl
  refine ⟨e, fun z => ⟨he z, ?_⟩, fun w hw => ?_, ?_⟩
  · have hn : (z : QuadraticAlgebra K a b).norm ≠ 0 :=
      isUnit_iff_ne_zero.mp (isUnit_iff_norm_isUnit.mp z.isUnit)
    have hN := algebraMap_norm_eq_mul_star (z : QuadraticAlgebra K a b)
    have hinv : algebraMap K (QuadraticAlgebra K a b) (z : QuadraticAlgebra K a b).norm⁻¹ *
        algebraMap K (QuadraticAlgebra K a b) (z : QuadraticAlgebra K a b).norm = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hn, map_one]
    rw [he, Algebra.smul_def]
    apply z.isUnit.star.mul_right_cancel
    rw [cayley_mul_star]
    linear_combination (-(z : QuadraticAlgebra K a b)) * hinv +
      (algebraMap K (QuadraticAlgebra K a b) (z : QuadraticAlgebra K a b).norm⁻¹ * z) * hN
  · obtain ⟨u, hu⟩ := isUnit_one_add hd w hw
    exact ⟨u, hu, e.symm_apply_eq.mpr ((he u).trans (cayley_one_add w u hu)).symm⟩
  · obtain ⟨u, hu⟩ := different_isUnit (a := a) (b := b) hd
    exact ⟨u, hu, e.symm_apply_eq.mpr ((he u).trans (cayley_different u hu)).symm⟩

end D5.S3.Algebra.QuadraticCayleyTorus
