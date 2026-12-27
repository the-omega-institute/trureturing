/- GID: D5/S3/Geometry/Rotations/RationalAxisProducts/MissedRotations
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/RationalAxisProducts/MissedRotations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Axis rotations with denominators powers of a prime p suffice only for p = 2 and p = 5. -/

/-
admission_basis: escape-witness
primeAxisGroup_dichotomy: content.  escape_witness: a quaternion of norm below `4p` that kills the
  vector `(1, 2)` modulo `p`; for `p` other than `5` this vector is not an eigenvector of any of
  the six axis quaternions of norm `p`.
diagonal_not_mem_primeAxisGroup: content.  escape_witness: an axis factor of norm `p` of
  `a + b (i + j + k)` forces `p` to divide `2 b s` with `p = s ^ 2 + t ^ 2`, hence `b` and `a`.
denominator_thirteen_detour: content.  escape_witness: `(1 - 2i)(3 + 2j)(1 - 2k) = -5 (1 + 2i + 2j
  + 2k)`, and the rotation of `1 + 2i + 2j + 2k` is a rotation about the diagonal.  This example
  shows that a missed rotation can be a product of axis rotations with another denominator.
Direct frozen dependencies: none.
-/

import D5.S3.Geometry.Rotations.RationalAxisProducts.SmallGaussianIntegers
import D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
import D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
import D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators
import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisRotations
import D5.S3.Geometry.Rotations.RationalAxisProducts.PrimeNormFactors
import D5.S3.Geometry.Rotations.RationalAxisProducts.SinglePrimeWords
import Batteries.Tactic.OpenPrivate
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
# Which primes suffice alone

Fix a prime `p`.  The integer rotations and the rotations about the coordinate axes with
denominators powers of `p` generate all rotations with such denominators when `p` is `2` or `5`.
For every other `p ≡ 1 (mod 4)` a counting argument produces a quaternion of norm `p` or `2p`
without an axis factor of norm `p`, and its rotation is missed.  For `p ≡ 3 (mod 4)` no rotation
with denominator `p` is reached at all.  A rotation about the diagonal `(1, 1, 1)` with a prime
denominator `p` is missed for every `p`.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Rotations.RationalAxisProducts.MissedRotations

open Quaternion Matrix
open ProjectiveQuaternions RotationIsomorphism Denominators AxisRotations SinglePrimeWords
  PrimeNormFactors
open private two_ne_zero_zmod from
  D5.S3.Geometry.Rotations.RationalAxisProducts.SmallGaussianIntegers
open private toQ_eq_zero cls_mul cls_smul primitive_iff primitive_ne_zero normSq_axisZ cls_axisZ_mem
   exists_rep from
  D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open private exists_smul_of_dvd r11 r12 r21 r22 r11_mul r12_mul r21_mul r22_mul r_det
   exists_eq_smul_of_r_eq_zero from
  D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
open private rotPoly rotMat rotOf_eq rot_cls rot_surjective from
  D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
open private prime_dvd_lcd_odd from
  D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators
open private rot_mem_axisRot_iff from
  D5.S3.Geometry.Rotations.RationalAxisProducts.AxisRotations
open private three_step exists_small_ker from
  D5.S3.Geometry.Rotations.RationalAxisProducts.PrimeNormFactors
open private not_dvd_left_of_sq_add_sq intCast_sq_add_sq coe_mul_eq_zero letter red red_mul
   red_intCast red_smul mod_four_of_mem not_mem_primeAxisGroup from
  D5.S3.Geometry.Rotations.RationalAxisProducts.SinglePrimeWords

/-! ### A quaternion of norm `p` or `2p` off the six axis lines -/

section OffAxis

variable {p : ℕ}

private lemma kill_two {F : Type*} [Field F] {m11 m12 m21 m22 α β : F}
    (h1 : m11 + 2 * m12 = 0) (h2 : m21 + 2 * m22 = 0) (h3 : m11 * α + m12 * β = 0)
    (h4 : m21 * α + m22 * β = 0) (hne : β - 2 * α ≠ 0) :
    m11 = 0 ∧ m12 = 0 ∧ m21 = 0 ∧ m22 = 0 := by
  have e12 : m12 * (β - 2 * α) = 0 := by linear_combination h3 - α * h1
  have e22 : m22 * (β - 2 * α) = 0 := by linear_combination h4 - α * h2
  have h12 := (mul_eq_zero.mp e12).resolve_right hne
  have h22 := (mul_eq_zero.mp e22).resolve_right hne
  exact ⟨by linear_combination h1 - 2 * h12, h12, by linear_combination h2 - 2 * h22, h22⟩

private lemma prod_cols {lam : ZMod p} (hlam : lam ^ 2 = -1) {z ℓ : ℍ[ℤ]}
    (hk : red p z * red p ℓ = 0) :
    (r11 lam z * r11 lam ℓ + r12 lam z * r21 lam ℓ = 0 ∧
      r21 lam z * r11 lam ℓ + r22 lam z * r21 lam ℓ = 0) ∧
    (r11 lam z * r12 lam ℓ + r12 lam z * r22 lam ℓ = 0 ∧
      r21 lam z * r12 lam ℓ + r22 lam z * r22 lam ℓ = 0) := by
  rw [← red_mul] at hk
  have c0 : (((z * ℓ).re : ℤ) : ZMod p) = 0 := congrArg QuaternionAlgebra.re hk
  have c1 : (((z * ℓ).imI : ℤ) : ZMod p) = 0 := congrArg QuaternionAlgebra.imI hk
  have c2 : (((z * ℓ).imJ : ℤ) : ZMod p) = 0 := congrArg QuaternionAlgebra.imJ hk
  have c3 : (((z * ℓ).imK : ℤ) : ZMod p) = 0 := congrArg QuaternionAlgebra.imK hk
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← r11_mul hlam, r11, c0, c2]; ring
  · rw [← r21_mul hlam, r21, c1, c3]; ring
  · rw [← r12_mul hlam, r12, c1, c3]; ring
  · rw [← r22_mul hlam, r22, c0, c2]; ring

variable [Fact p.Prime]

private lemma kill0 (hp5 : (5 : ZMod p) ≠ 0) {lam : ZMod p} (hlam : lam ^ 2 = -1) {s τ : ℤ}
    (hs : (s : ZMod p) ≠ 0) (hst : (s : ZMod p) ^ 2 + (τ : ZMod p) ^ 2 = 0) {z : ℍ[ℤ]}
    (h1 : r11 lam z + 2 * r12 lam z = 0) (h2 : r21 lam z + 2 * r22 lam z = 0)
    (hk : red p z * red p (axisZ 0 s τ) = 0) :
    r11 lam z = 0 ∧ r12 lam z = 0 ∧ r21 lam z = 0 ∧ r22 lam z = 0 := by
  obtain ⟨⟨e1, e2⟩, -⟩ := prod_cols hlam hk
  have hα : r11 lam (axisZ 0 s τ) = s := by simp [r11, axisZ]
  have hβ : r21 lam (axisZ 0 s τ) = τ := by simp [r21, axisZ]
  rw [hα, hβ] at e1 e2
  refine kill_two h1 h2 e1 e2 fun h => ?_
  have h5 : (5 : ZMod p) * (s : ZMod p) ^ 2 = 0 := by
    linear_combination hst - ((τ : ZMod p) + 2 * s) * h
  rcases mul_eq_zero.mp h5 with h' | h'
  · exact hp5 h'
  · exact hs ((pow_eq_zero_iff two_ne_zero).mp h')

private lemma kill1 (hp2 : (2 : ZMod p) ≠ 0) {lam : ZMod p} (hlam : lam ^ 2 = -1) {s τ : ℤ}
    (hs : (s : ZMod p) ≠ 0) {z : ℍ[ℤ]}
    (h1 : r11 lam z + 2 * r12 lam z = 0) (h2 : r21 lam z + 2 * r22 lam z = 0)
    (hk : red p z * red p (axisZ 1 s τ) = 0) :
    r11 lam z = 0 ∧ r12 lam z = 0 ∧ r21 lam z = 0 ∧ r22 lam z = 0 := by
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := prod_cols hlam hk
  have ha : r11 lam (axisZ 1 s τ) = s + lam * τ := by simp [r11, axisZ]
  have hb : r21 lam (axisZ 1 s τ) = 0 := by simp [r21, axisZ]
  have hc : r12 lam (axisZ 1 s τ) = 0 := by simp [r12, axisZ]
  have hd : r22 lam (axisZ 1 s τ) = s - lam * τ := by simp [r22, axisZ]
  by_cases hsl : (s : ZMod p) + lam * τ = 0
  · rw [hc, hd] at e3 e4
    refine kill_two h1 h2 e3 e4 fun h => hs ?_
    have h' : (2 : ZMod p) * s = 0 := by linear_combination hsl + h
    exact (mul_eq_zero.mp h').resolve_left hp2
  · rw [ha, hb] at e1 e2
    refine kill_two h1 h2 e1 e2 fun h => hsl ?_
    have h' : (2 : ZMod p) * (s + lam * τ) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h').resolve_left hp2

private lemma kill2 (hp3 : (3 : ZMod p) ≠ 0) {lam : ZMod p} (hlam : lam ^ 2 = -1) {s τ : ℤ}
    (hs : (s : ZMod p) ≠ 0) (hst : (s : ZMod p) ^ 2 + (τ : ZMod p) ^ 2 = 0) {z : ℍ[ℤ]}
    (h1 : r11 lam z + 2 * r12 lam z = 0) (h2 : r21 lam z + 2 * r22 lam z = 0)
    (hk : red p z * red p (axisZ 2 s τ) = 0) :
    r11 lam z = 0 ∧ r12 lam z = 0 ∧ r21 lam z = 0 ∧ r22 lam z = 0 := by
  obtain ⟨⟨e1, e2⟩, -⟩ := prod_cols hlam hk
  have hα : r11 lam (axisZ 2 s τ) = s := by simp [r11, axisZ]
  have hβ : r21 lam (axisZ 2 s τ) = lam * τ := by simp [r21, axisZ]
  rw [hα, hβ] at e1 e2
  refine kill_two h1 h2 e1 e2 fun h => ?_
  have h3 : (3 : ZMod p) * (s : ZMod p) ^ 2 = 0 := by
    linear_combination (-1 : ZMod p) * hst - (lam * τ + 2 * s) * h + (τ : ZMod p) ^ 2 * hlam
  rcases mul_eq_zero.mp h3 with h' | h'
  · exact hp3 h'
  · exact hs ((pow_eq_zero_iff two_ne_zero).mp h')

end OffAxis

section Small

variable {p : ℕ}

private lemma cast_ne_zero_of_lt {p k : ℕ} (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd hk h) (by omega)

/-- A nonzero integer quaternion of norm `< 4p` whose reduction modulo `p` kills the vector
`(1, 2)`. -/
private lemma exists_small (hp : p.Prime) (lam : ZMod p) :
    ∃ z : ℍ[ℤ], z ≠ 0 ∧ normSq z < 4 * (p : ℤ) ∧
      r11 lam z + 2 * r12 lam z = 0 ∧ r21 lam z + 2 * r22 lam z = 0 := by
  let f : ℍ[ℤ] →+ ZMod p × ZMod p :=
    { toFun := fun z => (r11 lam z + 2 * r12 lam z, r21 lam z + 2 * r22 lam z)
      map_zero' := by simp [r11, r12, r21, r22]
      map_add' := fun u v => by ext <;> simp [r11, r12, r21, r22] <;> ring }
  obtain ⟨z, h0, hlt, hf⟩ := exists_small_ker hp f
  exact ⟨z, h0, hlt, congrArg Prod.fst hf, congrArg Prod.snd hf⟩

/-- For a prime `p ≡ 1 (mod 4)` other than `5` and `p = s² + t²`, some integer quaternion of norm
`p` or `2p` is killed modulo `p` by none of the six letters `s ± t e`. -/
private lemma exists_off_axis [Fact p.Prime] (hp4 : p % 4 = 1) (hp5 : p ≠ 5) {s t : ℤ}
    (hst : s ^ 2 + t ^ 2 = p) :
    ∃ y : ℍ[ℤ], (normSq y = p ∨ normSq y = 2 * p) ∧ ∀ u, red p y * red p (letter s t u) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp9 : 5 < p := by have := hp.two_le; omega
  have hp2 := two_ne_zero_zmod (p := p) hp4
  have hp3 : (3 : ZMod p) ≠ 0 := by
    have := cast_ne_zero_of_lt (p := p) (k := 3) (by norm_num) (by omega); exact_mod_cast this
  have hp5' : (5 : ZMod p) ≠ 0 := by
    have := cast_ne_zero_of_lt (p := p) (k := 5) (by norm_num) hp9; exact_mod_cast this
  have hs : (s : ZMod p) ≠ 0 := fun h =>
    not_dvd_left_of_sq_add_sq hp hst ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp h)
  have hst' := intCast_sq_add_sq hst
  obtain ⟨lam, hlam⟩ : ∃ lam : ZMod p, lam ^ 2 = -1 := by
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
    exact ⟨r, by rw [sq]; exact hr.symm⟩
  obtain ⟨z, hz0, hzlt, h1, h2⟩ := exists_small hp lam
  have hdet : r11 lam z * r22 lam z - r12 lam z * r21 lam z = 0 := by
    linear_combination r22 lam z * h1 - r12 lam z * h2
  rw [r_det hlam] at hdet
  have hpN : (p : ℤ) ∣ normSq z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hdet
  have hNpos : 0 < normSq z := lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.mpr hz0))
  -- `ρ_p(z) ≠ 0`
  have hρ : ¬ (r11 lam z = 0 ∧ r12 lam z = 0 ∧ r21 lam z = 0 ∧ r22 lam z = 0) := by
    rintro ⟨a1, a2, a3, a4⟩
    obtain ⟨w, rfl⟩ := exists_eq_smul_of_r_eq_zero hp4 hlam a1 a2 a3 a4
    have hw0 : w ≠ 0 := by rintro rfl; exact hz0 (smul_zero _)
    have hw : 0 < normSq w := lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.mpr hw0))
    have hw1 : (1 : ℤ) ≤ normSq w := by omega
    rw [normSq_smul] at hzlt
    have h5 : (5 : ℤ) < p := by exact_mod_cast hp9
    have hle : (p : ℤ) ^ 2 * 1 ≤ (p : ℤ) ^ 2 * normSq w :=
      mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have h55 : (p : ℤ) * 5 < (p : ℤ) * p := mul_lt_mul_of_pos_left h5 (by positivity)
    nlinarith
  -- no letter kills `z` modulo `p`
  have hkill : ∀ u : Fin 3 × Bool, red p z * red p (letter s t u) ≠ 0 := by
    rintro ⟨e, b⟩ hk
    apply hρ
    have hτ : (s : ZMod p) ^ 2 + (((if b then t else -t : ℤ)) : ZMod p) ^ 2 = 0 := by
      cases b
      · change (s : ZMod p) ^ 2 + ((-t : ℤ) : ZMod p) ^ 2 = 0
        push_cast; linear_combination hst'
      · exact hst'
    fin_cases e
    · exact kill0 hp5' hlam hs hτ h1 h2 hk
    · exact kill1 hp2 hlam hs h1 h2 hk
    · exact kill2 hp3 hlam hs hτ h1 h2 hk
  obtain ⟨j, hj⟩ := hpN
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hj0 : 0 < j := by
    rcases lt_or_ge 0 j with h | h
    · exact h
    · nlinarith
  have hj4 : j < 4 := by
    rcases lt_or_ge j 4 with h | h
    · exact h
    · nlinarith
  interval_cases j
  · exact ⟨z, Or.inl (by rw [hj, mul_one]), hkill⟩
  · exact ⟨z, Or.inr (by rw [hj]; ring), hkill⟩
  · -- norm `3p`: split off a left factor of norm `3`
    have h3N : (3 : ℤ) ∣ normSq z := ⟨p, by rw [hj]; ring⟩
    have hnz : ¬ ((3 : ℤ) ∣ z.re ∧ (3 : ℤ) ∣ z.imI ∧ (3 : ℤ) ∣ z.imJ ∧ (3 : ℤ) ∣ z.imK) := by
      rintro ⟨d0, d1, d2, d3⟩
      obtain ⟨w, hw⟩ := exists_smul_of_dvd d0 d1 d2 d3
      have e := congrArg normSq hw
      rw [normSq_smul, hj] at e
      have h3p : (3 : ℤ) ∣ (p : ℤ) :=
        ⟨normSq w, mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linear_combination e)⟩
      have h3p' : 3 ∣ p := by exact_mod_cast h3p
      rcases hp.eq_one_or_self_of_dvd 3 h3p' with h | h <;> omega
    obtain ⟨w3, hw3, y, hw3y⟩ := three_step z h3N hnz
    refine ⟨y, Or.inl ?_, fun u hu => hkill u ?_⟩
    · have e := congrArg normSq hw3y
      rw [map_mul, normSq_star, hw3, hj, normSq_smul] at e
      exact mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) (by linear_combination -e)
    · have e : Quaternion.coe (3 : ℤ) * z = w3 * ((3 : ℤ) • y) := by
        rw [← hw3y, ← mul_assoc, self_mul_star, hw3]
      have e' := congrArg (red p) e
      rw [red_mul, red_mul, red_intCast, red_smul] at e'
      have h3' : ((3 : ℤ) : ZMod p) ≠ 0 := by exact_mod_cast hp3
      refine coe_mul_eq_zero h3' ?_
      rw [← mul_assoc, e', mul_assoc, smul_mul_assoc, hu, smul_zero, mul_zero]

end Small

private lemma primitive_of_normSq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {q : ℍ[ℤ]}
    (h : normSq q = p ∨ normSq q = 2 * p) : Primitive q := by
  rw [primitive_iff]
  rintro ℓ hℓ ⟨h0, h1, h2, h3⟩
  obtain ⟨w, rfl⟩ := exists_smul_of_dvd h0 h1 h2 h3
  rw [normSq_smul] at h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨c, hc, hcp⟩ : ∃ c : ℕ, (c = 1 ∨ c = 2) ∧ (ℓ : ℤ) ^ 2 * normSq w = c * p := by
    rcases h with h | h
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨2, Or.inr rfl, by simp [h]⟩
  have hNw1 : 1 ≤ normSq w := by
    rcases (normSq_nonneg : (0 : ℤ) ≤ normSq w).lt_or_eq with h' | h'
    · omega
    · exfalso
      rw [← h', mul_zero] at hcp
      rcases hc with rfl | rfl <;> push_cast at hcp <;> omega
  have hdvd : ℓ ∣ c * p := by
    have : (ℓ : ℤ) ∣ ((c * p : ℕ) : ℤ) := ⟨ℓ * normSq w, by push_cast; rw [← hcp]; ring⟩
    exact_mod_cast this
  rcases (Nat.Prime.dvd_mul hℓ).mp hdvd with hd | hd
  · rcases hc with rfl | rfl
    · exact hℓ.one_lt.ne' (Nat.dvd_one.mp hd)
    · have h2' : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hd
      rw [h2'] at hcp
      push_cast at hcp
      have hpw : (p : ℤ) = 2 * normSq w :=
        mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (by linear_combination -hcp)
      have h2p : 2 ∣ p := by
        have h' : (2 : ℤ) ∣ (p : ℤ) := ⟨_, hpw⟩
        exact_mod_cast h'
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
  · have hℓp : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hd
    rw [hℓp] at hcp
    have hc2 : (c : ℤ) ≤ 2 := by rcases hc with rfl | rfl <;> norm_num
    have hp3' : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    have hle : (p : ℤ) ^ 2 * 1 ≤ (p : ℤ) ^ 2 * normSq w :=
      mul_le_mul_of_nonneg_left hNw1 (sq_nonneg _)
    have hle' : (p : ℤ) * c ≤ (p : ℤ) * 2 := mul_le_mul_of_nonneg_left hc2 (by positivity)
    nlinarith

private lemma lcd_eq_of_normSq {q : ℍ[ℤ]} (hq : Primitive q) {n a : ℕ} (hn : n % 2 = 1)
    (ha : a ≤ 1) (h : normSq q = 2 ^ a * n) : lcd (rotOf (toQ q)) = n := by
  obtain ⟨⟨L, hL⟩, k, -, hk⟩ := lcd_rotOf hq
  generalize lcd (rotOf (toQ q)) = X at hL hk ⊢
  rw [h] at hk
  replace hk : 2 ^ a * n = 2 ^ k * X := by exact_mod_cast hk
  rcases k with _ | _ | k
  · interval_cases a <;> simp only [pow_zero, pow_one, one_mul] at hk <;> omega
  · interval_cases a <;> simp only [pow_zero, pow_one, one_mul, zero_add] at hk <;> omega
  · have hk' : 2 ^ a * n = 4 * (2 ^ k * X) := by rw [hk]; ring
    generalize 2 ^ k * X = Y at hk'
    interval_cases a <;> simp only [pow_zero, pow_one, one_mul] at hk' <;> omega

/-- Let `p ≡ 1 (mod 4)` be a prime other than `5` (so `p ≥ 13`). The integer rotations together with
the rotations about the coordinate axes whose least common denominator is a power of `p` do not
generate all rotations whose least common denominator is a power of `p`: some rotation of least
common denominator exactly `p` lies outside `primeAxisGroup p`. -/
private theorem exists_lcd_eq_not_mem_primeAxisGroup {p : ℕ} (hp : p.Prime) (hp4 : p % 4 =
    1) (hp5 : p ≠ 5) :
    ∃ R : SO3, lcd (R : Matrix (Fin 3) (Fin 3) ℚ) = p ∧ R ∉ primeAxisGroup p := by
  have := Fact.mk hp
  obtain ⟨s, t, hst⟩ : ∃ s t : ℤ, s ^ 2 + t ^ 2 = p := by
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    exact ⟨a, b, by exact_mod_cast hab⟩
  obtain ⟨y, hNy, hline⟩ := exists_off_axis hp4 hp5 hst
  have hy : Primitive y := primitive_of_normSq hp (by omega) hNy
  refine ⟨rot (cls y), ?_, ?_⟩
  · rw [rot_cls (primitive_ne_zero hy)]
    rcases hNy with h | h
    · exact lcd_eq_of_normSq hy (a := 0) (by omega) (by norm_num) (by rw [h]; ring)
    · exact lcd_eq_of_normSq hy (a := 1) (by omega) le_rfl (by rw [h]; ring)
  · rcases hNy with h | h
    · refine not_mem_primeAxisGroup hp hp4 hst hy (k := 1) (by rw [h, mul_one]) (fun hd => ?_) hline
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hd)
    · refine not_mem_primeAxisGroup hp hp4 hst hy (k := 2) (by rw [h]; ring) (fun hd => ?_) hline
      have := Int.le_of_dvd two_pos hd
      have := hp.two_le
      omega

/-- If the primes `≡ 1 (mod 4)` up to `X` that may divide a denominator are just `p`, then
`primeAxisGroup p` contains every rotation whose denominator is a power of `p`. -/
private lemma primeAxisGroup_eq {p : ℕ} (X : ℕ)
    (hX : ∀ R : SO3, (∀ l : ℕ, l.Prime → l ∣ lcd R → l % 4 = 1 ∧ l ≤ X) ↔
      ∀ l : ℕ, l.Prime → l ∣ lcd R → l = p) :
    (primeAxisGroup p : Set SO3) = {R : SO3 | ∀ l : ℕ, l.Prime → l ∣ lcd R → l = p} := by
  have hb := closure_axisRot_bounded X (show (0 : Fin 3) ≠ 1 by decide)
  simp only [hX] at hb
  apply Set.Subset.antisymm
  · have hle : primeAxisGroup p ≤ Subgroup.closure {R : SO3 | (R ∈ axisRot 0 ∨ R ∈ axisRot 1) ∧
        ∀ l : ℕ, l.Prime → l ∣ lcd R → l = p} := by
      rw [primeAxisGroup, Subgroup.closure_le, hb]
      rintro R (⟨-, h⟩ | h) l hl hd
      · exact h l hl hd
      · rw [show lcd (R : Matrix (Fin 3) (Fin 3) ℚ) = 1 from h, Nat.dvd_one] at hd
        exact absurd hd hl.one_lt.ne'
    intro R hR
    have := hle hR
    rw [← SetLike.mem_coe, hb] at this
    exact this
  · rw [← hb]
    refine (Subgroup.closure_le _).mpr fun R hR => Subgroup.subset_closure (Or.inl ⟨?_, hR.2⟩)
    exact hR.1.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)

/-- **Only the primes `2` and `5` suffice alone.**  Let `p` be a prime, and consider the group
generated by the integer rotations and the rotations about the coordinate axes whose least common
denominators are powers of `p`.  For `p = 2` and `p = 5` it consists of all rational rotations whose
least common denominator is a power of `p`; for `p = 2` these are the integer rotations, because the
least common denominator is always odd.  For every other prime `p` the group misses a rotation whose
least common denominator is exactly `p`. -/
theorem primeAxisGroup_dichotomy {p : ℕ} (hp : p.Prime) :
    (p = 2 ∨ p = 5 →
      (primeAxisGroup p : Set SO3) = {R : SO3 | ∀ l : ℕ, l.Prime → l ∣ lcd R → l = p}) ∧
      (p ≠ 2 → p ≠ 5 →
        ∃ R : SO3, lcd (R : Matrix (Fin 3) (Fin 3) ℚ) = p ∧ R ∉ primeAxisGroup p) := by
  refine ⟨?_, fun h2 h5 => ?_⟩
  · rintro (rfl | rfl)
    · refine primeAxisGroup_eq 0 fun R =>
        forall_congr' fun l => forall_congr' fun hl => forall_congr' fun hd => ?_
      have := hl.two_le
      have := prime_dvd_lcd_odd hl hd
      omega
    · refine primeAxisGroup_eq 5 fun R =>
        forall_congr' fun l => forall_congr' fun hl => forall_congr' fun _ => ?_
      have := hl.two_le
      omega
  · by_cases h4 : p % 4 = 1
    · exact exists_lcd_eq_not_mem_primeAxisGroup hp h4 h5
    · obtain ⟨-, π, hπ, -⟩ := (prime_dvd_normSq_iff hp 0).mp (by simp)
      have hq : Primitive π := primitive_of_normSq hp h2 (Or.inl hπ)
      have hl : lcd (rot (cls π) : Matrix (Fin 3) (Fin 3) ℚ) = p := by
        rw [rot_cls (primitive_ne_zero hq)]
        exact lcd_eq_of_normSq hq (a := 0) (by have := hp.eq_two_or_odd; omega) (by norm_num)
          (by rw [hπ]; ring)
      exact ⟨_, hl, fun hm => h4 (mod_four_of_mem hp hl hm)⟩

/-! ### Rotations about the diagonal -/

/-- A primitive `a + b (i + j + k)` whose rotation has denominator `p` has no axis factor of norm
`p`. -/
private lemma diagonal_aux {p : ℕ} (hp : p.Prime) {a b : ℤ} (hy : Primitive ⟨a, b, b, b⟩)
    (hlcd : lcd (rot (cls ⟨a, b, b, b⟩) : Matrix (Fin 3) (Fin 3) ℚ) = p) :
    rot (cls ⟨a, b, b, b⟩) ∉ primeAxisGroup p := by
  rw [mem_primeAxisGroup_iff hp hy hlcd]
  rintro ⟨w, e, s, t, hst, hw⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hodd : p % 2 = 1 := prime_dvd_lcd_odd (R := rot (cls ⟨a, b, b, b⟩)) hp (by rw [hlcd])
  have h2 : ¬ (p : ℤ) ∣ 2 := fun h => by
    have h' : p ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos h'
    have := hp.two_le
    omega
  have hm : (⟨a, b, b, b⟩ : ℍ[ℤ]) * star (axisZ e s t) = (p : ℤ) • w := by
    rw [hw, mul_assoc, self_mul_star, normSq_axisZ, hst, mul_coe_eq_smul]
  have d1 := congrArg QuaternionAlgebra.imI hm
  have d2 := congrArg QuaternionAlgebra.imJ hm
  have d3 := congrArg QuaternionAlgebra.imK hm
  have hb : (p : ℤ) ∣ 2 * b * s := by
    fin_cases e <;> simp [axisZ] at d1 d2 d3
    · exact ⟨w.imJ + w.imK, by linear_combination d2 + d3⟩
    · exact ⟨w.imI + w.imK, by linear_combination d1 + d3⟩
    · exact ⟨w.imI + w.imJ, by linear_combination d1 + d2⟩
  have hb' : (p : ℤ) ∣ b := by
    rcases hpZ.dvd_or_dvd hb with h' | h'
    · exact (hpZ.dvd_or_dvd h').resolve_left h2
    · exact absurd h' (not_dvd_left_of_sq_add_sq hp hst)
  have hN : (p : ℤ) ∣ a ^ 2 + 3 * b ^ 2 := by
    have h := congrArg normSq hw
    rw [map_mul, normSq_axisZ, hst, normSq_def'] at h
    exact ⟨normSq w, by linear_combination h⟩
  have ha : (p : ℤ) ∣ a := hpZ.dvd_of_dvd_pow (n := 2)
    ((dvd_add_left ((hb'.pow two_ne_zero).mul_left 3)).mp hN)
  exact (primitive_iff _).mp hy p hp ⟨ha, hb', hb', hb'⟩

/-- **Rotations about the diagonal are always missed.**  Let `R` be a rational rotation about the
line through `(1, 1, 1)` whose least common denominator is a prime `p`.  Then `R` is not a product
of integer rotations and of rotations about the coordinate axes whose least common denominators are
powers of `p`. -/
theorem diagonal_not_mem_primeAxisGroup {p : ℕ} (hp : p.Prime) {R : SO3}
    (hR : (R : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ 1 = 1)
    (hlcd : lcd (R : Matrix (Fin 3) (Fin 3) ℚ) = p) : R ∉ primeAxisGroup p := by
  obtain ⟨x, rfl⟩ := rot_surjective R
  obtain ⟨q, hq, rfl⟩ := exists_rep x
  have hN : normSq (toQ q) ≠ 0 :=
    normSq_ne_zero.mpr (toQ_eq_zero.not.mpr (primitive_ne_zero hq))
  have h' : rotMat (toQ q) *ᵥ 1 = normSq (toQ q) • (1 : Fin 3 → ℚ) := by
    rw [rot_cls (primitive_ne_zero hq), rotOf_eq, Matrix.smul_mulVec] at hR
    exact (inv_smul_eq_iff₀ hN).mp hR
  have e0 := congrFun h' 0
  have e1 := congrFun h' 1
  have e2 := congrFun h' 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rotMat, rotPoly, normSq_def', toQ]
    at e0 e1 e2
  have hs : ((q.imI : ℚ) - q.imJ) ^ 2 + ((q.imJ : ℚ) - q.imK) ^ 2 + ((q.imK : ℚ) - q.imI) ^ 2 =
      0 := by linear_combination (-1 / 2) * (e0 + e1 + e2)
  have h1 : (q.imI : ℚ) - q.imJ = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (by nlinarith [sq_nonneg ((q.imI : ℚ) - q.imJ), sq_nonneg ((q.imJ : ℚ) - q.imK),
      sq_nonneg ((q.imK : ℚ) - q.imI)])
  have h2 : (q.imJ : ℚ) - q.imK = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    (by nlinarith [sq_nonneg ((q.imI : ℚ) - q.imJ), sq_nonneg ((q.imJ : ℚ) - q.imK),
      sq_nonneg ((q.imK : ℚ) - q.imI)])
  obtain ⟨a, b, c, d⟩ := q
  obtain rfl : b = c := by exact_mod_cast sub_eq_zero.mp h1
  obtain rfl : b = d := by exact_mod_cast sub_eq_zero.mp h2
  exact diagonal_aux hp hq hlcd

/-- **A detour through another denominator.**  The rotation of `1 + 2i + 2j + 2k`, a rotation about
the diagonal `(1, 1, 1)`, has least common denominator `13`.  It is the product of three rotations
about the coordinate axes with least common denominators `5`, `13` and `5`, but it is not a product
of integer rotations and axis rotations whose denominators are powers of `13`. -/
theorem denominator_thirteen_detour :
    rot (cls ⟨1, 2, 2, 2⟩) = rot (cls (axisZ 0 1 (-2))) * rot (cls (axisZ 1 3 2)) *
      rot (cls (axisZ 2 1 (-2))) ∧
    rot (cls (axisZ 0 1 (-2))) ∈ axisRot 0 ∧ rot (cls (axisZ 1 3 2)) ∈ axisRot 1 ∧
    rot (cls (axisZ 2 1 (-2))) ∈ axisRot 2 ∧
    lcd (rot (cls (axisZ 0 1 (-2))) : Matrix (Fin 3) (Fin 3) ℚ) = 5 ∧
    lcd (rot (cls (axisZ 1 3 2)) : Matrix (Fin 3) (Fin 3) ℚ) = 13 ∧
    lcd (rot (cls (axisZ 2 1 (-2))) : Matrix (Fin 3) (Fin 3) ℚ) = 5 ∧
    lcd (rot (cls ⟨1, 2, 2, 2⟩) : Matrix (Fin 3) (Fin 3) ℚ) = 13 ∧
    rot (cls ⟨1, 2, 2, 2⟩) ∉ primeAxisGroup 13 := by
  have hprod : axisZ 0 1 (-2) * axisZ 1 3 2 * axisZ 2 1 (-2) =
    (-5 : ℤ) • (⟨1, 2, 2, 2⟩ : ℍ[ℤ]) := by
    ext <;> simp [axisZ]
  have ne : ∀ {e : Fin 3} {a b : ℤ}, a ≠ 0 → axisZ e a b ≠ 0 := by
    intro e a b ha h; apply ha; have := congrArg QuaternionAlgebra.re h
    fin_cases e <;> simpa [axisZ] using this
  have h1 := ne (e := 0) (a := 1) (b := -2) one_ne_zero
  have h2 := ne (e := 1) (a := 3) (b := 2) three_ne_zero
  have h3 := ne (e := 2) (a := 1) (b := -2) one_ne_zero
  have lcd_eq : ∀ q : ℍ[ℤ], Primitive q → ∀ n : ℕ, normSq q = n → Odd n →
      lcd (rotOf (toQ q)) = n := by
    intro q hq n hn hodd
    obtain ⟨hL, k, -, hk⟩ := lcd_rotOf hq
    rw [hn] at hk
    replace hk : n = 2 ^ k * lcd (rotOf (toQ q)) := by exact_mod_cast hk
    rcases k with _ | k
    · simpa using hk.symm
    · exfalso
      have h2 : 2 ∣ n := ⟨2 ^ k * lcd (rotOf (toQ q)), by rw [hk, pow_succ]; ring⟩
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
  have h13 : lcd (rot (cls ⟨1, 2, 2, 2⟩) : Matrix (Fin 3) (Fin 3) ℚ) = 13 := by
    have h0 : (⟨1, 2, 2, 2⟩ : ℍ[ℤ]) ≠ 0 := by
      intro h; have := congrArg QuaternionAlgebra.re h; simp at this
    rw [rot_cls h0]
    exact lcd_eq _ (by norm_num [Primitive]) 13 (by norm_num [normSq_def']) ⟨6, rfl⟩
  refine ⟨?_, (rot_mem_axisRot_iff _ 0).mpr (cls_axisZ_mem 0 1 (-2)),
    (rot_mem_axisRot_iff _ 1).mpr (cls_axisZ_mem 1 3 2),
    (rot_mem_axisRot_iff _ 2).mpr (cls_axisZ_mem 2 1 (-2)), ?_, ?_, ?_, h13,
    diagonal_aux (by norm_num) (by norm_num [Primitive]) h13⟩
  · rw [← map_mul, ← map_mul, ← cls_mul h1 h2, ← cls_mul (mul_ne_zero h1 h2) h3, hprod,
      cls_smul (show (-5 : ℤ) ≠ 0 by norm_num)]
  · rw [rot_cls h1]
    exact lcd_eq _ (by norm_num [Primitive, axisZ]) 5 (by norm_num [normSq_axisZ]) ⟨2, rfl⟩
  · rw [rot_cls h2]
    exact lcd_eq _ (by norm_num [Primitive, axisZ]) 13 (by norm_num [normSq_axisZ]) ⟨6, rfl⟩
  · rw [rot_cls h3]
    exact lcd_eq _ (by norm_num [Primitive, axisZ]) 5 (by norm_num [normSq_axisZ]) ⟨2, rfl⟩

end D5.S3.Geometry.Rotations.RationalAxisProducts.MissedRotations
