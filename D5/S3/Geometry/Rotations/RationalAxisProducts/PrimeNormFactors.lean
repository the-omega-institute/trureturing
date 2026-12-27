/- GID: D5/S3/Geometry/Rotations/RationalAxisProducts/PrimeNormFactors
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/RationalAxisProducts/PrimeNormFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A prime divides the norm of an integer quaternion iff some right factor has this norm. -/

/-
admission_basis: escape-witness
prime_dvd_normSq_iff: content.  escape_witness: counting gives a nonzero integer quaternion of
  norm `l`, `2l` or `3l` that is killed modulo `l`, and factors of norm `2` and `3` split off by
  congruences.
Consumers: SinglePrimeWords, MissedRotations, LatticeGraph, VertexCosets.
Direct frozen dependencies: none.
-/

import D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
import Batteries.Tactic.OpenPrivate
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Factors of prime norm

An integer quaternion whose norm is divisible by a prime `ℓ` has a right factor of norm `ℓ` with
integer coordinates.  Reduction modulo `ℓ` turns the quaternion into a singular matrix, and counting
gives a short quaternion killed by it, of norm `ℓ`, `2ℓ` or `3ℓ`.  Factors of norm `2` and `3` can
be split off by explicit congruences.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Rotations.RationalAxisProducts.PrimeNormFactors

open Quaternion
open ProjectiveQuaternions
open private normSq_axisZ from
  D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open private exists_smul_of_dvd two_step from
  D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration

/-- The integer quaternion with the given natural coordinates. -/
private def quatOf {n : ℕ} (x : Fin n × Fin n × Fin n × Fin n) : ℍ[ℤ] :=
  ⟨(x.1 : ℕ), (x.2.1 : ℕ), (x.2.2.1 : ℕ), (x.2.2.2 : ℕ)⟩

private lemma sq_sub_le {m : ℕ} (u v : Fin (m + 1)) :
    (((u : ℕ) : ℤ) - (v : ℕ)) ^ 2 ≤ (m : ℤ) ^ 2 := by
  have hu : ((u : ℕ) : ℤ) ≤ m := by have := u.isLt; omega
  have hv : ((v : ℕ) : ℤ) ≤ m := by have := v.isLt; omega
  have hu0 : (0 : ℤ) ≤ (u : ℕ) := by positivity
  have hv0 : (0 : ℤ) ≤ (v : ℕ) := by positivity
  nlinarith

/-! ### A left factor of norm `3` -/

set_option synthInstance.maxSize 1024 in
private lemma key3 : ∀ a b c d : ZMod 3, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 →
    (a = 0 → b = 0 → c = 0 → d ≠ 0) →
    (a + b + c = 0 ∧ b - a - d = 0 ∧ c + d - a = 0 ∧ d - c + b = 0) ∨
    (a + b - c = 0 ∧ b - a + d = 0 ∧ c + d + a = 0 ∧ d - c - b = 0) ∨
    (a - b + c = 0 ∧ b + a - d = 0 ∧ c - d - a = 0 ∧ d + c + b = 0) ∨
    (a - b - c = 0 ∧ b + a + d = 0 ∧ c - d + a = 0 ∧ d + c - b = 0) := by
  decide

/-- An integer quaternion whose norm is divisible by `3`, and which is not divisible by `3`, has a
left factor of norm `3`. -/
private lemma three_step (z : ℍ[ℤ]) (h : (3 : ℤ) ∣ normSq z)
    (hnz : ¬ ((3 : ℤ) ∣ z.re ∧ (3 : ℤ) ∣ z.imI ∧ (3 : ℤ) ∣ z.imJ ∧ (3 : ℤ) ∣ z.imK)) :
    ∃ w : ℍ[ℤ], normSq w = 3 ∧ ∃ y : ℍ[ℤ], star w * z = (3 : ℤ) • y := by
  have hz : (z.re : ZMod 3) ^ 2 + (z.imI : ZMod 3) ^ 2 + (z.imJ : ZMod 3) ^ 2 +
      (z.imK : ZMod 3) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
    rw [normSq_def'] at this; push_cast at this; exact this
  have dv : ∀ x : ℤ, (x : ZMod 3) = 0 → (3 : ℤ) ∣ x :=
    fun x hx => (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx
  have hne : (z.re : ZMod 3) = 0 → (z.imI : ZMod 3) = 0 → (z.imJ : ZMod 3) = 0 →
      (z.imK : ZMod 3) ≠ 0 := fun h0 h1 h2 h3 => hnz ⟨dv _ h0, dv _ h1, dv _ h2, dv _ h3⟩
  have hπ : ∀ σ τ : ℤ, σ ^ 2 = 1 → τ ^ 2 = 1 → normSq (⟨1, σ, τ, 0⟩ : ℍ[ℤ]) = 3 :=
    fun σ τ hσ hτ => by rw [normSq_def']; dsimp only; rw [hσ, hτ]; norm_num
  have hprod : ∀ σ τ : ℤ, star (⟨1, σ, τ, 0⟩ : ℍ[ℤ]) * z =
      ⟨z.re + σ * z.imI + τ * z.imJ, z.imI - σ * z.re - τ * z.imK,
        z.imJ + σ * z.imK - τ * z.re, z.imK - σ * z.imJ + τ * z.imI⟩ := fun σ τ => by
    ext <;> simp <;> ring
  rcases key3 _ _ _ _ hz hne with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3⟩
  · refine ⟨⟨1, 1, 1, 0⟩, hπ 1 1 (by norm_num) (by norm_num), ?_⟩
    rw [hprod]
    exact exists_smul_of_dvd (dv _ (by push_cast; linear_combination h0))
      (dv _ (by push_cast; linear_combination h1)) (dv _ (by push_cast; linear_combination h2))
      (dv _ (by push_cast; linear_combination h3))
  · refine ⟨⟨1, 1, -1, 0⟩, hπ 1 (-1) (by norm_num) (by norm_num), ?_⟩
    rw [hprod]
    exact exists_smul_of_dvd (dv _ (by push_cast; linear_combination h0))
      (dv _ (by push_cast; linear_combination h1)) (dv _ (by push_cast; linear_combination h2))
      (dv _ (by push_cast; linear_combination h3))
  · refine ⟨⟨1, -1, 1, 0⟩, hπ (-1) 1 (by norm_num) (by norm_num), ?_⟩
    rw [hprod]
    exact exists_smul_of_dvd (dv _ (by push_cast; linear_combination h0))
      (dv _ (by push_cast; linear_combination h1)) (dv _ (by push_cast; linear_combination h2))
      (dv _ (by push_cast; linear_combination h3))
  · refine ⟨⟨1, -1, -1, 0⟩, hπ (-1) (-1) (by norm_num) (by norm_num), ?_⟩
    rw [hprod]
    exact exists_smul_of_dvd (dv _ (by push_cast; linear_combination h0))
      (dv _ (by push_cast; linear_combination h1)) (dv _ (by push_cast; linear_combination h2))
      (dv _ (by push_cast; linear_combination h3))

/-! ### Reduction modulo an odd prime -/

section RightFactor

variable {ℓ : ℕ}

/-- For `a² + b² = -1` in `𝔽_ℓ` the assignments `i ↦ [[0, -1], [1, 0]]` and `j ↦ [[a, b], [b, -a]]`
define a reduction of the integer quaternions to two-by-two matrices over `𝔽_ℓ`; these are its four
entries. -/
private def t11 (a b : ZMod ℓ) (q : ℍ[ℤ]) : ZMod ℓ := (q.re : ZMod ℓ) + a * q.imJ - b * q.imK
private def t12 (a b : ZMod ℓ) (q : ℍ[ℤ]) : ZMod ℓ := -(q.imI : ZMod ℓ) + b * q.imJ + a * q.imK
private def t21 (a b : ZMod ℓ) (q : ℍ[ℤ]) : ZMod ℓ := (q.imI : ZMod ℓ) + b * q.imJ + a * q.imK
private def t22 (a b : ZMod ℓ) (q : ℍ[ℤ]) : ZMod ℓ := (q.re : ZMod ℓ) - a * q.imJ + b * q.imK

private lemma t11_mul {a b : ZMod ℓ} (hab : a ^ 2 + b ^ 2 = -1) (x y : ℍ[ℤ]) :
    t11 a b (x * y) = t11 a b x * t11 a b y + t12 a b x * t21 a b y := by
  simp only [t11, t12, t21, re_mul, imJ_mul, imK_mul]; push_cast
  linear_combination (-((x.imJ : ZMod ℓ) * y.imJ) - (x.imK : ZMod ℓ) * y.imK) * hab

private lemma t12_mul {a b : ZMod ℓ} (hab : a ^ 2 + b ^ 2 = -1) (x y : ℍ[ℤ]) :
    t12 a b (x * y) = t11 a b x * t12 a b y + t12 a b x * t22 a b y := by
  simp only [t11, t12, t22, imI_mul, imJ_mul, imK_mul]; push_cast
  linear_combination (-((x.imJ : ZMod ℓ) * y.imK) + (x.imK : ZMod ℓ) * y.imJ) * hab

private lemma t21_mul {a b : ZMod ℓ} (hab : a ^ 2 + b ^ 2 = -1) (x y : ℍ[ℤ]) :
    t21 a b (x * y) = t21 a b x * t11 a b y + t22 a b x * t21 a b y := by
  simp only [t11, t21, t22, imI_mul, imJ_mul, imK_mul]; push_cast
  linear_combination ((x.imJ : ZMod ℓ) * y.imK - (x.imK : ZMod ℓ) * y.imJ) * hab

private lemma t22_mul {a b : ZMod ℓ} (hab : a ^ 2 + b ^ 2 = -1) (x y : ℍ[ℤ]) :
    t22 a b (x * y) = t21 a b x * t12 a b y + t22 a b x * t22 a b y := by
  simp only [t12, t21, t22, re_mul, imJ_mul, imK_mul]; push_cast
  linear_combination (-((x.imJ : ZMod ℓ) * y.imJ) - (x.imK : ZMod ℓ) * y.imK) * hab

private lemma t_det {a b : ZMod ℓ} (hab : a ^ 2 + b ^ 2 = -1) (q : ℍ[ℤ]) :
    t11 a b q * t22 a b q - t12 a b q * t21 a b q = ((normSq q : ℤ) : ZMod ℓ) := by
  simp only [t11, t12, t21, t22, normSq_def']; push_cast
  linear_combination (-((q.imJ : ZMod ℓ) ^ 2 + (q.imK : ZMod ℓ) ^ 2)) * hab

private lemma two_ne_zero_of_ne_two [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) : (2 : ZMod ℓ) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hℓ2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

private lemma exists_eq_smul_of_t_eq_zero [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {a b : ZMod ℓ}
    (hab : a ^ 2 + b ^ 2 = -1) {q : ℍ[ℤ]} (h11 : t11 a b q = 0) (h12 : t12 a b q = 0)
    (h21 : t21 a b q = 0) (h22 : t22 a b q = 0) : ∃ y : ℍ[ℤ], q = (ℓ : ℤ) • y := by
  have h2 := two_ne_zero_of_ne_two hℓ2
  simp only [t11, t12, t21, t22] at h11 h12 h21 h22
  have dv : ∀ x : ℤ, 2 * (x : ZMod ℓ) = 0 → (ℓ : ℤ) ∣ x :=
    fun x hx => (ZMod.intCast_zmod_eq_zero_iff_dvd x ℓ).mp ((mul_eq_zero.mp hx).resolve_left h2)
  exact exists_smul_of_dvd (dv _ (by linear_combination h11 + h22))
    (dv _ (by linear_combination h21 - h12))
    (dv _ (by linear_combination (-a) * h11 + a * h22 - b * h12 - b * h21 +
      2 * (q.imJ : ZMod ℓ) * hab))
    (dv _ (by linear_combination b * h11 - b * h22 - a * h12 - a * h21 +
      2 * (q.imK : ZMod ℓ) * hab))

/-- Pigeonhole: a nonzero integer quaternion of norm `< 4ℓ` in the kernel of an additive map
`ℍ(ℤ) → 𝔽_ℓ²`. -/
private lemma exists_small_ker (hℓ : ℓ.Prime) (f : ℍ[ℤ] →+ ZMod ℓ × ZMod ℓ) :
    ∃ u : ℍ[ℤ], u ≠ 0 ∧ normSq u < 4 * (ℓ : ℤ) ∧ f u = 0 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, m ^ 2 < ℓ ∧ ℓ < (m + 1) ^ 2 := by
    refine ⟨Nat.sqrt ℓ, ?_, Nat.lt_succ_sqrt' ℓ⟩
    rcases (Nat.sqrt_le' ℓ).lt_or_eq with h | h
    · exact h
    · exfalso
      have hd : Nat.sqrt ℓ ∣ ℓ := ⟨Nat.sqrt ℓ, by rw [← sq]; exact h.symm⟩
      rcases hℓ.eq_one_or_self_of_dvd _ hd with h1 | h1
      · rw [h1] at h; exact hℓ.one_lt.ne (by simpa using h)
      · rw [h1] at h
        have := hℓ.one_lt
        nlinarith
  have hcard : Fintype.card (ZMod ℓ × ZMod ℓ) <
      Fintype.card (Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    calc ℓ * ℓ < (m + 1) ^ 2 * (m + 1) ^ 2 := Nat.mul_lt_mul'' hm2 hm2
      _ = (m + 1) * ((m + 1) * ((m + 1) * (m + 1))) := by ring
  obtain ⟨x, x', hne, hfx⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1) => f (quatOf x)) hcard
  refine ⟨quatOf x - quatOf x', ?_, ?_, ?_⟩
  · rw [sub_ne_zero]
    intro h
    apply hne
    have h0 := congrArg QuaternionAlgebra.re h
    have h1 := congrArg QuaternionAlgebra.imI h
    have h2 := congrArg QuaternionAlgebra.imJ h
    have h3 := congrArg QuaternionAlgebra.imK h
    simp only [quatOf, Nat.cast_inj] at h0 h1 h2 h3
    exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))
  · rw [normSq_def']
    simp only [quatOf, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub]
    have := sq_sub_le x.1 x'.1
    have := sq_sub_le x.2.1 x'.2.1
    have := sq_sub_le x.2.2.1 x'.2.2.1
    have := sq_sub_le x.2.2.2 x'.2.2.2
    have hm' : (m : ℤ) ^ 2 < ℓ := by exact_mod_cast hm1
    linarith
  · rw [map_sub]; exact sub_eq_zero.mpr hfx

/-- The row `(r₁, r₂)` of a matrix applied to `ρ_ℓ(u)`. -/
private def rowMap (a b r1 r2 : ZMod ℓ) : ℍ[ℤ] →+ ZMod ℓ × ZMod ℓ where
  toFun u := (r1 * t11 a b u + r2 * t21 a b u, r1 * t12 a b u + r2 * t22 a b u)
  map_zero' := by simp [t11, t12, t21, t22]
  map_add' u v := by ext <;> simp [t11, t12, t21, t22] <;> ring

private lemma row_kill {F : Type*} [Field F] {m11 m12 m21 m22 c1 c2 : F}
    (hdet : m11 * m22 - m12 * m21 = 0) (h1 : m11 * c1 + m12 * c2 = 0) (hne : m11 ≠ 0 ∨ m12 ≠ 0) :
    m21 * c1 + m22 * c2 = 0 := by
  have e1 : (m21 * c1 + m22 * c2) * m11 = 0 := by linear_combination c2 * hdet + m21 * h1
  have e2 : (m21 * c1 + m22 * c2) * m12 = 0 := by linear_combination (-c1) * hdet + m22 * h1
  rcases hne with h | h
  · exact (mul_eq_zero.mp e1).resolve_right h
  · exact (mul_eq_zero.mp e2).resolve_right h

/-- If `ρ_ℓ(z)` is singular, some nonzero `u` of norm `< 4ℓ` has `ρ_ℓ(z u) = 0`. -/
private lemma exists_small_annihilator [Fact ℓ.Prime] {a b : ZMod ℓ} (hab : a ^ 2 + b ^ 2 = -1)
    {z : ℍ[ℤ]} (hdet : t11 a b z * t22 a b z - t12 a b z * t21 a b z = 0) :
    ∃ u : ℍ[ℤ], u ≠ 0 ∧ normSq u < 4 * (ℓ : ℤ) ∧ t11 a b (z * u) = 0 ∧ t12 a b (z * u) = 0 ∧
      t21 a b (z * u) = 0 ∧ t22 a b (z * u) = 0 := by
  have hp : ℓ.Prime := Fact.out
  by_cases h1 : t11 a b z ≠ 0 ∨ t12 a b z ≠ 0
  · obtain ⟨u, hu0, hlt, hf⟩ := exists_small_ker hp (rowMap a b (t11 a b z) (t12 a b z))
    have e1 : t11 a b z * t11 a b u + t12 a b z * t21 a b u = 0 := congrArg Prod.fst hf
    have e2 : t11 a b z * t12 a b u + t12 a b z * t22 a b u = 0 := congrArg Prod.snd hf
    refine ⟨u, hu0, hlt, ?_, ?_, ?_, ?_⟩
    · rw [t11_mul hab]; exact e1
    · rw [t12_mul hab]; exact e2
    · rw [t21_mul hab]; exact row_kill hdet e1 h1
    · rw [t22_mul hab]; exact row_kill hdet e2 h1
  · push Not at h1
    have h1' : t11 a b z = 0 ∧ t12 a b z = 0 := h1
    obtain ⟨u, hu0, hlt, hf⟩ := exists_small_ker hp (rowMap a b (t21 a b z) (t22 a b z))
    have e1 : t21 a b z * t11 a b u + t22 a b z * t21 a b u = 0 := congrArg Prod.fst hf
    have e2 : t21 a b z * t12 a b u + t22 a b z * t22 a b u = 0 := congrArg Prod.snd hf
    refine ⟨u, hu0, hlt, ?_, ?_, ?_, ?_⟩
    · rw [t11_mul hab, h1'.1, h1'.2]; ring
    · rw [t12_mul hab, h1'.1, h1'.2]; ring
    · rw [t21_mul hab]; exact e1
    · rw [t22_mul hab]; exact e2

private lemma smul_cancel {n : ℤ} (hn : n ≠ 0) {x y : ℍ[ℤ]} (h : n • x = n • y) : x = y := by
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [re_smul, imI_smul, imJ_smul, imK_smul, smul_eq_mul] at h0 h1 h2 h3
  ext
  · exact mul_left_cancel₀ hn h0
  · exact mul_left_cancel₀ hn h1
  · exact mul_left_cancel₀ hn h2
  · exact mul_left_cancel₀ hn h3

/-- `u h = n s` with `N(h) = n ≠ 0` gives `u = s h̄`. -/
private lemma eq_mul_star_of_mul_eq {u h s : ℍ[ℤ]} {n : ℤ} (hn : n ≠ 0) (hN : normSq h = n)
    (e : u * h = n • s) : u = s * star h := by
  apply smul_cancel hn
  calc n • u = u * (h * star h) := by rw [self_mul_star, hN, mul_coe_eq_smul]
    _ = n • (s * star h) := by rw [← mul_assoc, e, smul_mul_assoc]

/-- From `w̄ ū = n y` to `u w = n ȳ`. -/
private lemma mul_eq_of_star {u w y : ℍ[ℤ]} {n : ℤ} (e : star w * star u = n • y) :
    u * w = n • star y := by
  have := congrArg star e
  rw [star_mul, star_star, star_star] at this
  rw [this]
  ext <;> simp <;> ring

/-- `z (v h) ≡ 0 (mod ℓ)` and `ℓ ∤ N(h)` give `z v ≡ 0 (mod ℓ)`. -/
private lemma cancel_right_factor [Fact ℓ.Prime] {z v h t : ℍ[ℤ]}
    (e : z * (v * h) = (ℓ : ℤ) • t) (hh : ¬ (ℓ : ℤ) ∣ normSq h) :
    ∃ t' : ℍ[ℤ], z * v = (ℓ : ℤ) • t' := by
  have hpZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have key : normSq h • (z * v) = (ℓ : ℤ) • (t * star h) := by
    calc normSq h • (z * v) = z * (v * (h * star h)) := by
          rw [self_mul_star, mul_coe_eq_smul, mul_smul_comm]
      _ = (ℓ : ℤ) • (t * star h) := by rw [← mul_assoc v, ← mul_assoc, e, smul_mul_assoc]
  have dv : ∀ x y : ℤ, normSq h * x = ℓ * y → (ℓ : ℤ) ∣ x := fun x y hxy =>
    (hpZ.dvd_or_dvd ⟨y, hxy⟩).resolve_left hh
  have h0 := congrArg QuaternionAlgebra.re key
  have h1 := congrArg QuaternionAlgebra.imI key
  have h2 := congrArg QuaternionAlgebra.imJ key
  have h3 := congrArg QuaternionAlgebra.imK key
  simp only [re_smul, imI_smul, imJ_smul, imK_smul, smul_eq_mul] at h0 h1 h2 h3
  exact exists_smul_of_dvd (dv _ _ h0) (dv _ _ h1) (dv _ _ h2) (dv _ _ h3)

private lemma not_dvd_coords_star {ℓ : ℤ} {z : ℍ[ℤ]}
    (hz : ¬ (ℓ ∣ z.re ∧ ℓ ∣ z.imI ∧ ℓ ∣ z.imJ ∧ ℓ ∣ z.imK)) :
    ¬ (ℓ ∣ (star z).re ∧ ℓ ∣ (star z).imI ∧ ℓ ∣ (star z).imJ ∧ ℓ ∣ (star z).imK) := by
  simpa only [re_star, imI_star, imJ_star, imK_star, dvd_neg] using hz

/-- Let `ℓ` be an odd prime and `z` an integer quaternion, not divisible by `ℓ`, with `ℓ ∣ N(z)`.
Then `z = y π` for integer quaternions `y, π` with `N(π) = ℓ`. -/
private lemma right_factor [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {z : ℍ[ℤ]} (hN : (ℓ : ℤ) ∣ normSq z)
    (hz : ¬ ((ℓ : ℤ) ∣ z.re ∧ (ℓ : ℤ) ∣ z.imI ∧ (ℓ : ℤ) ∣ z.imJ ∧ (ℓ : ℤ) ∣ z.imK)) :
    ∃ y π : ℍ[ℤ], normSq π = ℓ ∧ z = y * π := by
  have hℓ : ℓ.Prime := Fact.out
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  -- a right factor of norm `ℓ` from `z v ≡ 0 (mod ℓ)`, `N(v) = ℓ`
  have finish : ∀ v t : ℍ[ℤ], normSq v = ℓ → z * v = (ℓ : ℤ) • t →
      ∃ y π : ℍ[ℤ], normSq π = ℓ ∧ z = y * π := fun v t hv e =>
    ⟨t, star v, by rw [normSq_star, hv], eq_mul_star_of_mul_eq hℓ0 hv e⟩
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have h2l : ¬ (ℓ : ℤ) ∣ 2 := fun h => by have := Int.le_of_dvd (by norm_num) h; omega
  by_cases h3 : ℓ = 3
  · subst h3
    push_cast at hN hz
    obtain ⟨w, hw, y, hwy⟩ := three_step (star z) (by rw [normSq_star]; exact hN)
      (not_dvd_coords_star hz)
    have e : z * w = (3 : ℤ) • star y := mul_eq_of_star hwy
    exact ⟨star y, star w, by rw [normSq_star, hw]; norm_num,
      eq_mul_star_of_mul_eq (by norm_num) hw e⟩
  have h3l : ¬ (ℓ : ℤ) ∣ 3 := fun h => by
    have := Int.le_of_dvd (by norm_num) h
    have h3' : ℓ ≤ 3 := by omega
    exact h3 (by omega)
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq ℓ (-1)
  have hdet : t11 a b z * t22 a b z - t12 a b z * t21 a b z = 0 := by
    rw [t_det hab]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hN
  obtain ⟨u, hu0, hlt, e11, e12, e21, e22⟩ := exists_small_annihilator hab hdet
  obtain ⟨t, ht⟩ := exists_eq_smul_of_t_eq_zero hℓ2 hab e11 e12 e21 e22
  -- `ℓ ∣ N(u)`
  have hℓu : (ℓ : ℤ) ∣ normSq u := by
    by_contra hnd
    obtain ⟨t', ht'⟩ := cancel_right_factor (z := z) (v := 1) (h := u) (t := t)
      (by rw [one_mul]; exact ht) hnd
    rw [mul_one] at ht'
    exact hz (by rw [ht']; simp)
  have hpos : 0 < normSq u := lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.mpr hu0))
  obtain ⟨j, hj⟩ := hℓu
  have hℓpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
  have hj0 : 0 < j := by
    rcases lt_or_ge 0 j with h | h
    · exact h
    · nlinarith
  have hj4 : j < 4 := by
    rcases lt_or_ge j 4 with h | h
    · exact h
    · nlinarith
  interval_cases j
  · exact finish u t (by rw [hj, mul_one]) ht
  · -- `N(u) = 2ℓ`: split off a right factor of norm `2`
    obtain ⟨e, w, hw⟩ := two_step (star u) (by rw [normSq_star, hj]; exact ⟨ℓ, by ring⟩)
    have e1 : u * star (axisZ e 1 (-1)) = (2 : ℤ) • star w :=
      mul_eq_of_star (by rw [star_star]; exact hw)
    have hh : normSq (star (axisZ e 1 (-1))) = 2 := by rw [normSq_star, normSq_axisZ]; norm_num
    have hu : u = star w * axisZ e 1 (-1) := by
      have := eq_mul_star_of_mul_eq (by norm_num) hh e1
      rwa [star_star] at this
    have hv : normSq (star w) = ℓ := by
      have h2 := congrArg normSq hu
      rw [map_mul, normSq_axisZ, hj] at h2
      norm_num at h2
      rw [normSq_star]
      linarith
    have hn2 : ¬ (ℓ : ℤ) ∣ normSq (axisZ e 1 (-1)) := by
      rw [normSq_axisZ, show (1 : ℤ) ^ 2 + (-1) ^ 2 = 2 by norm_num]; exact h2l
    obtain ⟨t', ht'⟩ := cancel_right_factor (z := z) (v := star w) (h := axisZ e 1 (-1)) (t := t)
      (by rw [← hu]; exact ht) hn2
    exact finish _ t' hv ht'
  · -- `N(u) = 3ℓ`: split off a right factor of norm `3`
    have hnz : ¬ ((3 : ℤ) ∣ (star u).re ∧ (3 : ℤ) ∣ (star u).imI ∧ (3 : ℤ) ∣ (star u).imJ ∧
        (3 : ℤ) ∣ (star u).imK) := by
      rintro ⟨d0, d1, d2, d3⟩
      obtain ⟨w, hw⟩ := exists_smul_of_dvd d0 d1 d2 d3
      have e := congrArg normSq hw
      rw [normSq_star, normSq_smul, hj] at e
      have h3d : ((3 : ℕ) : ℤ) ∣ (ℓ : ℤ) := ⟨normSq w, by push_cast; linarith⟩
      exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hℓ).mp
        (Int.natCast_dvd_natCast.mp h3d)).symm
    obtain ⟨w3, hw3, y, hwy⟩ := three_step (star u) (by rw [normSq_star, hj]; exact ⟨ℓ, by ring⟩)
      hnz
    have e1 : u * w3 = (3 : ℤ) • star y := mul_eq_of_star hwy
    have hu : u = star y * star w3 := eq_mul_star_of_mul_eq (by norm_num) hw3 e1
    have hv : normSq (star y) = ℓ := by
      have h2 := congrArg normSq hu
      rw [map_mul, hj, show normSq (star w3) = 3 by rw [normSq_star, hw3]] at h2
      linarith
    have hn3 : ¬ (ℓ : ℤ) ∣ normSq (star w3) := by rw [normSq_star, hw3]; exact h3l
    obtain ⟨t', ht'⟩ := cancel_right_factor (z := z) (v := star y) (h := star w3) (t := t)
      (by rw [← hu]; exact ht) hn3
    exact finish _ t' hv ht'

end RightFactor

/-- **Prime factors of the norm are norms of factors.**  Let `z` be an integer quaternion and `ℓ` a
prime.  Then `ℓ` divides the norm of `z` if and only if `z = y π` for integer quaternions `y` and
`π` with `N(π) = ℓ`. -/
theorem prime_dvd_normSq_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (z : ℍ[ℤ]) :
    (ℓ : ℤ) ∣ normSq z ↔ ∃ y π : ℍ[ℤ], normSq π = ℓ ∧ z = y * π := by
  constructor
  · intro hN
    have := Fact.mk hℓ
    by_cases hz : (ℓ : ℤ) ∣ z.re ∧ (ℓ : ℤ) ∣ z.imI ∧ (ℓ : ℤ) ∣ z.imJ ∧ (ℓ : ℤ) ∣ z.imK
    · obtain ⟨w, hw⟩ := exists_smul_of_dvd hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
      obtain ⟨a, b, c, d, h4⟩ := Nat.sum_four_squares ℓ
      have hπ : normSq (⟨a, b, c, d⟩ : ℍ[ℤ]) = ℓ := by
        rw [normSq_def']; dsimp only; exact_mod_cast h4
      refine ⟨w * star ⟨a, b, c, d⟩, ⟨a, b, c, d⟩, hπ, ?_⟩
      rw [mul_assoc, star_mul_self, hπ, mul_coe_eq_smul, hw]
    · by_cases h2 : ℓ = 2
      · subst h2
        obtain ⟨e, w, hw⟩ := two_step (star z) (by rw [normSq_star]; exact_mod_cast hN)
        have h1 : z * star (axisZ e 1 (-1)) = (2 : ℤ) • star w :=
          mul_eq_of_star (by rw [star_star]; exact hw)
        have hn : normSq (star (axisZ e 1 (-1))) = 2 := by
          rw [normSq_star, normSq_axisZ]; norm_num
        refine ⟨star w, axisZ e 1 (-1), by rw [normSq_axisZ]; norm_num, ?_⟩
        have := eq_mul_star_of_mul_eq (by norm_num) hn h1
        rwa [star_star] at this
      · exact right_factor h2 hN hz
  · rintro ⟨y, π, hπ, rfl⟩
    rw [map_mul, hπ]; exact dvd_mul_left _ _

end D5.S3.Geometry.Rotations.RationalAxisProducts.PrimeNormFactors
