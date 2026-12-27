/- GID: D5/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/RationalAxisProducts/AxisGeneration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A quaternion class is a product of axis rotations iff its norm has no prime 3 mod 4. -/

/-
admission_basis: escape-witness
cls_mem_axisGroup_iff: content.  escape_witness: modulo a prime `p` equal to `1` modulo `4` a
  rotation about one axis whose norm has only smaller prime factors carries the kernel of a
  singular matrix to an eigenvector of an axis quaternion of norm `p`, which then divides out.
Consumers: AxisRotations, GateCosets, LatticeVertices.
Direct frozen dependencies: none.
-/

import D5.S3.Geometry.Rotations.RationalAxisProducts.SmallGaussianIntegers
import D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisSubgroup
import Batteries.Tactic.OpenPrivate
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
# Which rational rotations are products of rotations about the coordinate axes

Let `q` be a primitive integer quaternion.  Modulo a prime `p ≡ 1 (mod 4)` the integer quaternions
become two-by-two matrices, and a quaternion whose norm is divisible by `p` becomes a singular
matrix.  Small Gaussian integers move its kernel to a coordinate direction, where an axis rotation
of norm `p` lowers the power of `p` in the norm.  Induction over the primes gives the generation
theorem together with a bound on the primes that occur in the factors.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration

open Quaternion
open ProjectiveQuaternions
open private admissible admissible_mono mem_admissible_of_prime two_ne_zero_zmod lam_ne_zero
   torus_full from
  D5.S3.Geometry.Rotations.RationalAxisProducts.SmallGaussianIntegers
open private cls_mul cls_smul cls_zero normSq_axisZ cls_axisZ_mem supportedOn supportedOn_mono
   cls_mem_supportedOn cls_mem_supportedOn_iff from
  D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open private axisGroup_le_supportedOn axisGroup_eq_sup_of_two from
  D5.S3.Geometry.Rotations.RationalAxisProducts.AxisSubgroup

/-! ### Axis generators with restricted norms -/

/-- The rotations about the `i`- and `j`-axes whose norm is supported on `T`. -/
private def axisGen (T : Set ℕ) : Set ProjQuat :=
    {x | (x ∈ torus 0 ∨ x ∈ torus 1) ∧ x ∈ supportedOn T}

private lemma axisGen_mono {T T' : Set ℕ} (h : T ⊆ T') : axisGen T ⊆ axisGen T' :=
  fun _ hx => ⟨hx.1, supportedOn_mono h hx.2⟩

private lemma closure_axisGen_le (T : Set ℕ) : Subgroup.closure (axisGen T) ≤ supportedOn T :=
  (Subgroup.closure_le _).mpr fun _ hx => hx.2

private lemma closure_axisGen_le_sup (T : Set ℕ) : Subgroup.closure (axisGen T) ≤
    torus 0 ⊔ torus 1 :=
  (Subgroup.closure_le _).mpr fun _ hx =>
    hx.1.elim (fun h => (le_sup_left : torus 0 ≤ torus 0 ⊔ torus 1) h) (fun h =>
      (le_sup_right : torus 1 ≤ torus 0 ⊔ torus 1) h)

private lemma not_prime_dvd_one {ℓ : ℕ} (hℓ : ℓ.Prime) : ¬ (ℓ : ℤ) ∣ 1 := by
  intro h
  have := Int.eq_one_of_dvd_one (by positivity) h
  exact hℓ.ne_one (by exact_mod_cast this)

private lemma prime_dvd_two {ℓ : ℕ} (hℓ : ℓ.Prime) (h : (ℓ : ℤ) ∣ 2) : ℓ = 2 := by
  have h' : ℓ ∣ 2 := by exact_mod_cast h
  exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h'

private lemma cls_mul_mem {H : Subgroup ProjQuat} {a b : ℍ[ℤ]} (ha : cls a ∈ H) (hb : cls b ∈ H) :
    cls (a * b) ∈ H := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul, cls_zero]; exact H.one_mem
  by_cases hb0 : b = 0
  · rw [hb0, mul_zero, cls_zero]; exact H.one_mem
  rw [cls_mul ha0 hb0]; exact H.mul_mem ha hb

private lemma cls_axisZ_mem_closure {e : Fin 3} (he : e = 0 ∨ e = 1) (a b : ℤ) {T : Set ℕ}
    (h : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ a ^ 2 + b ^ 2 → ℓ ∈ T) :
    cls (axisZ e a b) ∈ Subgroup.closure (axisGen T) := by
  by_cases hz : axisZ e a b = 0
  · rw [hz, cls_zero]; exact Subgroup.one_mem _
  apply Subgroup.subset_closure
  refine ⟨?_, cls_mem_supportedOn hz (by rwa [normSq_axisZ])⟩
  rcases he with rfl | rfl
  · exact Or.inl (cls_axisZ_mem 0 a b)
  · exact Or.inr (cls_axisZ_mem 1 a b)

private lemma cls_axisZ_mem_closure' (e : Fin 3) (a b : ℤ) {T : Set ℕ} (h2 : 2 ∈ T)
    (h : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ a ^ 2 + b ^ 2 → ℓ ∈ T) :
    cls (axisZ e a b) ∈ Subgroup.closure (axisGen T) := by
  fin_cases e
  · exact cls_axisZ_mem_closure (Or.inl rfl) a b h
  · exact cls_axisZ_mem_closure (Or.inr rfl) a b h
  · change cls (axisZ 2 a b) ∈ _
    have hg : cls (axisZ 1 1 1) ∈ Subgroup.closure (axisGen T) :=
      cls_axisZ_mem_closure (Or.inr rfl) 1 1 (fun ℓ hℓ hd => by
        rw [prime_dvd_two hℓ (by simpa using hd)]; exact h2)
    have hy : cls (axisZ 0 a (-b)) ∈ Subgroup.closure (axisGen T) :=
      cls_axisZ_mem_closure (Or.inl rfl) a (-b) (fun ℓ hℓ hd => h ℓ hℓ (by simpa using hd))
    have hconj : axisZ 2 a b * axisZ 1 1 1 = axisZ 1 1 1 * axisZ 0 a (-b) := by
      ext <;> simp [axisZ]
    by_cases hx : axisZ 2 a b = 0
    · rw [hx, cls_zero]; exact Subgroup.one_mem _
    have hg0 : axisZ 1 1 1 ≠ 0 := by
      intro h0; have := congrArg QuaternionAlgebra.re h0; simp [axisZ] at this
    have hy0 : axisZ 0 a (-b) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hconj; exact mul_ne_zero hx hg0 hconj
    have h1 := congrArg cls hconj
    rw [cls_mul hx hg0, cls_mul hg0 hy0] at h1
    have : cls (axisZ 2 a b) = cls (axisZ 1 1 1) * cls (axisZ 0 a (-b)) * (cls (axisZ 1 1 1))⁻¹ :=
      by
      rw [← h1, mul_inv_cancel_right]
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg hy) (Subgroup.inv_mem _ hg)

private lemma two_mem_admissible (X : ℕ) : 2 ∈ admissible X := Or.inl rfl

/-! ### The prime `2` -/

private lemma exists_smul_of_dvd {n : ℤ} {q : ℍ[ℤ]} (h0 : n ∣ q.re) (h1 : n ∣ q.imI) (h2 :
    n ∣ q.imJ)
    (h3 : n ∣ q.imK) : ∃ w : ℍ[ℤ], q = n • w := by
  obtain ⟨a, ha⟩ := h0; obtain ⟨b, hb⟩ := h1; obtain ⟨c, hc⟩ := h2; obtain ⟨d, hd⟩ := h3
  exact ⟨⟨a, b, c, d⟩, by ext <;> simp [ha, hb, hc, hd]⟩

private lemma two_step (z : ℍ[ℤ]) (h : (2 : ℤ) ∣ normSq z) :
    ∃ e : Fin 3, ∃ w : ℍ[ℤ], axisZ e 1 (-1) * z = (2 : ℤ) • w := by
  have hz : (z.re : ZMod 2) ^ 2 + (z.imI : ZMod 2) ^ 2 + (z.imJ : ZMod 2) ^ 2 +
      (z.imK : ZMod 2) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
    rw [normSq_def'] at this; push_cast at this; exact this
  have key : ∀ a b c d : ZMod 2, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 →
      (a + b = 0 ∧ c + d = 0) ∨ (a + c = 0 ∧ b + d = 0) ∨ (a + d = 0 ∧ b + c = 0) := by decide
  have dv : ∀ x : ℤ, (x : ZMod 2) = 0 → (2 : ℤ) ∣ x :=
    fun x hx => (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx
  rcases key _ _ _ _ hz with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
  · refine ⟨0, exists_smul_of_dvd (dv _ ?_) (dv _ ?_) (dv _ ?_) (dv _ ?_)⟩
    · simp [axisZ]; linear_combination h1
    · simp [axisZ]; linear_combination h1
    · simp [axisZ]; linear_combination h3
    · simp [axisZ]; linear_combination h3
  · refine ⟨1, exists_smul_of_dvd (dv _ ?_) (dv _ ?_) (dv _ ?_) (dv _ ?_)⟩
    · simp [axisZ]; linear_combination h1
    · simp [axisZ]; linear_combination h3
    · simp [axisZ]; linear_combination h1
    · simp [axisZ]; linear_combination h3
  · refine ⟨2, exists_smul_of_dvd (dv _ ?_) (dv _ ?_) (dv _ ?_) (dv _ ?_)⟩
    · simp [axisZ]; linear_combination h1
    · simp [axisZ]; linear_combination h3
    · simp [axisZ]; linear_combination h3
    · simp [axisZ]; linear_combination h1

private lemma one_le_sq_of_ne_zero {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  rcases lt_or_gt_of_ne hx with h | h <;> nlinarith

/-- Quaternions whose norm is a power of `2` lie in the subgroup generated by the axis rotations of
norm `1` and `2`. -/
private lemma base_case (X : ℕ) (z : ℍ[ℤ]) (hz : z ≠ 0)
    (h2 : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ normSq z → ℓ = 2) :
    cls z ∈ Subgroup.closure (axisGen (admissible X)) := by
  suffices H : ∀ n : ℕ, ∀ z : ℍ[ℤ], (normSq z).natAbs = n → z ≠ 0 →
      (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ normSq z → ℓ = 2) →
      cls z ∈ Subgroup.closure (axisGen (admissible X)) by exact H _ z rfl hz h2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z hn hz h2
  have hpos : 0 < normSq z := lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.mpr hz))
  have hN := normSq_def' z
  by_cases h1 : normSq z = 1
  · -- the eight units `±1, ±i, ±j, ±k`
    have none : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ 1 → ℓ ∈ admissible X :=
      fun ℓ hℓ hd => absurd hd (not_prime_dvd_one hℓ)
    by_cases hjk : z.imJ = 0 ∧ z.imK = 0
    · have hz' : z = axisZ 0 z.re z.imI := by
        ext <;> simp [axisZ, hjk.1, hjk.2]
      rw [hz']
      refine cls_axisZ_mem_closure (Or.inl rfl) _ _ (fun ℓ hℓ hd => none ℓ hℓ ?_)
      have : z.re ^ 2 + z.imI ^ 2 = 1 := by
        rw [hjk.1, hjk.2] at hN; linarith
      rwa [this] at hd
    · have hJK : 1 ≤ z.imJ ^ 2 + z.imK ^ 2 := by
        by_cases hJ : z.imJ = 0
        · have hK : z.imK ≠ 0 := fun hK => hjk ⟨hJ, hK⟩
          nlinarith [one_le_sq_of_ne_zero hK, sq_nonneg z.imJ]
        · nlinarith [one_le_sq_of_ne_zero hJ, sq_nonneg z.imK]
      have hre : z.re = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm (by nlinarith [sq_nonneg z.re, sq_nonneg z.imI]) (sq_nonneg _))
      have hI : z.imI = 0 := pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm (by nlinarith [sq_nonneg z.re, sq_nonneg z.imI]) (sq_nonneg _))
      have hz' : z = axisZ 1 0 1 * axisZ 0 z.imJ (-z.imK) := by
        ext <;> simp [axisZ, hre, hI]
      rw [hz']
      refine cls_mul_mem (cls_axisZ_mem_closure (Or.inr rfl) 0 1 (fun ℓ hℓ hd => none ℓ hℓ
        (by simpa using hd))) (cls_axisZ_mem_closure (Or.inl rfl) _ _ (fun ℓ hℓ hd => none ℓ hℓ ?_))
      have : z.imJ ^ 2 + (-z.imK) ^ 2 = 1 := by
        rw [hre, hI] at hN; rw [neg_sq]; linarith
      rwa [this] at hd
  · -- an even norm: divide by `1 + e` for a suitable axis `e`
    have hn1 : (normSq z).natAbs ≠ 1 := by
      intro h; apply h1
      have := Int.natAbs_of_nonneg hpos.le; omega
    obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hn1
    have h2z : (2 : ℤ) ∣ normSq z := by
      have := h2 ℓ hℓ (Int.natCast_dvd.mpr hdvd); subst this;
        exact_mod_cast Int.natCast_dvd.mpr hdvd
    obtain ⟨e, w, hw⟩ := two_step z h2z
    have hg0 : axisZ e 1 (-1) ≠ 0 := by
      intro h0; have := congrArg QuaternionAlgebra.re h0; fin_cases e <;> simp [axisZ] at this
    have hw0 : w ≠ 0 := by
      rintro rfl; rw [smul_zero] at hw; exact mul_ne_zero hg0 hz hw
    have hnorm : normSq w * 2 = normSq z := by
      have := congrArg normSq hw
      rw [map_mul, normSq_axisZ, normSq_smul] at this
      linarith
    have hcls : cls z = (cls (axisZ e 1 (-1)))⁻¹ * cls w := by
      rw [← cls_smul (two_ne_zero) w, ← hw, cls_mul hg0 hz, inv_mul_cancel_left]
    rw [hcls]
    refine Subgroup.mul_mem _ (Subgroup.inv_mem _ (cls_axisZ_mem_closure' e 1 (-1)
      (two_mem_admissible X) (fun ℓ hℓ hd => ?_))) ?_
    · rw [prime_dvd_two hℓ (by simpa using hd)]; exact two_mem_admissible X
    · have hwpos : 0 < normSq w := lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.mpr hw0))
      refine ih _ ?_ w rfl hw0 (fun ℓ hℓ hd => h2 ℓ hℓ (hnorm ▸ hd.mul_right 2))
      rw [← hn]
      exact Int.natAbs_lt_natAbs_of_nonneg_of_lt normSq_nonneg (by linarith)

/-! ### The reduction modulo `p` -/

section Descent

variable {p : ℕ}

/-- The entries of the reduction `ℍ(ℤ) → M₂(𝔽_p)` attached to a square root `λ` of `-1`. -/
private def r11 (lam : ZMod p) (q : ℍ[ℤ]) : ZMod p := (q.re : ZMod p) + lam * q.imJ
/-- See `r11`. -/
private def r12 (lam : ZMod p) (q : ℍ[ℤ]) : ZMod p := -(q.imI : ZMod p) + lam * q.imK
/-- See `r11`. -/
private def r21 (lam : ZMod p) (q : ℍ[ℤ]) : ZMod p := (q.imI : ZMod p) + lam * q.imK
/-- See `r11`. -/
private def r22 (lam : ZMod p) (q : ℍ[ℤ]) : ZMod p := (q.re : ZMod p) - lam * q.imJ

private lemma r11_mul {lam : ZMod p} (hlam : lam ^ 2 = -1) (a b : ℍ[ℤ]) :
    r11 lam (a * b) = r11 lam a * r11 lam b + r12 lam a * r21 lam b := by
  simp only [r11, r12, r21, re_mul, imJ_mul]; push_cast
  linear_combination (-((a.imJ : ZMod p) * b.imJ + (a.imK : ZMod p) * b.imK)) * hlam

private lemma r12_mul {lam : ZMod p} (hlam : lam ^ 2 = -1) (a b : ℍ[ℤ]) :
    r12 lam (a * b) = r11 lam a * r12 lam b + r12 lam a * r22 lam b := by
  simp only [r11, r12, r22, imI_mul, imK_mul]; push_cast
  linear_combination (-((a.imJ : ZMod p) * b.imK - (a.imK : ZMod p) * b.imJ)) * hlam

private lemma r21_mul {lam : ZMod p} (hlam : lam ^ 2 = -1) (a b : ℍ[ℤ]) :
    r21 lam (a * b) = r21 lam a * r11 lam b + r22 lam a * r21 lam b := by
  simp only [r11, r21, r22, imI_mul, imK_mul]; push_cast
  linear_combination ((a.imJ : ZMod p) * b.imK - (a.imK : ZMod p) * b.imJ) * hlam

private lemma r22_mul {lam : ZMod p} (hlam : lam ^ 2 = -1) (a b : ℍ[ℤ]) :
    r22 lam (a * b) = r21 lam a * r12 lam b + r22 lam a * r22 lam b := by
  simp only [r12, r21, r22, re_mul, imJ_mul]; push_cast
  linear_combination (-((a.imJ : ZMod p) * b.imJ + (a.imK : ZMod p) * b.imK)) * hlam

private lemma r_det {lam : ZMod p} (hlam : lam ^ 2 = -1) (q : ℍ[ℤ]) :
    r11 lam q * r22 lam q - r12 lam q * r21 lam q = ((normSq q : ℤ) : ZMod p) := by
  simp only [r11, r12, r21, r22, normSq_def']; push_cast
  linear_combination (-((q.imJ : ZMod p) ^ 2 + (q.imK : ZMod p) ^ 2)) * hlam

variable [Fact p.Prime]

private lemma exists_eq_smul_of_r_eq_zero (hp1 : p % 4 = 1) {lam : ZMod p} (hlam : lam ^ 2 = -1)
    {q : ℍ[ℤ]} (h11 : r11 lam q = 0) (h12 : r12 lam q = 0) (h21 : r21 lam q = 0)
    (h22 : r22 lam q = 0) : ∃ y : ℍ[ℤ], q = (p : ℤ) • y := by
  have hp2 := two_ne_zero_zmod hp1
  have hl0 := lam_ne_zero hlam
  simp only [r11, r12, r21, r22] at h11 h12 h21 h22
  have dv : ∀ (c : ZMod p) (x : ℤ), c ≠ 0 → c * (x : ZMod p) = 0 → (p : ℤ) ∣ x :=
    fun c x hc hx => (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp
      ((mul_eq_zero.mp hx).resolve_left hc)
  exact exists_smul_of_dvd (dv 2 _ hp2 (by linear_combination h11 + h22))
    (dv 2 _ hp2 (by linear_combination h21 - h12))
    (dv (2 * lam) _ (mul_ne_zero hp2 hl0) (by linear_combination h11 - h22))
    (dv (2 * lam) _ (mul_ne_zero hp2 hl0) (by linear_combination h12 + h21))

private lemma rank_one {F : Type*} [Field F] {m11 m12 m21 m22 r1 r2 : F}
    (hdet : m11 * m22 - m12 * m21 = 0) (hcol : r1 * m11 + r2 * m21 = 0)
    (hne : m11 ≠ 0 ∨ m21 ≠ 0) : r1 * m12 + r2 * m22 = 0 := by
  have e1 : (r1 * m12 + r2 * m22) * m11 = 0 := by linear_combination r2 * hdet + m12 * hcol
  have e2 : (r1 * m12 + r2 * m22) * m21 = 0 := by linear_combination (-r1) * hdet + m22 * hcol
  rcases hne with h | h
  · exact (mul_eq_zero.mp e1).resolve_right h
  · exact (mul_eq_zero.mp e2).resolve_right h

/-- An `i`-axis Gaussian integer `A + B i` of admissible norm whose first row kills a given vector,
when both eigen-coordinates of the vector are nonzero. -/
private lemma find_axis (hp1 : p % 4 = 1) {lam : ZMod p} (hlam : lam ^ 2 = -1) {v0 v1 : ZMod p}
    (hx : v0 + lam * v1 ≠ 0) (hy : v0 - lam * v1 ≠ 0) :
    ∃ A B : ℤ, ((A : ZMod p) - B * lam ≠ 0) ∧
      (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ A ^ 2 + B ^ 2 → ℓ ∈ admissible (p - 1)) ∧
      (A : ZMod p) * v0 - B * v1 = 0 := by
  have hp2 := two_ne_zero_zmod hp1
  have ht0 : -(v0 - lam * v1) / (v0 + lam * v1) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hy) hx
  have htx : -(v0 - lam * v1) / (v0 + lam * v1) * (v0 + lam * v1) = -(v0 - lam * v1) :=
    div_mul_cancel₀ _ hx
  obtain ⟨A, B, hw1, hw2, hw3⟩ := torus_full hp1 hlam _ ht0
  refine ⟨A, B, hw1, hw3, ?_⟩
  have key : (2 : ZMod p) * ((A : ZMod p) * v0 - B * v1) = 0 := by
    linear_combination (v0 + lam * v1) * hw2 + ((A : ZMod p) - B * lam) * htx -
      2 * (B : ZMod p) * v1 * hlam
  exact (mul_eq_zero.mp key).resolve_left hp2

private lemma find_g (hp1 : p % 4 = 1) {lam : ZMod p} (hlam : lam ^ 2 = -1) {v0 v1 : ZMod p}
    (hv : v0 ≠ 0 ∨ v1 ≠ 0) :
    ∃ g : ℍ[ℤ], g ≠ 0 ∧ (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ normSq g → ℓ ∈ admissible (p - 1)) ∧
      cls g ∈ Subgroup.closure (axisGen (admissible (p - 1))) ∧
      r11 lam g * v0 + r12 lam g * v1 = 0 := by
  have hp2 := two_ne_zero_zmod hp1
  -- the Gaussian integer produced by the torus lemma
  have hax : ∀ {w0 w1 : ZMod p}, w0 + lam * w1 ≠ 0 → w0 - lam * w1 ≠ 0 →
      ∃ A B : ℤ, axisZ 0 A B ≠ 0 ∧
        (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ A ^ 2 + B ^ 2 → ℓ ∈ admissible (p - 1)) ∧
        (A : ZMod p) * w0 - B * w1 = 0 := by
    intro w0 w1 hx hy
    obtain ⟨A, B, hw1, hw3, hk⟩ := find_axis hp1 hlam hx hy
    refine ⟨A, B, ?_, hw3, hk⟩
    intro h0
    have hA : A = 0 := congrArg QuaternionAlgebra.re h0
    have hB : B = 0 := congrArg QuaternionAlgebra.imI h0
    apply hw1; rw [hA, hB]; simp
  by_cases hxy : v0 + lam * v1 ≠ 0 ∧ v0 - lam * v1 ≠ 0
  · obtain ⟨A, B, hg0, hT, hk⟩ := hax hxy.1 hxy.2
    refine ⟨axisZ 0 A B, hg0, by rwa [normSq_axisZ], cls_axisZ_mem_closure (Or.inl rfl) A B hT, ?_⟩
    simp only [r11, r12, axisZ]; simp
    linear_combination hk
  · -- first apply `1 + j`
    have hsq : v0 ^ 2 + v1 ^ 2 = 0 := by
      have : (v0 + lam * v1) * (v0 - lam * v1) = 0 := by
        rcases not_and_or.mp hxy with h | h
        · rw [not_not.mp h, zero_mul]
        · rw [not_not.mp h, mul_zero]
      linear_combination this + v1 ^ 2 * hlam
    have hl1 : (1 : ZMod p) + lam ≠ 0 := by
      intro h
      have : lam = -1 := by linear_combination h
      rw [this] at hlam
      apply hp2; linear_combination hlam
    have hpm : v0 + v1 ≠ 0 ∧ v0 - v1 ≠ 0 := by
      by_contra hcon
      have h0 : (v0 + v1) * (v0 - v1) = 0 := by
        rcases not_and_or.mp hcon with h | h <;> rw [not_not.mp h] <;> ring
      have hv0 : v0 = 0 := by
        have : (2 : ZMod p) * v0 ^ 2 = 0 := by linear_combination hsq + h0
        exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left hp2)
      have hv1 : v1 = 0 := by
        rw [hv0] at hsq
        exact pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hsq)
      rcases hv with h | h <;> contradiction
    obtain ⟨A, B, hg0, hT, hk⟩ := hax (w0 := (1 + lam) * v0) (w1 := (1 - lam) * v1)
      (by
        have : (1 + lam) * v0 + lam * ((1 - lam) * v1) = (1 + lam) * (v0 + v1) := by
          linear_combination (-v1) * hlam
        rw [this]; exact mul_ne_zero hl1 hpm.1)
      (by
        have : (1 + lam) * v0 - lam * ((1 - lam) * v1) = (1 + lam) * (v0 - v1) := by
          linear_combination v1 * hlam
        rw [this]; exact mul_ne_zero hl1 hpm.2)
    have hj0 : axisZ 1 1 1 ≠ 0 := by
      intro h0; have := congrArg QuaternionAlgebra.re h0; simp [axisZ] at this
    refine ⟨axisZ 0 A B * axisZ 1 1 1, mul_ne_zero hg0 hj0, ?_, ?_, ?_⟩
    · intro ℓ hℓ hd
      rw [map_mul, normSq_axisZ, normSq_axisZ] at hd
      rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd hd with h | h
      · exact hT ℓ hℓ h
      · rw [prime_dvd_two hℓ (by simpa using h)]; exact two_mem_admissible _
    · exact cls_mul_mem (cls_axisZ_mem_closure (Or.inl rfl) A B hT)
        (cls_axisZ_mem_closure (Or.inr rfl) 1 1 (fun ℓ hℓ hd => by
          rw [prime_dvd_two hℓ (by simpa using hd)]; exact two_mem_admissible _))
    · rw [r11_mul hlam, r12_mul hlam]
      simp only [r11, r12, r21, r22, axisZ]; simp
      linear_combination hk

/-- **Descent at `p`.** If `p ∣ N(x)` and `x` is not `p` times an integral quaternion, there are an
admissible `g` of norm prime to `p` and an axis rotation `β` of norm `p` with `β g x = p y`. -/
private lemma descent (hp1 : p % 4 = 1) {lam : ZMod p} (hlam : lam ^ 2 = -1) {x : ℍ[ℤ]}
    (hx : (p : ℤ) ∣ normSq x) (hnd : ¬ ∃ y : ℍ[ℤ], x = (p : ℤ) • y) :
    ∃ g y : ℍ[ℤ], g ≠ 0 ∧ y ≠ 0 ∧
      (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ normSq g → ℓ ∈ admissible (p - 1)) ∧
      cls g ∈ Subgroup.closure (axisGen (admissible (p - 1))) ∧
      (p : ℤ) * normSq y = normSq g * normSq x ∧
      ∃ β : ℍ[ℤ], cls β ∈ Subgroup.closure (axisGen (admissible p)) ∧
        cls β * (cls g * cls x) = cls y := by
  have hp := (Fact.out : p.Prime)
  have hx0 : x ≠ 0 := by rintro rfl; exact hnd ⟨0, (smul_zero _).symm⟩
  have hdet : r11 lam x * r22 lam x - r12 lam x * r21 lam x = 0 := by
    rw [r_det hlam]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hx
  -- a row vector killing `ρ(x)`
  obtain ⟨g, hg0, hgT, hgmem, hc1, hc2⟩ : ∃ g : ℍ[ℤ], g ≠ 0 ∧
      (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ normSq g → ℓ ∈ admissible (p - 1)) ∧
      cls g ∈ Subgroup.closure (axisGen (admissible (p - 1))) ∧
      r11 lam g * r11 lam x + r12 lam g * r21 lam x = 0 ∧
      r11 lam g * r12 lam x + r12 lam g * r22 lam x = 0 := by
    by_cases hcol : r11 lam x ≠ 0 ∨ r21 lam x ≠ 0
    · obtain ⟨g, hg0, hgT, hgmem, hk⟩ := find_g hp1 hlam hcol
      exact ⟨g, hg0, hgT, hgmem, hk, rank_one hdet hk hcol⟩
    · have h11 : r11 lam x = 0 := not_not.mp (not_or.mp hcol).1
      have h21 : r21 lam x = 0 := not_not.mp (not_or.mp hcol).2
      have hcol2 : r12 lam x ≠ 0 ∨ r22 lam x ≠ 0 := by
        by_contra h
        exact hnd (exists_eq_smul_of_r_eq_zero hp1 hlam h11 (not_not.mp (not_or.mp h).1) h21
          (not_not.mp (not_or.mp h).2))
      obtain ⟨g, hg0, hgT, hgmem, hk⟩ := find_g hp1 hlam hcol2
      exact ⟨g, hg0, hgT, hgmem, by rw [h11, h21]; ring, hk⟩
  -- an axis rotation `β` of norm `p` with `ρ(β) = diag(*, 0)`
  obtain ⟨c, d, hcd⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  obtain ⟨d', hd'2, hd'⟩ : ∃ d' : ℤ, d' ^ 2 = (d : ℤ) ^ 2 ∧ (c : ZMod p) - lam * d' = 0 := by
    have h0 : ((c : ZMod p) - lam * d) * ((c : ZMod p) + lam * d) = 0 := by
      have : ((c ^ 2 + d ^ 2 : ℕ) : ZMod p) = 0 := by rw [hcd]; exact ZMod.natCast_self p
      push_cast at this
      linear_combination this - (d : ZMod p) ^ 2 * hlam
    rcases mul_eq_zero.mp h0 with h | h
    · exact ⟨d, rfl, by push_cast; exact h⟩
    · exact ⟨-d, by ring, by push_cast; linear_combination h⟩
  set β := axisZ 1 c d' with hβdef
  have hβN : normSq β = p := by
    rw [hβdef, normSq_axisZ, hd'2]; exact_mod_cast hcd
  have hβ0 : β ≠ 0 := by
    intro h0; rw [h0, map_zero] at hβN; exact hp.ne_zero (by exact_mod_cast hβN.symm)
  have b12 : r12 lam β = 0 := by simp [r12, hβdef, axisZ]
  have b21 : r21 lam β = 0 := by simp [r21, hβdef, axisZ]
  have b22 : r22 lam β = 0 := by simpa [r22, hβdef, axisZ] using hd'
  have g11 : r11 lam (g * x) = 0 := by rw [r11_mul hlam]; exact hc1
  have g12 : r12 lam (g * x) = 0 := by rw [r12_mul hlam]; exact hc2
  set q := β * (g * x) with hq
  obtain ⟨y, hy⟩ : ∃ y : ℍ[ℤ], q = (p : ℤ) • y := by
    refine exists_eq_smul_of_r_eq_zero hp1 hlam ?_ ?_ ?_ ?_
    · rw [hq, r11_mul hlam, g11, b12]; ring
    · rw [hq, r12_mul hlam, g12, b12]; ring
    · rw [hq, r21_mul hlam, g11, b21, b22]; ring
    · rw [hq, r22_mul hlam, g12, b21, b22]; ring
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : q ≠ 0 := mul_ne_zero hβ0 (mul_ne_zero hg0 hx0)
  have hy0 : y ≠ 0 := by rintro rfl; rw [smul_zero] at hy; exact hq0 hy
  refine ⟨g, y, hg0, hy0, hgT, hgmem, ?_, β, ?_, ?_⟩
  · have h1 := congrArg normSq hy
    rw [hq, map_mul, map_mul, hβN, normSq_smul] at h1
    have : (p : ℤ) * ((p : ℤ) * normSq y - normSq g * normSq x) = 0 := by linear_combination -h1
    linear_combination (mul_eq_zero.mp this).resolve_left hp0
  · refine cls_axisZ_mem_closure (Or.inr rfl) c d' (fun ℓ hℓ hdv => ?_)
    have hdv' : (ℓ : ℤ) ∣ p := by
      have : (c : ℤ) ^ 2 + d' ^ 2 = p := by rw [hd'2]; exact_mod_cast hcd
      rwa [this] at hdv
    have : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp (by exact_mod_cast hdv')
    exact Or.inr ⟨this ▸ hp1, this.le⟩
  · rw [← cls_mul hg0 hx0, ← cls_mul hβ0 (mul_ne_zero hg0 hx0), ← hq, hy, cls_smul hp0]

/-- One step of the induction on the admissible primes: passing from the primes below `p` to the
primes up to `p`, for a prime `p ≡ 1 (mod 4)`. -/
private lemma stage (hp1 : p % 4 = 1)
    (hprev : ∀ z : ℍ[ℤ], z ≠ 0 →
      (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ normSq z → ℓ ∈ admissible (p - 1)) →
      cls z ∈ Subgroup.closure (axisGen (admissible (p - 1))))
    (z : ℍ[ℤ]) (hz : z ≠ 0) (hT : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ normSq z → ℓ ∈ admissible p) :
    cls z ∈ Subgroup.closure (axisGen (admissible p)) := by
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  obtain ⟨lam, hlam⟩ : ∃ lam : ZMod p, lam ^ 2 = -1 := by
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
    exact ⟨r, by rw [sq, ← hr]⟩
  have hmono : Subgroup.closure (axisGen (admissible (p - 1))) ≤
      Subgroup.closure (axisGen (admissible p)) :=
    Subgroup.closure_mono (axisGen_mono (admissible_mono (Nat.sub_le p 1)))
  have hcop : ∀ z : ℍ[ℤ], z ≠ 0 →
      (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ normSq z → ℓ ∈ admissible p) → ¬ (p : ℤ) ∣ normSq z →
      cls z ∈ Subgroup.closure (axisGen (admissible p)) := by
    intro z hz hT hpz
    refine hmono (hprev z hz (fun ℓ hℓ hd => ?_))
    rcases hT ℓ hℓ hd with h2 | ⟨h1, hle⟩
    · exact Or.inl h2
    · refine Or.inr ⟨h1, ?_⟩
      have : ℓ ≠ p := by rintro rfl; exact hpz hd
      omega
  have key : ∀ k : ℕ, ∀ z : ℍ[ℤ], z ≠ 0 →
      (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ normSq z → ℓ ∈ admissible p) →
      ¬ (p : ℤ) ^ (k + 1) ∣ normSq z → cls z ∈ Subgroup.closure (axisGen (admissible p)) := by
    intro k
    induction k with
    | zero =>
      intro z hz hT hk
      exact hcop z hz hT (by simpa using hk)
    | succ k ih =>
      intro z hz hT hk
      by_cases hpz : (p : ℤ) ∣ normSq z
      swap
      · exact hcop z hz hT hpz
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      by_cases hdiv : ∃ y : ℍ[ℤ], z = (p : ℤ) • y
      · obtain ⟨y, rfl⟩ := hdiv
        have hy : y ≠ 0 := by rintro rfl; exact hz (smul_zero _)
        rw [cls_smul hp0]
        refine ih y hy (fun ℓ hℓ hd => hT ℓ hℓ ?_) ?_
        · rw [normSq_smul]; exact hd.mul_left _
        · intro hd; apply hk; rw [normSq_smul]
          calc (p : ℤ) ^ (k + 1 + 1) = p * p ^ (k + 1) := by ring
            _ ∣ (p : ℤ) ^ 2 * normSq y := mul_dvd_mul (dvd_pow_self _ two_ne_zero) hd
      · obtain ⟨g, y, hg0, hy0, hgT, hgmem, hnorm, β, hβ, hcls⟩ := descent hp1 hlam hpz hdiv
        have hpg : ¬ (p : ℤ) ∣ normSq g := by
          intro h
          rcases hgT p hp h with h2 | ⟨_, hle⟩ <;> omega
        have hy : cls y ∈ Subgroup.closure (axisGen (admissible p)) := by
          refine ih y hy0 (fun ℓ hℓ hd => ?_) ?_
          · have : (ℓ : ℤ) ∣ normSq g * normSq z := hnorm ▸ hd.mul_left _
            rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd this with h | h
            · exact admissible_mono (Nat.sub_le p 1) (hgT ℓ hℓ h)
            · exact hT ℓ hℓ h
          · intro hd; apply hk
            have hcop' : IsCoprime ((p : ℤ) ^ (k + 1 + 1)) (normSq g) :=
              ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpg).pow_left
            apply hcop'.dvd_of_dvd_mul_left
            rw [← hnorm]
            calc (p : ℤ) ^ (k + 1 + 1) = p * p ^ (k + 1) := by ring
              _ ∣ (p : ℤ) * normSq y := mul_dvd_mul_left _ hd
        have h1 : cls β * (cls g * cls z) ∈ Subgroup.closure (axisGen (admissible p)) := by
          rw [hcls]; exact hy
        exact (Subgroup.mul_mem_cancel_left _ (hmono hgmem)).mp
          ((Subgroup.mul_mem_cancel_left _ hβ).mp h1)
  refine key (normSq z).natAbs z hz hT ?_
  intro hd
  have hpos : 0 < (normSq z).natAbs := Int.natAbs_pos.mpr (normSq_ne_zero.mpr hz)
  have hd' : p ^ ((normSq z).natAbs + 1) ∣ (normSq z).natAbs := by
    rw [← Int.natCast_dvd]; push_cast; exact hd
  have h1 := Nat.le_of_dvd hpos hd'
  have h2 : (normSq z).natAbs < p ^ (normSq z).natAbs := Nat.lt_pow_self (by omega)
  have h3 : p ^ (normSq z).natAbs ≤ p ^ ((normSq z).natAbs + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

end Descent

/-! ### The generation theorems -/

/-- Let `S_X` be the primes `≡ 1 (mod 4)` up to `X`. The rotations about the `i`- and `j`-axes whose
norm has all prime factors in `{2} ∪ S_X` generate exactly the classes whose norm has all prime
factors in `{2} ∪ S_X`. -/
private theorem closure_axisGen_eq (X : ℕ) :
    Subgroup.closure (axisGen (admissible X)) = supportedOn (admissible X) := by
  refine le_antisymm (closure_axisGen_le _) ?_
  rintro _ ⟨z, hz, rfl, hT⟩
  suffices H : ∀ X : ℕ, ∀ z : ℍ[ℤ], z ≠ 0 →
      (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ normSq z → ℓ ∈ admissible X) →
      cls z ∈ Subgroup.closure (axisGen (admissible X)) by exact H X z hz hT
  intro X
  induction X with
  | zero =>
    intro z hz hT
    refine base_case 0 z hz (fun ℓ hℓ hd => ?_)
    rcases hT ℓ hℓ hd with h | ⟨_, h⟩
    · exact h
    · have := hℓ.two_le; omega
  | succ X ih =>
    intro z hz hT
    by_cases hX : (X + 1).Prime ∧ (X + 1) % 4 = 1
    · have := Fact.mk hX.1
      refine stage hX.2 ?_ z hz hT
      rw [show X + 1 - 1 = X by omega]
      exact ih
    · refine Subgroup.closure_mono (axisGen_mono (admissible_mono (Nat.le_succ X)))
        (ih z hz (fun ℓ hℓ hd => ?_))
      rcases hT ℓ hℓ hd with h | ⟨h1, hle⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, ?_⟩
        by_contra hgt
        have : ℓ = X + 1 := by omega
        exact hX ⟨this ▸ hℓ, this ▸ h1⟩

/-- The subgroup generated by the rotations about the three coordinate axes consists exactly of the
classes whose norm has no prime factor `≡ 3 (mod 4)`. -/
private theorem axisGroup_eq_supportedOn : axisGroup = supportedOn {ℓ | ℓ % 4 ≠ 3} := by
  refine le_antisymm axisGroup_le_supportedOn ?_
  rintro _ ⟨z, hz, rfl, hT⟩
  have hX : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ normSq z → ℓ ∈ admissible (normSq z).natAbs := by
    intro ℓ hℓ hd
    exact mem_admissible_of_prime hℓ (hT ℓ hℓ hd)
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (normSq_ne_zero.mpr hz)) (Int.natCast_dvd.mp hd))
  have h1 : cls z ∈ Subgroup.closure (axisGen (admissible (normSq z).natAbs)) := by
    rw [closure_axisGen_eq]; exact ⟨z, hz, rfl, hX⟩
  rw [axisGroup_eq_sup_of_two.1]
  exact closure_axisGen_le_sup _ h1

/-- **Products of axis rotations.**  The class of a primitive integer quaternion `q` is a product of
rational rotations about the coordinate axes if and only if no prime `p ≡ 3 (mod 4)` divides the
norm of `q`. -/
theorem cls_mem_axisGroup_iff {q : ℍ[ℤ]} (hq : Primitive q) :
    cls q ∈ axisGroup ↔ ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ normSq q := by
  rw [axisGroup_eq_supportedOn, cls_mem_supportedOn_iff hq]
  exact ⟨fun h p hp h3 hd => (h p hp hd : p % 4 ≠ 3) h3,
    fun h ℓ hℓ hd h3 => h ℓ hℓ h3 hd⟩

end D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
