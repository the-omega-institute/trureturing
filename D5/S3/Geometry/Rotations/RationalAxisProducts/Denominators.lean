/- GID: D5/S3/Geometry/Rotations/RationalAxisProducts/Denominators
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/RationalAxisProducts/Denominators
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The common denominator of the rotation of a primitive quaternion is its odd norm. -/

/-
admission_basis: escape-witness
lcd: definition.  Consumers: AxisRotations, SinglePrimeWords, MissedRotations.
lcd_rotOf: content.  escape_witness: the diagonal entries give `N(q)` as a divisor of `4
  lcd(R_q)`, and the power of two in `N(q)` divides every entry of `N(q) R_q`.
Direct frozen dependencies: `rotNum`, `two_pow_dvd_normSq_iff_row` and
`two_dvd_of_eight_dvd_normSq` of
  D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality.
-/

import D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
import D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Rotations.QuaternionRotationTwoIntegrality
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# Denominators of rational rotations

The entries of the rotation of an integer quaternion `q` are integers divided by the norm `N(q)`.
For a primitive `q` every odd prime power of the norm survives in some denominator, while the power
of two cancels in all entries at once.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators

open Quaternion Matrix
open QuaternionRotationTwoIntegrality (rotNum two_pow_dvd_normSq_iff_row
  two_dvd_of_eight_dvd_normSq)
open ProjectiveQuaternions RotationIsomorphism
open private normSq_toQ primitive_iff primitive_ne_zero supportedOn cls_mem_supportedOn_iff
   exists_rep from
  D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open private rotPoly rotPoly_map rotPoly00 rotPoly11 rotPoly22 rotOf_eq rot_cls rot_surjective from
  D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism

/-! ### Denominators -/

/-- The least common denominator of the entries of a rational `3 × 3` matrix. -/
def lcd (M : Matrix (Fin 3) (Fin 3) ℚ) : ℕ :=
  Finset.univ.lcm fun ij : Fin 3 × Fin 3 => (M ij.1 ij.2).den

/-- The denominator of each entry divides the least common denominator. -/
private lemma den_dvd_lcd (M : Matrix (Fin 3) (Fin 3) ℚ) (i j : Fin 3) : (M i j).den ∣ lcd M :=
  Finset.dvd_lcm (s := Finset.univ) (f := fun ij : Fin 3 × Fin 3 => (M ij.1 ij.2).den)
    (b := (i, j)) (Finset.mem_univ _)

/-- `N(q) R_q` for an integer quaternion, with integer entries. -/
private def rotMatZ (q : ℍ[ℤ]) : Matrix (Fin 3) (Fin 3) ℤ := rotNum q.re q.imI q.imJ q.imK

private lemma rotMatZ_eq (q : ℍ[ℤ]) : rotMatZ q = rotPoly q.re q.imI q.imJ q.imK := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatZ, rotNum, rotPoly]

private lemma rotOf_toQ_apply (q : ℍ[ℤ]) (i j : Fin 3) :
    rotOf (toQ q) i j = (rotMatZ q i j : ℚ) / ((normSq q : ℤ) : ℚ) := by
  rw [rotOf_eq, Matrix.smul_apply, smul_eq_mul, normSq_toQ, inv_mul_eq_div, rotMatZ_eq]
  congr 1
  exact (rotPoly_map (Int.castRingHom ℚ) q.re q.imI q.imJ q.imK i j).symm

/-- If `n` divides `c x²` for every coordinate `x` of a primitive `q`, then `n ∣ c`. -/
private lemma dvd_of_dvd_mul_sq {q : ℍ[ℤ]} (hq : Primitive q) {n c : ℤ}
    (h0 : n ∣ c * q.re ^ 2) (h1 : n ∣ c * q.imI ^ 2) (h2 : n ∣ c * q.imJ ^ 2)
    (h3 : n ∣ c * q.imK ^ 2) : n ∣ c := by
  have hg : Int.gcd (Int.gcd (q.re ^ 2) (q.imI ^ 2) : ℤ) (Int.gcd (q.imJ ^ 2) (q.imK ^ 2) : ℤ)
      = 1 := by
    by_contra hne
    obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hA := (Int.natCast_dvd_natCast.mpr hdvd).trans (Int.gcd_dvd_left _ _)
    have hB := (Int.natCast_dvd_natCast.mpr hdvd).trans (Int.gcd_dvd_right _ _)
    have hp := Nat.prime_iff_prime_int.mp hℓ
    exact (primitive_iff q).mp hq ℓ hℓ ⟨hp.dvd_of_dvd_pow (hA.trans (Int.gcd_dvd_left _ _)),
      hp.dvd_of_dvd_pow (hA.trans (Int.gcd_dvd_right _ _)),
      hp.dvd_of_dvd_pow (hB.trans (Int.gcd_dvd_left _ _)),
      hp.dvd_of_dvd_pow (hB.trans (Int.gcd_dvd_right _ _))⟩
  have e1 := Int.gcd_eq_gcd_ab (q.re ^ 2) (q.imI ^ 2)
  have e2 := Int.gcd_eq_gcd_ab (q.imJ ^ 2) (q.imK ^ 2)
  have e3 := Int.gcd_eq_gcd_ab (Int.gcd (q.re ^ 2) (q.imI ^ 2) : ℤ)
    (Int.gcd (q.imJ ^ 2) (q.imK ^ 2) : ℤ)
  rw [hg] at e3
  have d1 : n ∣ c * (Int.gcd (q.re ^ 2) (q.imI ^ 2) : ℤ) := by
    rw [e1, mul_add, ← mul_assoc, ← mul_assoc]
    exact dvd_add (h0.mul_right _) (h1.mul_right _)
  have d2 : n ∣ c * (Int.gcd (q.imJ ^ 2) (q.imK ^ 2) : ℤ) := by
    rw [e2, mul_add, ← mul_assoc, ← mul_assoc]
    exact dvd_add (h2.mul_right _) (h3.mul_right _)
  have hc : c = c * (Int.gcd (q.re ^ 2) (q.imI ^ 2) : ℤ) * Int.gcdA (Int.gcd (q.re ^ 2) (q.imI ^ 2))
      (Int.gcd (q.imJ ^ 2) (q.imK ^ 2)) + c * (Int.gcd (q.imJ ^ 2) (q.imK ^ 2) : ℤ) *
      Int.gcdB (Int.gcd (q.re ^ 2) (q.imI ^ 2)) (Int.gcd (q.imJ ^ 2) (q.imK ^ 2)) := by
    rw [mul_assoc, mul_assoc, ← mul_add, ← e3]; simp
  rw [hc]
  exact dvd_add (d1.mul_right _) (d2.mul_right _)

private lemma normSq_eq (q : ℍ[ℤ]) :
    normSq q = QuaternionRotationTwoIntegrality.normSq q.re q.imI q.imJ q.imK := by
  rw [normSq_def', QuaternionRotationTwoIntegrality.normSq]

/-- The power of `2` in `N(q)` divides every entry of `N(q) R_q`. -/
private lemma two_pow_dvd_rotMatZ {q : ℍ[ℤ]} {k m : ℕ} (hNkm : normSq q = 2 ^ k * m) :
    ∀ i j, (2 : ℤ) ^ k ∣ rotMatZ q i j := fun i j =>
  (two_pow_dvd_normSq_iff_row q.re q.imI q.imJ q.imK k i).mp
    (by rw [← normSq_eq, hNkm]; exact dvd_mul_right _ _) j

/-- The norm of a primitive quaternion is not divisible by `8`. -/
private lemma two_adic_le {q : ℍ[ℤ]} (hq : Primitive q) {k m : ℕ}
    (hNkm : normSq q = 2 ^ k * m) : k ≤ 2 := by
  by_contra hk
  have h8 : (8 : ℤ) ∣ normSq q := by
    rw [hNkm]
    exact Dvd.dvd.mul_right ((by norm_num : (8 : ℤ) ∣ 2 ^ 3).trans
      (pow_dvd_pow 2 (show 3 ≤ k by omega))) _
  rw [normSq_eq] at h8
  exact (primitive_iff q).mp hq 2 Nat.prime_two (two_dvd_of_eight_dvd_normSq h8)

/-- If `2^k` divides every entry of `N(q) R_q` and `N(q) = 2^k m`, then `lcd(R_q) ∣ m`. -/
private lemma lcd_dvd_of {q : ℍ[ℤ]} {k m : ℕ} (hNkm : normSq q = 2 ^ k * m)
    (hdvdM : ∀ i j, (2 : ℤ) ^ k ∣ rotMatZ q i j) : lcd (rotOf (toQ q)) ∣ m := by
  unfold lcd
  apply Finset.lcm_dvd
  rintro ⟨i, j⟩ -
  change (rotOf (toQ q) i j).den ∣ m
  obtain ⟨t, ht⟩ := hdvdM i j
  have hx := rotOf_toQ_apply q i j
  generalize rotOf (toQ q) i j = x at hx ⊢
  have hr : x = (t : ℚ) / ((m : ℤ) : ℚ) := by
    rw [hx, ht, hNkm]; push_cast
    exact mul_div_mul_left _ _ (pow_ne_zero k two_ne_zero)
  rw [hr, Rat.intCast_div_eq_divInt]
  exact_mod_cast Rat.den_dvd t m

/-- For primitive `q`, `N(q)` divides `4 lcd(R_q)`. -/
private lemma normSq_dvd_four_mul_lcd {q : ℍ[ℤ]} (hq : Primitive q) :
    normSq q ∣ 4 * (lcd (rotOf (toQ q)) : ℤ) := by
  have hN0' : ((normSq q : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast normSq_ne_zero.mpr (primitive_ne_zero hq)
  have hdvdL : ∀ i j, (rotOf (toQ q) i j).den ∣ lcd (rotOf (toQ q)) :=
    den_dvd_lcd (rotOf (toQ q))
  obtain ⟨L, hL⟩ : ∃ L, lcd (rotOf (toQ q)) = L := ⟨_, rfl⟩
  rw [hL] at hdvdL ⊢
  have hd : ∀ i j, normSq q ∣ (L : ℤ) * rotMatZ q i j := by
    intro i j
    have hx := rotOf_toQ_apply q i j
    obtain ⟨s, hs⟩ := hdvdL i j
    generalize rotOf (toQ q) i j = x at hx hs
    have key : (L : ℚ) * x = (s : ℚ) * (x.num : ℚ) := by
      rw [hs, ← Rat.mul_den_eq_num]; push_cast; ring
    refine ⟨s * x.num, ?_⟩
    have key2 : ((L : ℤ) : ℚ) * ((rotMatZ q i j : ℤ) : ℚ) =
        ((normSq q : ℤ) : ℚ) * (((s : ℤ) : ℚ) * (x.num : ℚ)) := by
      rw [Int.cast_natCast, Int.cast_natCast, ← key, hx, mul_comm ((normSq q : ℤ) : ℚ),
        mul_assoc, div_mul_cancel₀ _ hN0']
    exact_mod_cast key2
  have hNL : normSq q ∣ (L : ℤ) * normSq q := dvd_mul_left _ _
  have e00 : rotMatZ q 0 0 = q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 :=
    rotPoly00 q.re q.imI q.imJ q.imK
  have e11 : rotMatZ q 1 1 = q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2 :=
    rotPoly11 q.re q.imI q.imJ q.imK
  have e22 : rotMatZ q 2 2 = q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2 :=
    rotPoly22 q.re q.imI q.imJ q.imK
  have hNd : normSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := normSq_def' q
  apply dvd_of_dvd_mul_sq hq
  · have : (4 * L : ℤ) * q.re ^ 2 = L * rotMatZ q 0 0 + L * rotMatZ q 1 1 +
        L * rotMatZ q 2 2 + L * normSq q := by rw [e00, e11, e22, hNd]; ring
    rw [this]; exact dvd_add (dvd_add (dvd_add (hd 0 0) (hd 1 1)) (hd 2 2)) hNL
  · have : (4 * L : ℤ) * q.imI ^ 2 = L * rotMatZ q 0 0 - L * rotMatZ q 1 1 -
        L * rotMatZ q 2 2 + L * normSq q := by rw [e00, e11, e22, hNd]; ring
    rw [this]; exact dvd_add (dvd_sub (dvd_sub (hd 0 0) (hd 1 1)) (hd 2 2)) hNL
  · have : (4 * L : ℤ) * q.imJ ^ 2 = -(L * rotMatZ q 0 0) + L * rotMatZ q 1 1 -
        L * rotMatZ q 2 2 + L * normSq q := by rw [e00, e11, e22, hNd]; ring
    rw [this]; exact dvd_add (dvd_sub (dvd_add (dvd_neg.mpr (hd 0 0)) (hd 1 1)) (hd 2 2)) hNL
  · have : (4 * L : ℤ) * q.imK ^ 2 = -(L * rotMatZ q 0 0) - L * rotMatZ q 1 1 +
        L * rotMatZ q 2 2 + L * normSq q := by rw [e00, e11, e22, hNd]; ring
    rw [this]; exact dvd_add (dvd_add (dvd_sub (dvd_neg.mpr (hd 0 0)) (hd 1 1)) (hd 2 2)) hNL

/-- **Denominators of rational rotations.**  For a primitive integer quaternion `q`, the least
common denominator of the entries of the rotation `R_q` is the odd part of the norm `N(q)`: it is
odd, and `N(q)` is `1`, `2` or `4` times it. -/
theorem lcd_rotOf {q : ℍ[ℤ]} (hq : Primitive q) :
    Odd (lcd (rotOf (toQ q))) ∧ ∃ k ≤ 2, normSq q = 2 ^ k * lcd (rotOf (toQ q)) := by
  have hn0 : (normSq q).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr
    (normSq_ne_zero.mpr (primitive_ne_zero hq))
  obtain ⟨k, m, hm2, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 2 (by norm_num)
  have hNkm : normSq q = 2 ^ k * m := by
    rw [← Int.natAbs_of_nonneg (normSq_nonneg (a := q)), hnm]; push_cast; try ring
  have hLm1 := lcd_dvd_of hNkm (two_pow_dvd_rotMatZ hNkm)
  have hm4 : m ∣ 4 * lcd (rotOf (toQ q)) := by
    have : (m : ℤ) ∣ 4 * (lcd (rotOf (toQ q)) : ℤ) :=
      (Dvd.intro_left _ hNkm.symm).trans (normSq_dvd_four_mul_lcd hq)
    exact_mod_cast this
  have hcop : Nat.Coprime m 4 := by
    have : Nat.Coprime m (2 ^ 2) := Nat.Coprime.pow_right 2
      (Nat.coprime_comm.mp ((Nat.prime_two.coprime_iff_not_dvd).mpr hm2))
    simpa using this
  have hLm : lcd (rotOf (toQ q)) = m := Nat.dvd_antisymm hLm1 (hcop.dvd_of_dvd_mul_left hm4)
  rw [hLm]
  exact ⟨Nat.odd_iff.mpr (by omega), k, two_adic_le hq hNkm, hNkm⟩

/-- Every rational rotation has odd least common denominator. -/
private theorem odd_lcd (R : SO3) : Odd (lcd R) := by
  obtain ⟨x, rfl⟩ := rot_surjective R
  obtain ⟨q, hq, rfl⟩ := exists_rep x
  rw [rot_cls (primitive_ne_zero hq)]
  exact (lcd_rotOf hq).1

/-- The prime factors of the least common denominator of `R_q`, for primitive `q`, are the odd prime
factors of `N(q)`. -/
private lemma prime_dvd_lcd_iff {q : ℍ[ℤ]} (hq : Primitive q) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ℓ ∣ lcd (rotOf (toQ q)) ↔ ℓ ≠ 2 ∧ (ℓ : ℤ) ∣ normSq q := by
  obtain ⟨hodd, k, -, hk⟩ := lcd_rotOf hq
  constructor
  · intro h
    refine ⟨?_, hk ▸ (Int.natCast_dvd_natCast.mpr h).mul_left _⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  · rintro ⟨h2, h⟩
    rw [hk] at h
    have h' : ℓ ∣ 2 ^ k * lcd (rotOf (toQ q)) := by exact_mod_cast h
    rcases (Nat.Prime.dvd_mul hℓ).mp h' with h1 | h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h1)) h2
    · exact h1

/-- Membership in `supportedOn T`, for `2 ∈ T`, read off from the least common denominator. -/
private lemma mem_supportedOn_iff_lcd {T : Set ℕ} (h2 : 2 ∈ T) (x : ProjQuat) :
    x ∈ supportedOn T ↔ ∀ p : ℕ, p.Prime → p ∣ lcd (rot x : Matrix (Fin 3) (Fin 3) ℚ) → p ∈ T := by
  obtain ⟨q, hq, rfl⟩ := exists_rep x
  rw [cls_mem_supportedOn_iff hq, rot_cls (primitive_ne_zero hq)]
  constructor
  · intro h p hp hd
    exact h p hp ((prime_dvd_lcd_iff hq hp).mp hd).2
  · intro h ℓ hℓ hd
    by_cases hl : ℓ = 2
    · exact hl ▸ h2
    · exact h ℓ hℓ ((prime_dvd_lcd_iff hq hℓ).mpr ⟨hl, hd⟩)

private lemma prime_dvd_lcd_odd {R : SO3} {p : ℕ} (hp : p.Prime) (h : p ∣ lcd R) : p % 2 = 1 := by
  have hodd := odd_lcd R
  rcases hp.eq_two_or_odd with h2 | h2
  · subst h2; exact absurd (even_iff_two_dvd.mpr h) (Nat.not_even_iff_odd.mpr hodd)
  · exact h2

end D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators
