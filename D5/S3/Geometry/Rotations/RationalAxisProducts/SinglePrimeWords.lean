/- GID: D5/S3/Geometry/Rotations/RationalAxisProducts/SinglePrimeWords
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/RationalAxisProducts/SinglePrimeWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rotations of prime denominator p reached by axis rotations of p-power denominator. -/

/-
admission_basis: escape-witness
primeAxisGroup: definition.  Consumer: MissedRotations.
mem_primeAxisGroup_iff: content.  escape_witness: every element is an integer rotation times a
  reduced word in the six quaternions `s + t e`, `s - t e`, and a reduced word does not vanish
  modulo `p`.
Consumers: MissedRotations.
Direct frozen dependencies: none.
-/

import D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
import D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
import D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators
import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisRotations
import D5.S3.Geometry.Rotations.RationalAxisProducts.PrimeNormFactors
import Batteries.Tactic.OpenPrivate
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-!
# Axis rotations whose denominators are powers of one prime

A rotation whose denominator is a prime `p` can be a product of axis rotations only for
`p ≡ 1 (mod 4)`.  Let `p = s² + t²` be such a prime.  Up to integer rotations, a rotation about a
coordinate axis with denominator a power of `p` is a word in the six quaternions `s ± t i`,
`s ± t j`, `s ± t k`.  Integer rotations permute the six letters, so every product of such rotations
is an integer rotation times a reduced word.  A reduced word of length `m` has a quaternion of norm
`p ^ m` not divisible by `p`, so only words of length one have denominator `p`.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Rotations.RationalAxisProducts.SinglePrimeWords

open Quaternion
open ProjectiveQuaternions RotationIsomorphism Denominators AxisRotations
open private toQ_eq_zero clsQ_mul clsQ_eq_clsQ_iff cls_mul cls_star cls_smul cls_one
   primitive_ne_zero eq_intCast_of_primitive mem_torus_iff toQ_axisZ normSq_axisZ cls_axisZ_mem
   supportedOn cls_mem_supportedOn cls_mem_supportedOn_iff exists_rep from
  D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open private exists_smul_of_dvd from
  D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
open private rotOf_mem rot_cls rot_injective rot_surjective from
  D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
open private den_dvd_lcd prime_dvd_lcd_iff mem_supportedOn_iff_lcd prime_dvd_lcd_odd from
  D5.S3.Geometry.Rotations.RationalAxisProducts.Denominators
open private rot_mem_axisRot_iff from
  D5.S3.Geometry.Rotations.RationalAxisProducts.AxisRotations
open private smul_cancel from
  D5.S3.Geometry.Rotations.RationalAxisProducts.PrimeNormFactors

/-! ### Arithmetic of `p = s² + t²` -/

/-- If `p = s² + t²` is prime then `p ∤ s`. -/
private lemma not_dvd_left_of_sq_add_sq {p : ℕ} (hp : p.Prime) {s t : ℤ}
    (hst : s ^ 2 + t ^ 2 = p) : ¬ (p : ℤ) ∣ s := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rintro ⟨a, rfl⟩
  obtain ⟨b, rfl⟩ : (p : ℤ) ∣ t :=
    hpZ.dvd_of_dvd_pow (n := 2) ⟨1 - p * a ^ 2, by linear_combination hst⟩
  have h1 : (p : ℤ) * (p * (a ^ 2 + b ^ 2)) = p * 1 := by linear_combination hst
  have h2 := mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) h1
  have h3 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ⟨_, h2.symm⟩
  exact hp.one_lt.ne' (by exact_mod_cast h3)

private lemma not_dvd_two_mul_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) {s t : ℤ}
    (hst : s ^ 2 + t ^ 2 = p) : ¬ (p : ℤ) ∣ 2 * s ^ 2 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro h
  rcases hpZ.dvd_or_dvd h with h2 | h2
  · have : (p : ℤ) ≤ 2 := Int.le_of_dvd two_pos h2
    have := hp.two_le
    omega
  · exact not_dvd_left_of_sq_add_sq hp hst (hpZ.dvd_of_dvd_pow h2)

private lemma not_dvd_two_mul_sub {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) {s t : ℤ}
    (hst : s ^ 2 + t ^ 2 = p) : ¬ (p : ℤ) ∣ 2 * (s ^ 2 - t ^ 2) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro h
  have h' : (p : ℤ) ∣ 2 * (2 * s ^ 2) := by
    have e : 2 * (2 * s ^ 2) = 2 * (s ^ 2 - t ^ 2) + 2 * (p : ℤ) := by
      linear_combination 2 * hst
    rw [e]; exact dvd_add h (dvd_mul_left _ _)
  rcases hpZ.dvd_or_dvd h' with h2 | h2
  · have : (p : ℤ) ≤ 2 := Int.le_of_dvd two_pos h2
    have := hp.two_le
    omega
  · exact not_dvd_two_mul_sq hp hp4 hst h2

/-- `s² + t² = p` gives `s² + t² = 0` in `ZMod p`. -/
private lemma intCast_sq_add_sq {p : ℕ} {s t : ℤ} (hst : s ^ 2 + t ^ 2 = p) :
    (s : ZMod p) ^ 2 + (t : ZMod p) ^ 2 = 0 := by
  have h := congrArg (fun x : ℤ => (x : ZMod p)) hst
  push_cast at h
  rw [h, ZMod.natCast_self]

/-- Cancellation of a nonzero scalar in `ℍ[𝔽_p]`. -/
private lemma coe_mul_eq_zero {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    {W : ℍ[ZMod p]} (h : (c : ℍ[ZMod p]) * W = 0) : W = 0 := by
  calc W = ((c⁻¹ * c : ZMod p) : ℍ[ZMod p]) * W := by rw [inv_mul_cancel₀ hc]; simp
    _ = 0 := by rw [Quaternion.coe_mul, mul_assoc, h, mul_zero]

/-! ### The six letters `s ± t e` -/

/-- The axis quaternions `s + t e` (`true`) and `s - t e` (`false`). When `s² + t² = p` these are,
up to units, the axis elements of norm `p`. -/
private def letter (s t : ℤ) (x : Fin 3 × Bool) : ℍ[ℤ] := axisZ x.1 s (if x.2 then t else -t)

/-- The conjugate letter. -/
private def lconj (x : Fin 3 × Bool) : Fin 3 × Bool := (x.1, !x.2)

/-- Reduced words: no letter is followed by its conjugate. -/
private abbrev Reduced (l : List (Fin 3 × Bool)) : Prop := l.IsChain fun x y => y ≠ lconj x

/-- The integer quaternion `x₁ ⋯ x_m` of a word. -/
private def wordQ (s t : ℤ) (l : List (Fin 3 × Bool)) : ℍ[ℤ] := (l.map (letter s t)).prod

/-- Reduction of an integer quaternion modulo `p`. -/
private def red (p : ℕ) (q : ℍ[ℤ]) : ℍ[ZMod p] := ⟨q.re, q.imI, q.imJ, q.imK⟩

section Letters

variable {p : ℕ} {s t : ℤ}

private lemma lconj_lconj (x : Fin 3 × Bool) : lconj (lconj x) = x := by
  obtain ⟨e, b⟩ := x; simp [lconj]

private lemma star_letter (x : Fin 3 × Bool) : star (letter s t x) = letter s t (lconj x) := by
  obtain ⟨e, b⟩ := x
  fin_cases e <;> cases b <;> ext <;> simp [letter, lconj, axisZ]

private lemma normSq_letter (x : Fin 3 × Bool) : normSq (letter s t x) = s ^ 2 + t ^ 2 := by
  obtain ⟨e, b⟩ := x
  cases b <;> simp [letter, normSq_axisZ]

private lemma letter_ne_zero (h0 : s ^ 2 + t ^ 2 ≠ 0) (x : Fin 3 × Bool) : letter s t x ≠ 0 := by
  intro h; have := congrArg normSq h; rw [normSq_letter, map_zero] at this; exact h0 this

private lemma letter_mul_lconj (x : Fin 3 × Bool) :
    letter s t x * letter s t (lconj x) = Quaternion.coe (s ^ 2 + t ^ 2) := by
  rw [← star_letter, self_mul_star, normSq_letter]

private lemma cls_intCast {n : ℤ} (hn : n ≠ 0) : cls (Quaternion.coe n) = 1 := by
  have : Quaternion.coe n = n • (1 : ℍ[ℤ]) := by ext <;> simp
  rw [this, cls_smul hn, cls_one]

private lemma cls_letter_mul_lconj (h0 : s ^ 2 + t ^ 2 ≠ 0) (x : Fin 3 × Bool) :
    cls (letter s t x) * cls (letter s t (lconj x)) = 1 := by
  rw [← cls_mul (letter_ne_zero h0 x) (letter_ne_zero h0 _), letter_mul_lconj, cls_intCast h0]

private lemma toQ_letter (e : Fin 3) (b : Bool) :
    toQ (letter s t (e, b)) = ((s : ℚ) : ℍ[ℚ]) + (((if b then t else -t : ℤ)) : ℚ) • axis e :=
  toQ_axisZ e s _

private lemma wordQ_cons (x : Fin 3 × Bool) (l : List (Fin 3 × Bool)) :
    wordQ s t (x :: l) = letter s t x * wordQ s t l := by simp [wordQ]

private lemma normSq_wordQ (l : List (Fin 3 × Bool)) :
    normSq (wordQ s t l) = (s ^ 2 + t ^ 2) ^ l.length := by
  induction l with
  | nil => simp [wordQ]
  | cons x l ih => rw [wordQ_cons, map_mul, normSq_letter, ih, List.length_cons, pow_succ]; ring

private lemma wordQ_ne_zero (h0 : s ^ 2 + t ^ 2 ≠ 0) (l : List (Fin 3 × Bool)) :
    wordQ s t l ≠ 0 := by
  intro h; have := normSq_wordQ (s := s) (t := t) l; rw [h, map_zero] at this
  exact absurd this.symm (pow_ne_zero _ h0)

private lemma cls_wordQ_cons (h0 : s ^ 2 + t ^ 2 ≠ 0) (x : Fin 3 × Bool)
    (l : List (Fin 3 × Bool)) :
    cls (wordQ s t (x :: l)) = cls (letter s t x) * cls (wordQ s t l) := by
  rw [wordQ_cons, cls_mul (letter_ne_zero h0 x) (wordQ_ne_zero h0 l)]

/-! ### Reduction modulo `p` -/

private lemma red_mul (a b : ℍ[ℤ]) : red p (a * b) = red p a * red p b := by
  ext <;> simp [red] <;> ring

private lemma red_add (a b : ℍ[ℤ]) : red p (a + b) = red p a + red p b := by
  ext <;> simp [red]

private lemma red_intCast (n : ℤ) : red p (Quaternion.coe n) = Quaternion.coe (n : ZMod p) := by
  ext <;> simp [red]

private lemma red_smul (n : ℤ) (q : ℍ[ℤ]) : red p (n • q) = (n : ZMod p) • red p q := by
  ext <;> simp [red]

private lemma red_letter_re (x : Fin 3 × Bool) : (red p (letter s t x)).re = (s : ZMod p) := by
  obtain ⟨e, b⟩ := x
  fin_cases e <;> simp [red, letter, axisZ]

private lemma red_letter_mul_lconj (hst : s ^ 2 + t ^ 2 = p) (x : Fin 3 × Bool) :
    red p (letter s t (lconj x)) * red p (letter s t x) = 0 := by
  have h := letter_mul_lconj (s := s) (t := t) (lconj x)
  rw [lconj_lconj, hst] at h
  rw [← red_mul, h, red_intCast, Int.cast_natCast, ZMod.natCast_self, Quaternion.coe_zero]

/-- The Euclidean inner product of two integer quaternions. -/
private def dotZ (u v : ℍ[ℤ]) : ℤ := u.re * v.re + u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK

private lemma star_mul_add_star_mul (u v : ℍ[ℤ]) :
    star v * u + star u * v = Quaternion.coe (2 * dotZ u v) := by
  ext <;> simp [dotZ] <;> ring

private lemma dot_letter_conj (e : Fin 3) (b : Bool) :
    dotZ (letter s t (e, b)) (letter s t (e, !b)) = s ^ 2 - t ^ 2 := by
  fin_cases e <;> cases b <;> simp [letter, axisZ, dotZ] <;> ring

private lemma dot_letter_ne {e e' : Fin 3} (h : e ≠ e') (b b' : Bool) :
    dotZ (letter s t (e, b)) (letter s t (e', b')) = s ^ 2 := by
  revert h
  fin_cases e <;> fin_cases e' <;> cases b <;> cases b' <;> simp [letter, axisZ, dotZ] <;> ring

private lemma dot_not_dvd (hp : p.Prime) (hp4 : p % 4 = 1) (hst : s ^ 2 + t ^ 2 = p)
    (u v : Fin 3 × Bool) (h : u ≠ v) : ¬ (p : ℤ) ∣ 2 * dotZ (letter s t u) (letter s t v) := by
  obtain ⟨e, b⟩ := u
  obtain ⟨e', b'⟩ := v
  by_cases he : e = e'
  · subst he
    have hb : b' = !b := by cases b <;> cases b' <;> simp_all
    subst hb
    rw [dot_letter_conj]; exact not_dvd_two_mul_sub hp hp4 hst
  · rw [dot_letter_ne he]; exact not_dvd_two_mul_sq hp hp4 hst

/-- A reduced word does not vanish modulo `p`, and it is killed on the left by the conjugate of its
first letter. -/
private lemma red_wordQ [Fact p.Prime] (hp4 : p % 4 = 1) (hst : s ^ 2 + t ^ 2 = p)
    (x : Fin 3 × Bool) (l : List (Fin 3 × Bool)) (hl : Reduced (x :: l)) :
    red p (wordQ s t (x :: l)) ≠ 0 ∧ red p (letter s t (lconj x)) * red p (wordQ s t (x :: l)) =
      0 := by
  have hp : p.Prime := Fact.out
  have hs : (s : ZMod p) ≠ 0 := fun h =>
    not_dvd_left_of_sq_add_sq hp hst ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp h)
  induction l generalizing x with
  | nil =>
    have hw : wordQ s t [x] = letter s t x := by simp [wordQ]
    refine ⟨fun h => ?_, ?_⟩
    · have h1 := congrArg QuaternionAlgebra.re h
      rw [hw, red_letter_re, Quaternion.re_zero] at h1
      exact hs h1
    · rw [hw]; exact red_letter_mul_lconj hst x
  | cons y l ih =>
    have hl' := List.isChain_cons_cons.mp hl
    obtain ⟨hW, hW0⟩ := ih y hl'.2
    rw [wordQ_cons, red_mul]
    refine ⟨fun h0 => hW ?_, by rw [← mul_assoc, red_letter_mul_lconj hst, zero_mul]⟩
    have hxy : x ≠ lconj y := fun h => hl'.1 (by rw [h, lconj_lconj])
    have key := congrArg (red p) (star_mul_add_star_mul (letter s t x) (letter s t (lconj y)))
    rw [red_add, red_mul, red_mul, red_intCast] at key
    have h3 : Quaternion.coe ((2 * dotZ (letter s t x) (letter s t (lconj y)) : ℤ) : ZMod p) *
        red p (wordQ s t (y :: l)) = 0 := by
      rw [← key, add_mul, mul_assoc, mul_assoc, h0, hW0, mul_zero, mul_zero, add_zero]
    have hc : ((2 * dotZ (letter s t x) (letter s t (lconj y)) : ℤ) : ZMod p) ≠ 0 := fun hc =>
      dot_not_dvd hp hp4 hst x (lconj y) hxy ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc)
    exact coe_mul_eq_zero hc h3

/-! ### Integer rotations permute the letters -/

private lemma int_unit_vector {a b c : ℤ} (h : a * a + b * b + c * c = 1) :
    (a = 1 ∨ a = -1) ∧ b = 0 ∧ c = 0 ∨ a = 0 ∧ (b = 1 ∨ b = -1) ∧ c = 0 ∨
      a = 0 ∧ b = 0 ∧ (c = 1 ∨ c = -1) := by
  have ha : a * a ≤ 1 := by nlinarith [mul_self_nonneg b, mul_self_nonneg c]
  have hb : b * b ≤ 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg c]
  have hc : c * c ≤ 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  have ha1 : -1 ≤ a := by nlinarith
  have ha2 : a ≤ 1 := by nlinarith
  have hb1 : -1 ≤ b := by nlinarith
  have hb2 : b ≤ 1 := by nlinarith
  have hc1 : -1 ≤ c := by nlinarith
  have hc2 : c ≤ 1 := by nlinarith
  interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all

/-- For a primitive `q` whose norm is a power of `2`, conjugation by `q` maps each coordinate axis
to a coordinate axis, up to sign. -/
private lemma conj_axis_of_two {q : ℍ[ℤ]} (hq : Primitive q)
    (h2 : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ normSq q → ℓ ∈ ({2} : Set ℕ)) (b : Fin 3) :
    ∃ r : Fin 3, ∃ σ : Bool, toQ q * axis b = (if σ then (1 : ℚ) else -1) • axis r * toQ q := by
  have hq0 : toQ q ≠ 0 := toQ_eq_zero.not.mpr (primitive_ne_zero hq)
  have hL : lcd (rotOf (toQ q)) = 1 := by
    by_contra hne
    obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd hne
    have h' := (prime_dvd_lcd_iff hq hℓ).mp hℓd
    exact h'.1 (h2 ℓ hℓ h'.2)
  have hint : ∀ r, (((rotOf (toQ q) r b).num : ℤ) : ℚ) = rotOf (toQ q) r b := fun r => by
    have hden := den_dvd_lcd (rotOf (toQ q)) r b
    rw [hL, Nat.dvd_one] at hden
    exact Rat.coe_int_num_of_den_eq_one hden
  have hre : ∀ a : ℍ[ℚ], (a * axis b * star a).re = 0 := fun a => by
    fin_cases b <;> simp [axis] <;> ring
  have hcol : rotOf (toQ q) 0 b * rotOf (toQ q) 0 b + rotOf (toQ q) 1 b * rotOf (toQ q) 1 b +
      rotOf (toQ q) 2 b * rotOf (toQ q) 2 b = 1 := by
    have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℚ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp (rotOf_mem hq0)).1
    have h' := congrFun (congrFun h b) b
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.one_apply_eq] at h'
    exact h'
  rw [← hint 0, ← hint 1, ← hint 2] at hcol
  have hcolZ : (rotOf (toQ q) 0 b).num * (rotOf (toQ q) 0 b).num +
      (rotOf (toQ q) 1 b).num * (rotOf (toQ q) 1 b).num +
      (rotOf (toQ q) 2 b).num * (rotOf (toQ q) 2 b).num = 1 := by exact_mod_cast hcol
  have hv : toQ q * axis b * (toQ q)⁻¹ =
      ⟨0, rotOf (toQ q) 0 b, rotOf (toQ q) 1 b, rotOf (toQ q) 2 b⟩ := by
    have hinv : (toQ q)⁻¹ = (normSq (toQ q))⁻¹ • star (toQ q) := rfl
    ext
    · change (toQ q * axis b * (toQ q)⁻¹).re = 0
      rw [hinv, mul_smul_comm, Quaternion.re_smul, hre, smul_zero]
    · rfl
    · rfl
    · rfl
  have hmul : toQ q * axis b = (toQ q * axis b * (toQ q)⁻¹) * toQ q := by
    rw [inv_mul_cancel_right₀ hq0]
  rw [hmul, hv, ← hint 0, ← hint 1, ← hint 2]
  rcases int_unit_vector hcolZ with ⟨h0 | h0, h1, h2'⟩ | ⟨h0, h1 | h1, h2'⟩ | ⟨h0, h1, h2' | h2'⟩
  · exact ⟨0, true, by congr 1; ext <;> simp [axis, h0, h1, h2']⟩
  · exact ⟨0, false, by congr 1; ext <;> simp [axis, h0, h1, h2']⟩
  · exact ⟨1, true, by congr 1; ext <;> simp [axis, h0, h1, h2']⟩
  · exact ⟨1, false, by congr 1; ext <;> simp [axis, h0, h1, h2']⟩
  · exact ⟨2, true, by congr 1; ext <;> simp [axis, h0, h1, h2']⟩
  · exact ⟨2, false, by congr 1; ext <;> simp [axis, h0, h1, h2']⟩

/-- An integer rotation conjugates each letter to a letter. -/
private lemma conj_letter (h0 : s ^ 2 + t ^ 2 ≠ 0) {g : ProjQuat} (hg : g ∈ supportedOn {2})
    (x : Fin 3 × Bool) : ∃ x', g * cls (letter s t x) = cls (letter s t x') * g := by
  obtain ⟨q, hq, rfl⟩ := exists_rep g
  have h2 := (cls_mem_supportedOn_iff hq {2}).mp hg
  obtain ⟨e, b⟩ := x
  obtain ⟨r, σ, hrt⟩ := conj_axis_of_two hq h2 e
  refine ⟨(r, b == σ), ?_⟩
  have hq0 : toQ q ≠ 0 := toQ_eq_zero.not.mpr (primitive_ne_zero hq)
  have hl : ∀ x, toQ (letter s t x) ≠ 0 := fun x => toQ_eq_zero.not.mpr (letter_ne_zero h0 x)
  simp only [cls]
  rw [← clsQ_mul hq0 (hl _), ← clsQ_mul (hl _) hq0]
  congr 1
  rw [toQ_letter, toQ_letter, mul_add, add_mul, mul_smul_comm, hrt, smul_mul_assoc,
    smul_mul_assoc, smul_smul]
  congr 1
  · exact (Quaternion.coe_commutes _ _).symm
  · congr 1
    cases b <;> cases σ <;> simp

/-! ### The normal form -/

/-- The integer rotations together with the six letters. -/
private def gensL (s t : ℤ) : Set ProjQuat :=
  (supportedOn {2} : Set ProjQuat) ∪ {g | ∃ x, g = cls (letter s t x)}

private lemma gensL_inv {a : ProjQuat} (ha : a ∈ gensL s t) : a⁻¹ ∈ gensL s t := by
  rcases ha with ha | ⟨x, rfl⟩
  · exact Or.inl (inv_mem ha)
  · exact Or.inr ⟨lconj x, by rw [← star_letter, cls_star]⟩

private lemma nf_mul_left (h0 : s ^ 2 + t ^ 2 ≠ 0) {a : ProjQuat} (ha : a ∈ gensL s t) {y :
    ProjQuat}
    (hy : ∃ g ∈ supportedOn {2}, ∃ l, Reduced l ∧ y = g * cls (wordQ s t l)) :
    ∃ g ∈ supportedOn {2}, ∃ l, Reduced l ∧ a * y = g * cls (wordQ s t l) := by
  obtain ⟨g, hg, l, hl, rfl⟩ := hy
  rcases ha with ha | ⟨x, rfl⟩
  · exact ⟨a * g, mul_mem ha hg, l, hl, (mul_assoc _ _ _).symm⟩
  obtain ⟨x', hx'⟩ := conj_letter h0 (inv_mem hg) x
  have hcomm : cls (letter s t x) * g = g * cls (letter s t x') := by
    calc cls (letter s t x) * g = g * (g⁻¹ * cls (letter s t x)) * g := by group
      _ = g * (cls (letter s t x') * g⁻¹) * g := by rw [hx']
      _ = g * cls (letter s t x') := by group
  refine ⟨g, hg, ?_⟩
  rcases l with _ | ⟨z, l'⟩
  · refine ⟨[x'], List.IsChain.singleton _, ?_⟩
    rw [← mul_assoc, hcomm, mul_assoc]
    simp [wordQ, cls_one]
  · by_cases hz : z = lconj x'
    · refine ⟨l', (List.isChain_cons.mp hl).2, ?_⟩
      rw [← mul_assoc, hcomm, mul_assoc, cls_wordQ_cons h0, hz,
        ← mul_assoc (cls (letter s t x')), cls_letter_mul_lconj h0, one_mul]
    · refine ⟨x' :: z :: l', List.isChain_cons_cons.mpr ⟨hz, hl⟩, ?_⟩
      rw [← mul_assoc, hcomm, mul_assoc, cls_wordQ_cons h0 x' (z :: l')]

private lemma normal_form (h0 : s ^ 2 + t ^ 2 ≠ 0) {h : ProjQuat} (hh :
    h ∈ Subgroup.closure (gensL s t)) :
    ∃ g ∈ supportedOn {2}, ∃ l, Reduced l ∧ h = g * cls (wordQ s t l) := by
  induction hh using Subgroup.closure_induction_left with
  | one => exact ⟨1, one_mem _, [], List.IsChain.nil, by simp [wordQ, cls_one]⟩
  | mul_left a ha y _ ih => exact nf_mul_left h0 ha ih
  | inv_mul_cancel a ha y _ ih => exact nf_mul_left h0 (gensL_inv ha) ih

/-! ### Axis elements with norm `2^a p^b` are words -/

private lemma axisZ_mul (e : Fin 3) (a b c d : ℤ) :
    axisZ e a b * axisZ e c d = axisZ e (a * c - b * d) (a * d + b * c) := by
  fin_cases e <;> ext <;> simp [axisZ] <;> ring

private lemma sq_add_sq_zmod [Fact p.Prime] (hst : (s : ZMod p) ^ 2 + (t : ZMod p) ^ 2 = 0)
    (hs : (s : ZMod p) ≠ 0) {a b : ZMod p} (h : a ^ 2 + b ^ 2 = 0) :
    ((s : ZMod p) * a + t * b = 0 ∧ (s : ZMod p) * b - t * a = 0) ∨
      ((s : ZMod p) * a - t * b = 0 ∧ (s : ZMod p) * b + t * a = 0) := by
  have hprod : ((s : ZMod p) * a + t * b) * ((s : ZMod p) * a - t * b) = 0 := by
    linear_combination (s : ZMod p) ^ 2 * h - b ^ 2 * hst
  rcases mul_eq_zero.mp hprod with hA | hB
  · have e : (s : ZMod p) * ((s : ZMod p) * b - t * a) = 0 := by
      linear_combination b * hst - (t : ZMod p) * hA
    exact Or.inl ⟨hA, (mul_eq_zero.mp e).resolve_left hs⟩
  · have e : (s : ZMod p) * ((s : ZMod p) * b + t * a) = 0 := by
      linear_combination b * hst + (t : ZMod p) * hB
    exact Or.inr ⟨hB, (mul_eq_zero.mp e).resolve_left hs⟩

private lemma axis_descent (hp : p.Prime) (hst : s ^ 2 + t ^ 2 = p) (e : Fin 3) :
    ∀ n : ℕ, ∀ a b : ℤ, (a ^ 2 + b ^ 2).natAbs = n → a ^ 2 + b ^ 2 ≠ 0 →
      (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ a ^ 2 + b ^ 2 → ℓ = 2 ∨ ℓ = p) →
      cls (axisZ e a b) ∈ Subgroup.closure (gensL s t) := by
  have := Fact.mk hp
  have h0 : s ^ 2 + t ^ 2 ≠ 0 := by rw [hst]; exact_mod_cast hp.ne_zero
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs : (s : ZMod p) ≠ 0 := fun h =>
    not_dvd_left_of_sq_add_sq hp hst ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp h)
  have hst' := intCast_sq_add_sq hst
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih a b hn hN hT
  have hne : axisZ e a b ≠ 0 := by
    intro h; apply hN; rw [← normSq_axisZ e, h, map_zero]
  by_cases hpd : (p : ℤ) ∣ a ^ 2 + b ^ 2
  · have hz : ((a ^ 2 + b ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
    push_cast at hz
    have hcast : ∀ w : ℤ, (w : ZMod p) = 0 → (p : ℤ) ∣ w := fun w hw =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd w p).mp hw
    obtain ⟨a', b', σ, hfac, hnorm⟩ : ∃ a' b' : ℤ, ∃ σ : Bool,
        axisZ e a b = axisZ e a' b' * letter s t (e, σ) ∧
          a ^ 2 + b ^ 2 = p * (a' ^ 2 + b' ^ 2) := by
      rcases sq_add_sq_zmod hst' hs hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨a', ha'⟩ := hcast (s * a + t * b) (by push_cast; exact h1)
        obtain ⟨b', hb'⟩ := hcast (s * b - t * a) (by push_cast; exact h2)
        refine ⟨a', b', true, ?_, ?_⟩
        · change axisZ e a b = axisZ e a' b' * axisZ e s t
          rw [axisZ_mul]
          congr 1
          · apply mul_left_cancel₀ hp0; linear_combination s * ha' - t * hb' - a * hst
          · apply mul_left_cancel₀ hp0; linear_combination t * ha' + s * hb' - b * hst
        · apply mul_left_cancel₀ hp0
          linear_combination (s * a + t * b + p * a') * ha' + (s * b - t * a + p * b') * hb' -
            (a ^ 2 + b ^ 2) * hst
      · obtain ⟨a', ha'⟩ := hcast (s * a - t * b) (by push_cast; exact h1)
        obtain ⟨b', hb'⟩ := hcast (s * b + t * a) (by push_cast; exact h2)
        refine ⟨a', b', false, ?_, ?_⟩
        · change axisZ e a b = axisZ e a' b' * axisZ e s (-t)
          rw [axisZ_mul]
          congr 1
          · apply mul_left_cancel₀ hp0; linear_combination s * ha' + t * hb' - a * hst
          · apply mul_left_cancel₀ hp0; linear_combination (-t) * ha' + s * hb' - b * hst
        · apply mul_left_cancel₀ hp0
          linear_combination (s * a - t * b + p * a') * ha' + (s * b + t * a + p * b') * hb' -
            (a ^ 2 + b ^ 2) * hst
    have hN' : a' ^ 2 + b' ^ 2 ≠ 0 := by intro h0'; apply hN; rw [hnorm, h0', mul_zero]
    have hpos : 0 < (a' ^ 2 + b' ^ 2).natAbs := Int.natAbs_pos.mpr hN'
    have hlt : (a' ^ 2 + b' ^ 2).natAbs < n := by
      rw [← hn, hnorm, Int.natAbs_mul, Int.natAbs_natCast]
      have := hp.two_le
      nlinarith
    have hmem := ih _ hlt a' b' rfl hN'
      (fun ℓ hℓ hd => hT ℓ hℓ (by rw [hnorm]; exact hd.mul_left _))
    have hne' : axisZ e a' b' ≠ 0 := by
      intro h; apply hN'; rw [← normSq_axisZ e, h, map_zero]
    rw [hfac, cls_mul hne' (letter_ne_zero h0 _)]
    exact mul_mem hmem (Subgroup.subset_closure (Or.inr ⟨_, rfl⟩))
  · refine Subgroup.subset_closure (Or.inl (show cls (axisZ e a b) ∈ supportedOn {2} from
      cls_mem_supportedOn hne fun ℓ hℓ hd => ?_))
    rw [normSq_axisZ] at hd
    rcases hT ℓ hℓ hd with h | h
    · exact h
    · rw [h] at hd; exact absurd hd hpd

/-- A primitive representative of an element of `torus e` is an axis element. -/
private lemma eq_axisZ_of_mem_torus {e : Fin 3} {q : ℍ[ℤ]} (hq : q ≠ 0) (hU : cls q ∈ torus e) :
    ∃ a b : ℤ, q = axisZ e a b := by
  obtain ⟨α, β, hne, hαβ⟩ := (mem_torus_iff e _).mp hU
  have hq' : toQ q ≠ 0 := toQ_eq_zero.not.mpr hq
  obtain ⟨c, hc0, hc⟩ := (clsQ_eq_clsQ_iff hq' hne).mp hαβ
  fin_cases e
  · have h2 : q.imJ = 0 := by
      simpa [axis, toQ, hc0] using congrArg QuaternionAlgebra.imJ hc
    have h3 : q.imK = 0 := by
      simpa [axis, toQ, hc0] using congrArg QuaternionAlgebra.imK hc
    exact ⟨q.re, q.imI, by ext <;> simp [axisZ, h2, h3]⟩
  · have h1 : q.imI = 0 := by
      simpa [axis, toQ, hc0] using congrArg QuaternionAlgebra.imI hc
    have h3 : q.imK = 0 := by
      simpa [axis, toQ, hc0] using congrArg QuaternionAlgebra.imK hc
    exact ⟨q.re, q.imJ, by ext <;> simp [axisZ, h1, h3]⟩
  · have h1 : q.imI = 0 := by
      simpa [axis, toQ, hc0] using congrArg QuaternionAlgebra.imI hc
    have h2 : q.imJ = 0 := by
      simpa [axis, toQ, hc0] using congrArg QuaternionAlgebra.imJ hc
    exact ⟨q.re, q.imK, by ext <;> simp [axisZ, h1, h2]⟩

end Letters

/-! ### The subgroup `primeAxisGroup p` and the criterion -/

/-- The subgroup of `SO(3, ℚ)` generated by the integer rotations and the rotations about the
coordinate axes whose least common denominator is a power of `p`. -/
def primeAxisGroup (p : ℕ) : Subgroup SO3 :=
  Subgroup.closure ({R : SO3 | (∃ b, R ∈ axisRot b) ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ lcd R → ℓ = p} ∪
    {R : SO3 | lcd R = 1})

section Criterion

variable {p : ℕ} {s t : ℤ}

/-- `primeAxisGroup p` lies in the group of all products of axis rotations. -/
private lemma primeAxisGroup_le_closure (p : ℕ) :
    primeAxisGroup p ≤ Subgroup.closure (⋃ b, axisRot b) := by
  rw [primeAxisGroup, Subgroup.closure_le]
  rintro R (⟨⟨b, hb⟩, -⟩ | h)
  · exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨b, hb⟩)
  · refine (mem_closure_axisRot_iff R).1.mpr fun l hl hd => ?_
    rw [show lcd (R : Matrix (Fin 3) (Fin 3) ℚ) = 1 from h, Nat.dvd_one] at hd
    exact absurd hd hl.one_lt.ne'

/-- A rotation of prime denominator `p` in `primeAxisGroup p` forces `p ≡ 1 (mod 4)`. -/
private lemma mod_four_of_mem (hp : p.Prime) {R : SO3}
    (h : lcd (R : Matrix (Fin 3) (Fin 3) ℚ) = p) (hR : R ∈ primeAxisGroup p) : p % 4 = 1 :=
  (mem_closure_axisRot_iff R).1.mp (primeAxisGroup_le_closure p hR) p hp (by rw [h])

private lemma primeAxisGroup_le (hp : p.Prime) (hst : s ^ 2 + t ^ 2 = p) :
    primeAxisGroup p ≤ (Subgroup.closure (gensL s t)).map rot := by
  rw [primeAxisGroup, Subgroup.closure_le]
  rintro R hR
  obtain ⟨x, rfl⟩ := rot_surjective R
  refine ⟨x, ?_, rfl⟩
  rcases hR with ⟨⟨b, hb⟩, hpow⟩ | h1
  · have hxU : x ∈ torus b := (rot_mem_axisRot_iff x b).mp hb
    have hx : x ∈ supportedOn {2, p} :=
      (mem_supportedOn_iff_lcd (by simp) x).mpr fun ℓ hℓ hd => by simp [hpow ℓ hℓ hd]
    obtain ⟨q, hq, rfl⟩ := exists_rep x
    obtain ⟨a, c, rfl⟩ := eq_axisZ_of_mem_torus (primitive_ne_zero hq) hxU
    have hT := (cls_mem_supportedOn_iff hq _).mp hx
    rw [normSq_axisZ] at hT
    have hN : a ^ 2 + c ^ 2 ≠ 0 := by
      rw [← normSq_axisZ b]; exact normSq_ne_zero.mpr (primitive_ne_zero hq)
    exact axis_descent hp hst b _ a c rfl hN fun ℓ hℓ hd => by simpa using hT ℓ hℓ hd
  · refine Subgroup.subset_closure (Or.inl (show x ∈ supportedOn {2} from ?_))
    refine (mem_supportedOn_iff_lcd (by simp) x).mpr fun ℓ hℓ hd => ?_
    rw [show lcd (rot x : Matrix (Fin 3) (Fin 3) ℚ) = 1 from h1, Nat.dvd_one] at hd
    exact absurd hd hℓ.one_lt.ne'

/-- If a primitive `y` with `p ∥ N(y)` is not killed modulo `p` by any letter, then `R_y` is not in
`primeAxisGroup p`. -/
private theorem not_mem_primeAxisGroup (hp : p.Prime) (hp4 : p % 4 = 1) (hst : s ^ 2 + t ^ 2 = p)
    {y : ℍ[ℤ]} (hy : Primitive y) {k : ℤ} (hNy : normSq y = p * k) (hk : ¬ (p : ℤ) ∣ k)
    (hline : ∀ u, red p y * red p (letter s t u) ≠ 0) : rot (cls y) ∉ primeAxisGroup p := by
  have := Fact.mk hp
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h0 : s ^ 2 + t ^ 2 ≠ 0 := by rw [hst]; exact_mod_cast hp.ne_zero
  have hpcast : ((p : ℤ) : ZMod p) = 0 := by simp
  intro hmem
  obtain ⟨g, hg, l, hl, hgl⟩ :=
    normal_form h0 ((Subgroup.mem_map_iff_mem rot_injective).mp (primeAxisGroup_le hp hst hmem))
  obtain ⟨z, hz, rfl, hTz⟩ := hg
  have hzp : ¬ (p : ℤ) ∣ normSq z := fun h => by
    have h2 := hTz p hp h
    rw [Set.mem_singleton_iff] at h2
    omega
  have hzw : z * wordQ s t l ≠ 0 := mul_ne_zero hz (wordQ_ne_zero h0 l)
  rw [← cls_mul hz (wordQ_ne_zero h0 l)] at hgl
  obtain ⟨c, -, hc⟩ := (clsQ_eq_clsQ_iff (toQ_eq_zero.not.mpr (primitive_ne_zero hy))
    (toQ_eq_zero.not.mpr hzw)).mp hgl
  obtain ⟨n, hn⟩ := eq_intCast_of_primitive hy hc
  have hnorm : normSq z * (p : ℤ) ^ l.length = n ^ 2 * (p * k) := by
    have := congrArg normSq hn
    rwa [map_mul, normSq_wordQ, hst, normSq_smul, hNy] at this
  -- `red z` is invertible modulo `p`
  have hred_cancel : ∀ W : ℍ[ZMod p], red p z * W = 0 → W = 0 := by
    intro W hW
    have hzz : red p (star z) * red p z = Quaternion.coe ((normSq z : ℤ) : ZMod p) := by
      rw [← red_mul, star_mul_self, red_intCast]
    have hcz : ((normSq z : ℤ) : ZMod p) ≠ 0 := fun h =>
      hzp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
    refine coe_mul_eq_zero hcz ?_
    rw [← hzz, mul_assoc, hW, mul_zero]
  have hnil : l ≠ [] := by
    rintro rfl
    rw [List.length_nil, pow_zero, mul_one] at hnorm
    exact hzp ⟨n ^ 2 * k, by rw [hnorm]; ring⟩
  have hpn : ¬ (p : ℤ) ∣ n := by
    rintro ⟨n', rfl⟩
    obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hnil
    have h0' : red p z * red p (wordQ s t (x :: l')) = 0 := by
      rw [← red_mul, hn, red_smul, Int.cast_mul, hpcast, zero_mul, zero_smul]
    exact (red_wordQ hp4 hst x l' hl).1 (hred_cancel _ h0')
  rcases l with _ | ⟨x, _ | ⟨x2, l''⟩⟩
  · exact hnil rfl
  · -- one letter: the letter's conjugate kills `y` modulo `p`
    have hnp : ((n : ℤ) : ZMod p) ≠ 0 := fun h =>
      hpn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
    have hw : wordQ s t [x] = letter s t x := by simp [wordQ]
    rw [hw] at hn
    have h1 : red p (n • y) * red p (letter s t (lconj x)) = 0 := by
      rw [← hn, red_mul, mul_assoc, ← red_mul (letter s t x), letter_mul_lconj, hst, red_intCast,
        hpcast, Quaternion.coe_zero, mul_zero]
    rw [red_smul, smul_mul_assoc, ← Quaternion.coe_mul_eq_smul] at h1
    exact hline (lconj x) (coe_mul_eq_zero hnp h1)
  · -- two or more letters: `p ∣ n`
    apply hpn
    simp only [List.length_cons] at hnorm
    have h' : normSq z * (p : ℤ) ^ (l''.length + 1) = n ^ 2 * k := by
      apply mul_right_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
      linear_combination hnorm
    have hdvd : (p : ℤ) ∣ n ^ 2 * k := by
      rw [← h']; exact dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero _)) _
    rcases hpZ.dvd_or_dvd hdvd with h | h
    · exact hpZ.dvd_of_dvd_pow h
    · exact absurd h hk

end Criterion

private lemma red_eq_zero {p : ℕ} {q : ℍ[ℤ]} (h : red p q = 0) : ∃ w : ℍ[ℤ], q = (p : ℤ) • w := by
  have h0 := congrArg QuaternionAlgebra.re h; have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h; have h3 := congrArg QuaternionAlgebra.imK h
  have dv : ∀ x : ℤ, (x : ZMod p) = 0 → (p : ℤ) ∣ x := fun x hx =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
  exact exists_smul_of_dvd (dv _ h0) (dv _ h1) (dv _ h2) (dv _ h3)

/-- **Which rotations with prime denominator one prime of axis rotations reaches.**  Let `p` be a
prime and `y` a primitive integer quaternion whose rotation `R_y` has least common denominator `p`.
Then `R_y` is a product of integer rotations and of rotations about the coordinate axes with
denominators powers of `p` if and only if `y` has a right factor of norm `p` on a coordinate axis.
For `p ≡ 3 (mod 4)` both sides are false, and `p = 2` is excluded because the least common
denominator is odd. -/
theorem mem_primeAxisGroup_iff {p : ℕ} (hp : p.Prime) {y : ℍ[ℤ]}
    (hy : Primitive y) (hlcd : lcd (rot (cls y) : Matrix (Fin 3) (Fin 3) ℚ) = p) :
    rot (cls y) ∈ primeAxisGroup p ↔
      ∃ w : ℍ[ℤ], ∃ e : Fin 3, ∃ a b : ℤ, a ^ 2 + b ^ 2 = p ∧ y = w * axisZ e a b := by
  have := Fact.mk hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2 : p % 2 = 1 := prime_dvd_lcd_odd (R := rot (cls y)) hp (by rw [hlcd])
  have hp4 : rot (cls y) ∈ primeAxisGroup p → p % 4 = 1 := mod_four_of_mem hp hlcd
  have hodd : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd two_pos h
    have := hp.two_le
    omega
  rw [rot_cls (primitive_ne_zero hy)] at hlcd
  obtain ⟨-, k, -, hk⟩ := lcd_rotOf hy
  rw [hlcd] at hk
  have hN : normSq y = p * 2 ^ k := by rw [hk, mul_comm]
  constructor
  · intro hmem
    replace hp4 := hp4 hmem
    obtain ⟨s, t, hst⟩ : ∃ s t : ℤ, s ^ 2 + t ^ 2 = p := by
      obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
      exact ⟨a, b, by exact_mod_cast hab⟩
    have hpk : ¬ (p : ℤ) ∣ 2 ^ k := fun h => by
      have h' : p ∣ 2 ^ k := by exact_mod_cast h
      exact hodd (hp.dvd_of_dvd_pow h')
    by_contra hno
    refine not_mem_primeAxisGroup hp hp4 hst hy hN hpk (fun u hu => hno ?_) hmem
    rw [← red_mul] at hu
    obtain ⟨w, hw⟩ := red_eq_zero hu
    refine ⟨w, u.1, s, (if (lconj u).2 then t else -t), ?_, ?_⟩
    · split_ifs <;> simpa using hst
    · have h1 : (p : ℤ) • y = (p : ℤ) • (w * letter s t (lconj u)) := by
        rw [← smul_mul_assoc, ← hw, mul_assoc, letter_mul_lconj, hst, Quaternion.mul_coe_eq_smul]
      exact smul_cancel hp0 h1
  · rintro ⟨w, e, a, b, hab, rfl⟩
    have hy0 := primitive_ne_zero hy
    have hw0 : w ≠ 0 := left_ne_zero_of_mul hy0
    have hz0 : axisZ e a b ≠ 0 := right_ne_zero_of_mul hy0
    rw [map_mul, normSq_axisZ, hab, mul_comm] at hN
    have hNw : normSq w = 2 ^ k := mul_left_cancel₀ hp0 hN
    rw [cls_mul hw0 hz0, map_mul]
    refine Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ?_))
      (Subgroup.subset_closure (Or.inl ⟨⟨e, ?_⟩, ?_⟩))
    · have h2 : cls w ∈ supportedOn {2} := cls_mem_supportedOn hw0 fun l hl hd => by
        rw [hNw] at hd
        have hd' : l ∣ 2 ^ k := by exact_mod_cast hd
        exact (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow hd')
      change lcd (rot (cls w) : Matrix (Fin 3) (Fin 3) ℚ) = 1
      by_contra hne
      obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd hne
      have h3 : l = 2 := (mem_supportedOn_iff_lcd (by simp) _).mp h2 l hl hd
      have h4 := prime_dvd_lcd_odd hl hd
      omega
    · exact (rot_mem_axisRot_iff _ e).mpr (cls_axisZ_mem e a b)
    · intro l hl hd
      have h2 : cls (axisZ e a b) ∈ supportedOn {2, p} := cls_mem_supportedOn hz0 fun l hl hd => by
        rw [normSq_axisZ, hab] at hd
        have hd' : l ∣ p := by exact_mod_cast hd
        exact Or.inr ((Nat.prime_dvd_prime_iff_eq hl hp).mp hd')
      rcases (mem_supportedOn_iff_lcd (by simp) _).mp h2 l hl hd with h | h
      · have h4 := prime_dvd_lcd_odd hl hd
        omega
      · exact h

end D5.S3.Geometry.Rotations.RationalAxisProducts.SinglePrimeWords
