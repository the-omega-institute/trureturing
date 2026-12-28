/- GID: D5/S3/Arith/CyclotomicFields/PrimaryGoldenRamification
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/PrimaryGoldenRamification
   mirror-E: none(waiver:affine-ramification-arithmetic)
   anchors: []
   utility: none
   digest: Literal affine normality coordinates and discriminant inversion for the primary golden radical tower. -/

import Mathlib.Tactic

namespace D5.S3.Arith.CyclotomicFields.PrimaryGoldenRamification

section Affine

variable {R : Type*} [CommRing R]

/-- Affine coordinates (translation, multiplier), with multiplication from composition. -/
def affineMul (x y : R × R) : R × R :=
  (x.1 + x.2 * y.1, x.2 * y.2)

/-- Scaling a coordinate by two and cancelling its original affine map
extracts the translation, without dividing by a wild group order. -/
theorem scale_two_commutator (b c ci : R) (hc : c * ci = 1) :
    affineMul (2*b,c) (-ci*b,ci) = (b,1) := by
  unfold affineMul
  congr 1
  · calc
      2*b + c * (-ci*b) = 2*b-(c*ci)*b := by ring
      _ = b := by rw [hc]; ring

/-- Translating by one, then cancelling the original multiplier, yields
the stated translation. This is the normality congruence on the multiplier. -/
theorem translated_multiplier_commutator (c ci : R) (hc : c * ci = 1) :
    affineMul (1-c,c) (0,ci) = (1-c,1) := by
  simp [affineMul, hc]

/-- Predicate form of the exact normal affine coordinate splitting; the
premises are explicit composition, inverse, and scaling conjugation closure. -/
theorem affine_coordinate_split
    (P : R × R → Prop)
    (hmul : ∀ x y, P x → P y → P (affineMul x y))
    (hinv : ∀ b c ci, c*ci=1 → P (b,c) → P (-ci*b,ci))
    (htwo : ∀ b c, P (b,c) → P (2*b,c))
    (b c ci : R) (hc : c*ci=1) :
    P (b,c) ↔ P (b,1) ∧ P (0,c) := by
  constructor
  · intro hb
    have hi := hinv b c ci hc hb
    have ht : P (b,1) := by
      have h := hmul (2*b,c) (-ci*b,ci) (htwo b c hb) hi
      rw [scale_two_commutator b c ci hc] at h
      exact h
    refine ⟨ht, ?_⟩
    have hneg := hinv b 1 1 (by ring) ht
    have h := hmul (-1*b,1) (b,c) hneg hb
    simpa [affineMul] using h
  · rintro ⟨ht,hr⟩
    simpa [affineMul] using hmul (b,1) (0,c) ht hr

/-- The multiplier of a normal affine predicate forces its translated
commutator into the translation predicate, with no divisibility assumption. -/
theorem multiplier_forces_translation
    (P : R × R → Prop)
    (hmul : ∀ x y, P x → P y → P (affineMul x y))
    (hinv : ∀ b c ci, c*ci=1 → P (b,c) → P (-ci*b,ci))
    (hconj : ∀ c, P (0,c) → P (1-c,c))
    (c ci : R) (hc : c*ci=1) (hp : P (0,c)) :
    P (1-c,1) := by
  have hi : P (0,ci) := by simpa using hinv 0 c ci hc hp
  have h := hmul (1-c,c) (0,ci) (hconj c hp) hi
  rwa [translated_multiplier_commutator c ci hc] at h

end Affine

open scoped BigOperators

section Arithmetic

/-- Triangular discriminant-row transform for the first j radical layers. -/
def discriminantRow (p : ℚ) (b : ℕ → ℚ) (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range j, (p-1)*p^i*b (i+1)

/-- Consecutive conductor-discriminant rows force the next upper break.
The literal local-field identification of these rows is a separate theorem. -/
theorem discriminant_row_inverts (p : ℚ) (hp : 1 < p)
    (b : ℕ → ℚ) (j : ℕ)
    (hprev : discriminantRow p b j = (j:ℚ)*p^j-(p^j-1))
    (hnext : discriminantRow p b (j+1) = ((j+1:ℕ):ℚ)*p^(j+1)-(p^(j+1)-1)) :
    b (j+1) = (j:ℚ) + 1/(p-1) := by
  unfold discriminantRow at hprev hnext
  rw [Finset.sum_range_succ, hprev] at hnext
  push_cast at hnext
  rw [pow_succ] at hnext
  have hs : p^j * ((p-1)*b (j+1)) =
      p^j * ((j:ℚ)*(p-1)+1) := by
    linear_combination hnext
  have hp0 : p ≠ 0 := by linarith
  have hx := mul_left_cancel₀ (pow_ne_zero j hp0) hs
  have hpm : p-1 ≠ 0 := by linarith
  have hsubtract : b (j+1)-(j:ℚ) = 1/(p-1) := by
    apply (eq_div_iff hpm).2
    linear_combination hx
  linarith

/-- Exact integer-interval contribution to the cyclotomic inverse
Herbrand map. -/
theorem cyclotomic_herbrand_prefix (p : ℚ) (j : ℕ) :
    (∑ i ∈ Finset.range j, (p-1)*p^i) = p^j-1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Reparametrization of the recovered fractional upper break into the
relative integral upper break. -/
theorem relative_radical_jump (p : ℚ) (hp : 1 < p) (j : ℕ) :
    (∑ i ∈ Finset.range j, (p-1)*p^i) +
      (p-1)*p^j*(1/(p-1)) = 2*p^j-1 := by
  rw [cyclotomic_herbrand_prefix]
  have hpm : p-1 ≠ 0 := by linarith
  field_simp [hpm]
  ring

/-- Closed geometric sum of the exact-order character conductor
contributions; formulated without a possibly zero denominator. -/
theorem relative_discriminant_closed (p : ℚ) (m : ℕ) :
    (p+1) * (∑ i ∈ Finset.range m, 2*(p-1)*p^(2*i)) =
      2*(p^(2*m)-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [show 2*(m+1) = 2*m+2 by omega, pow_add]
    ring

/-- Order-p^(j+1) character multiplicity times its conductor equals the
summand used in the closed relative discriminant. -/
theorem character_discriminant_summand (p : ℚ) (j : ℕ) :
    (p^(j+1)-p^j)*(2*p^j) = 2*(p-1)*p^(2*j) := by
  rw [pow_succ, show 2*j = j+j by omega, pow_add]
  ring

end Arithmetic

end D5.S3.Arith.CyclotomicFields.PrimaryGoldenRamification
