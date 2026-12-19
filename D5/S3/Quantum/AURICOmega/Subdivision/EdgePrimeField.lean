/- GID: D5/S3/Quantum/AURICOmega/Subdivision/EdgePrimeField
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/EdgePrimeField
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: In every field the vertices of the edge subdivision with constant 1 are exactly the images of the positive rationals, and in a field of characteristic p != 0 with 2 != 0 the vertices with constant 1/2 are exactly the images of the natural numbers other than -1. -/

import D5.S3.Quantum.AURICOmega.Subdivision.EdgeHalf
import D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization
import Mathlib.Data.ZMod.Basic

/-!
The vertices `EdgeVertex lam` of the edge subdivision are generated from the slope `1` by the
left map `t ↦ lam * t / (1 + lam * t)` and the right map `t ↦ 1 + t / lam`, with `x / 0 = 0`.

**The constant `1`.** `edgeVertex_one_iff_exists_rat`: in every field, a slope is a vertex with
constant `1` exactly when it is the image of a positive rational. A private lemma states the
equivalent form `t = a / b` with positive naturals `a`, `b` and `b ≠ 0` in the field. Its forward
direction is an induction on vertices: the root is `1 / 1`, the right map sends `a / b` to
`(a + b) / b`, and the left map sends `a / b` to `a / (a + b)` when `a + b ≠ 0` in the field and,
by division by zero, to `0 = (a + b) / 1` otherwise. Its backward direction makes `a / b` a vertex
over `ℚ` by the frozen `EdgeSubdivision.edgeVertex_one_iff` and carries it to the field by the
frozen `EdgeSpecialization.edgeVertex_of_specialization` with `A = ℤ`, `G = a` and `H = b`: two
integer polynomials with equal values at `1 : ℚ` have equal integer values at `1`, hence equal
values at `1` in the field. A positive rational `q` whose denominator vanishes in the field has
image `0`, which is also the image of the positive natural `q.den`.

**The constant `1/2` in positive characteristic.** `edgeVertex_half_iff_of_charP`: in a field of
characteristic `p ≠ 0` with `2 ≠ 0`, a slope is a vertex with constant `2⁻¹` exactly when it is
the image of a natural number and differs from `-1`. Both directions go through the frozen
`EdgeHalf.edgeVertex_half_iff`, which reads `t * j = 2 ^ k - j` with `0 < j < 2 ^ k`, that is
`(t + 1) * j = 2 ^ k`. Forward: `2 ^ k ≠ 0` forces `t ≠ -1` and `j ≠ 0`, and
`t = 2 ^ k / j - 1` is the image under `ZMod.castHom` of an element of `ZMod p`, hence of the
natural number representing it. Backward: for `t = n` with `n + 1 ≠ 0`, take `k = p` and for `j`
the natural number representing `2 ^ p / (n + 1)` in `ZMod p`; it is nonzero and below
`p < 2 ^ p`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.EdgePrimeField

open Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open D5.S3.Quantum.AURICOmega.Subdivision.EdgeHalf
open D5.S3.Quantum.AURICOmega.Subdivision.EdgeSpecialization

/-- In every field, a slope is a vertex with constant `1` exactly when it is `a / b` for positive
naturals `a` and `b` with `b ≠ 0` in the field. -/
private theorem edgeVertex_one_iff_exists_nat {F : Type*} [Field F] (t : F) :
    EdgeVertex (1 : F) t ↔ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (b : F) ≠ 0 ∧ t = a / b := by
  constructor
  · intro h
    induction h with
    | root => exact ⟨1, 1, one_pos, one_pos, by simp, by simp⟩
    | left _ ih =>
      obtain ⟨a, b, ha, hb, hbF, rfl⟩ := ih
      by_cases hab : ((a + b : ℕ) : F) = 0
      · -- the denominator `1 + a / b` vanishes and the left map gives `0 = (a + b) / 1`
        refine ⟨a + b, 1, by omega, one_pos, by simp, ?_⟩
        have hden : 1 + 1 * ((a : F) / b) = 0 := by
          rw [one_mul, ← div_self hbF, ← add_div, add_comm]
          push_cast at hab ⊢
          rw [hab, zero_div]
        rw [hden, div_zero, hab, zero_div]
      · -- the generic case: the left child of `a / b` is `a / (a + b)`
        refine ⟨a, a + b, ha, by omega, hab, ?_⟩
        have h1 : 1 + 1 * ((a : F) / b) = ((a + b : ℕ) : F) / b := by
          push_cast; field_simp; ring
        rw [h1, one_mul, div_div_div_cancel_right₀ hbF]
    | right _ ih =>
      -- the right child of `a / b` is `(a + b) / b`
      obtain ⟨a, b, ha, hb, hbF, rfl⟩ := ih
      refine ⟨a + b, b, by omega, hb, hbF, ?_⟩
      push_cast
      field_simp
      ring
  · rintro ⟨a, b, ha, hb, hbF, rfl⟩
    -- `a / b` is a vertex over `ℚ`, and specialization along `ℤ` carries it to `F`
    have hv : EdgeVertex (1 : ℚ) ((a : ℚ) / b) :=
      (edgeVertex_one_iff _).mpr (by positivity)
    have key := edgeVertex_of_specialization (A := ℤ) (F₀ := ℚ) (F := F) (lam₀ := (1 : ℚ))
      (lam := (1 : F)) (fun h => absurd h one_ne_zero) (fun N₁ N₂ hN => ?_)
      (G := C (a : ℤ)) (H := C (b : ℤ)) (Or.inr (by simpa using hbF)) (by simpa using hv)
    · simpa using key
    · simp only [aeval_def, eval₂_at_one] at hN ⊢
      rw [(algebraMap ℤ ℚ).injective_int hN]

/-- In every field, a slope is a vertex of the edge subdivision with constant `1` exactly when it
is the image of a positive rational number. -/
theorem edgeVertex_one_iff_exists_rat {F : Type*} [Field F] (t : F) :
    EdgeVertex (1 : F) t ↔ ∃ q : ℚ, 0 < q ∧ (q : F) = t := by
  rw [edgeVertex_one_iff_exists_nat]
  constructor
  · rintro ⟨a, b, ha, hb, hbF, rfl⟩
    refine ⟨(a : ℚ) / b, by positivity, ?_⟩
    rw [Rat.cast_div_of_ne_zero (p := (a : ℚ)) (q := (b : ℚ)) (by simp) (by simpa using hbF)]
    simp
  · rintro ⟨q, hq, rfl⟩
    have hnum := Rat.num_pos.mpr hq
    by_cases hd : (q.den : F) = 0
    · -- the image of `q` is `0`, which is also the image of the positive natural `q.den`
      refine ⟨q.den, 1, q.den_pos, one_pos, by simp, ?_⟩
      rw [Rat.cast_def, hd, div_zero, Nat.cast_one, div_one]
    · refine ⟨q.num.toNat, q.den, by omega, q.den_pos, hd, ?_⟩
      rw [Rat.cast_def]
      congr 1
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]

/-- In a field of characteristic `p ≠ 0` with `2 ≠ 0`, a slope is a vertex of the edge subdivision
with constant `1/2` exactly when it is the image of a natural number and differs from `-1`. -/
theorem edgeVertex_half_iff_of_charP {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : p ≠ 0)
    (h2 : (2 : F) ≠ 0) (t : F) :
    EdgeVertex (2⁻¹ : F) t ↔ (∃ n : ℕ, (n : F) = t) ∧ t ≠ -1 := by
  have : NeZero p := ⟨hp⟩
  have : Fact p.Prime := CharP.char_is_prime_of_pos F p
  let φ : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  have hφ : ∀ z : ZMod p, ((z.val : ℕ) : F) = φ z := fun z => by
    rw [ZMod.natCast_val, ZMod.castHom_apply]
  rw [edgeVertex_half_iff]
  constructor
  · rintro ⟨⟨k, j, -, -, hj⟩, -⟩
    -- `(t + 1) * j = 2 ^ k ≠ 0`, so `t ≠ -1`, `j ≠ 0` and `t = 2 ^ k / j - 1`
    have h1 : (t + 1) * j = 2 ^ k := by linear_combination hj
    have hpow : (2 : F) ^ k ≠ 0 := pow_ne_zero k h2
    have ht1 : t + 1 ≠ 0 := fun h => hpow (by rw [← h1, h, zero_mul])
    have hj' : (j : F) ≠ 0 := fun h => hpow (by rw [← h1, h, mul_zero])
    refine ⟨⟨((2 : ZMod p) ^ k / j - 1).val, ?_⟩, fun h => ht1 (by rw [h]; ring)⟩
    rw [hφ, map_sub, map_div₀, map_pow, map_natCast, map_ofNat, map_one, div_sub_one hj',
      div_eq_iff hj']
    linear_combination -h1
  · rintro ⟨⟨n, rfl⟩, hn⟩
    -- `k = p` and `j` the natural number representing `2 ^ p / (n + 1)` in `ZMod p`
    have hn1 : ((n : F) + 1) ≠ 0 := fun h => hn (by linear_combination h)
    have hφz : φ ((2 : ZMod p) ^ p / ((n : ZMod p) + 1)) = 2 ^ p / ((n : F) + 1) := by
      rw [map_div₀, map_pow, map_add, map_natCast, map_ofNat, map_one]
    have hz0 : (2 : ZMod p) ^ p / ((n : ZMod p) + 1) ≠ 0 := fun h => by
      rw [h, map_zero] at hφz
      exact div_ne_zero (pow_ne_zero p h2) hn1 hφz.symm
    refine ⟨⟨p, ((2 : ZMod p) ^ p / ((n : ZMod p) + 1)).val,
      Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).2 hz0),
      (ZMod.val_lt _).trans Nat.lt_two_pow_self, ?_⟩, Or.inl h2⟩
    rw [hφ, hφz]
    field_simp
    ring

end D5.S3.Quantum.AURICOmega.Subdivision.EdgePrimeField
