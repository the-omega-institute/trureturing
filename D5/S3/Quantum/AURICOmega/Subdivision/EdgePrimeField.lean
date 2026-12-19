/- GID: D5/S3/Quantum/AURICOmega/Subdivision/EdgePrimeField
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/EdgePrimeField
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: In a field of positive characteristic the vertices of the edge subdivision with constant 1/2 are exactly the images of the natural numbers, with -1 excluded when 2 != 0. -/

import D5.S3.Quantum.AURICOmega.Subdivision.EdgeHalf
import Mathlib.Data.ZMod.Basic

/-!
The vertices `EdgeVertex lam` of the edge subdivision are generated from the slope `1` by the
left map `t ↦ lam * t / (1 + lam * t)` and the right map `t ↦ 1 + t / lam`, with `x / 0 = 0`.

`edgeVertex_half_iff_of_charP`: in a field of characteristic `p ≠ 0`, a slope is a vertex with
constant `2⁻¹` exactly when it is the image of a natural number and, if `2 ≠ 0`, differs from
`-1`. Both cases go through the frozen `EdgeHalf.edgeVertex_half_iff`, which reads
`t * j = 2 ^ k - j` with `0 < j < 2 ^ k`, together with `2 ≠ 0 ∨ t = 0 ∨ t = 1`.

* If `2 = 0`, the second condition gives `t = 0` or `t = 1`, the images of `0` and `1`.
  Conversely the image of `n` is `0` or `1` by the parity of `n`, and every slope satisfies the
  first condition with `k = 2` and `j = 2`, since `2 = 0`.
* If `2 ≠ 0`, the first condition reads `(t + 1) * j = 2 ^ k ≠ 0`, which forces `t ≠ -1` and
  `j ≠ 0`, and `t = 2 ^ k / j - 1` is the image under `ZMod.castHom` of an element of `ZMod p`,
  hence of the natural number representing it. Conversely, for `t = n` with `n + 1 ≠ 0`, take
  `k = p` and for `j` the natural number representing `2 ^ p / (n + 1)` in `ZMod p`; it is
  nonzero and below `p < 2 ^ p`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.EdgePrimeField

open D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open D5.S3.Quantum.AURICOmega.Subdivision.EdgeHalf

/-- In a field of characteristic `p ≠ 0`, a slope is a vertex of the edge subdivision with
constant `1/2` exactly when it is the image of a natural number and, if `2 ≠ 0`, differs from
`-1`. -/
theorem edgeVertex_half_iff_of_charP {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : p ≠ 0)
    (t : F) :
    EdgeVertex (2⁻¹ : F) t ↔ (∃ n : ℕ, (n : F) = t) ∧ ((2 : F) ≠ 0 → t ≠ -1) := by
  rw [edgeVertex_half_iff]
  by_cases h2 : (2 : F) = 0
  · -- characteristic two: the vertices are `0` and `1`, the images of the even and the odd
    -- natural numbers
    constructor
    · rintro ⟨-, h | h | h⟩
      · exact absurd h2 h
      · exact ⟨⟨0, by simp [h]⟩, fun h' => absurd h2 h'⟩
      · exact ⟨⟨1, by simp [h]⟩, fun h' => absurd h2 h'⟩
    · rintro ⟨⟨n, rfl⟩, -⟩
      refine ⟨⟨2, 2, by norm_num, by norm_num, ?_⟩, Or.inr ?_⟩
      · push_cast
        rw [h2]
        ring
      · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
        · left
          rw [hm]
          push_cast
          rw [← two_mul, h2, zero_mul]
        · right
          rw [hm]
          push_cast
          rw [h2, zero_mul, zero_add]
  · have : NeZero p := ⟨hp⟩
    have : Fact p.Prime := CharP.char_is_prime_of_pos F p
    let φ : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
    have hφ : ∀ z : ZMod p, ((z.val : ℕ) : F) = φ z := fun z => by
      rw [ZMod.natCast_val, ZMod.castHom_apply]
    constructor
    · rintro ⟨⟨k, j, -, -, hj⟩, -⟩
      -- `(t + 1) * j = 2 ^ k ≠ 0`, so `t ≠ -1`, `j ≠ 0` and `t = 2 ^ k / j - 1`
      have h1 : (t + 1) * j = 2 ^ k := by linear_combination hj
      have hpow : (2 : F) ^ k ≠ 0 := pow_ne_zero k h2
      have ht1 : t + 1 ≠ 0 := fun h => hpow (by rw [← h1, h, zero_mul])
      have hj' : (j : F) ≠ 0 := fun h => hpow (by rw [← h1, h, mul_zero])
      refine ⟨⟨((2 : ZMod p) ^ k / j - 1).val, ?_⟩, fun _ h => ht1 (by rw [h]; ring)⟩
      rw [hφ, map_sub, map_div₀, map_pow, map_natCast, map_ofNat, map_one, div_sub_one hj',
        div_eq_iff hj']
      linear_combination -h1
    · rintro ⟨⟨n, rfl⟩, hn⟩
      -- `k = p` and `j` the natural number representing `2 ^ p / (n + 1)` in `ZMod p`
      have hn1 : ((n : F) + 1) ≠ 0 := fun h => hn h2 (by linear_combination h)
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
