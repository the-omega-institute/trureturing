/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two-copy nilpotent block for the projective source-row operator. -/

import D5.S3.LinearAlgebra.Matrix.ZeroJordanChains
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.ConnectionKernels

/-! The two-copy nilpotent block for the projective source-row operator. -/

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42 (connection)

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

variable {F K G : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [CharZero K]
variable [Group G] [MulAction G (Option F)]

set_option autoImplicit false

omit [CharZero K] in
private theorem cast_scaledEqualityTriple {X : Type*} [Fintype X] [DecidableEq X]
    (hn : (Fintype.card X : K) ≠ 0) (a b c : X) :
    (scaledEqualityTriple a b c : K) = (Fintype.card X : K) * equalityKernel K a b c := by
  have he (x y : X) : ((if x = y then (1 : ℤ) else 0 : ℤ) : K) = eqIndicator K x y := by
    by_cases h : x = y <;> simp [h, eqIndicator]
  change
    ((↑(((Fintype.card X : ℤ) ^ 2 * (if a = c then 1 else 0) * (if b = c then 1 else 0)
        - (Fintype.card X : ℤ) * (if a = b then 1 else 0)
        - (Fintype.card X : ℤ) * (if b = c then 1 else 0)
        - (Fintype.card X : ℤ) * (if c = a then 1 else 0) + 2) : ℤ)) : K) = _
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat, he, equalityKernel]
  field_simp

omit [CharZero K] in
private theorem triplePairing_scale_left {X : Type*} [Fintype X]
    (α : K) (f g : TripleKernel K X) :
    triplePairing (fun a b c => α * f a b c) g = α * triplePairing f g := by
  simp only [triplePairing, mul_assoc, mul_sum]

omit [CharZero K] in
private theorem triplePairing_scale_right {X : Type*} [Fintype X]
    (α : K) (f g : TripleKernel K X) :
    triplePairing f (fun a b c => α * g a b c) = α * triplePairing f g := by
  rw [triplePairing_comm, triplePairing_scale_left, triplePairing_comm g f]

omit [Fintype F] [DecidableEq F] in
private theorem inverse_projective_translation (h : G) (ha : ∀ a : Option F, h • a = a.map (· + 1))
    (a : Option F) : h⁻¹ • a = a.map (· - 1) := by
  apply (MulAction.toPerm h).injective
  change h • (h⁻¹ • a) = h • a.map (· - 1)
  rw [smul_inv_smul, ha]
  cases a <;> simp

/-- The four normalized counting pairings for the two affine shifts. -/
theorem projective_translation_pairings (hF : ringChar F ≠ 2)
    (hneg : quadraticChar F (-1) = -1)
    (h : G) (ha : ∀ a : Option F, h • a = a.map (· + 1)) :
    let U := equalityKernel K (X := Option F)
    let T := signedProjectiveKernel K (F := F)
    let n : K := (Fintype.card F : K) + 1
    let q : K := Fintype.card F
    let ε : K := (quadraticChar F 2 : K)
    triplePairing U (pairShift (h, h⁻¹) U) = n * q ∧
    triplePairing U (pairShift (h, h⁻¹) T) = n * q * ε ∧
    triplePairing T (pairShift (h, h⁻¹) U) = -(n * q * ε) ∧
    triplePairing T (pairShift (h, h⁻¹) T) = -(n * q) := by
  let U := equalityKernel K (X := Option F)
  let T := signedProjectiveKernel K (F := F)
  let n : K := (Fintype.card F : K) + 1
  let q : K := Fintype.card F
  let ε : K := (quadraticChar F 2 : K)
  let V : TripleKernel K (Option F) := fun a b c => (scaledEqualityTriple a b c : K)
  have hn' : (Fintype.card (Option F) : K) = n := by simp [Fintype.card_option, n]
  have hn : n ≠ 0 := hn' ▸ Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hU : U = fun a b c => n⁻¹ * V a b c := by
    funext a b c
    dsimp only [U, V]
    rw [cast_scaledEqualityTriple (hn'.trans_ne hn), hn', ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hb := inverse_projective_translation h ha
  have huv : triplePairing V (pairShift (h, h⁻¹) V) = n ^ 3 * q := by
    simpa only [triplePairing, pairShift, V, n, q, ha, hb, Int.cast_sum, Int.cast_mul,
      Int.cast_pow, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.coe_castRingHom] using
      congrArg (Int.castRingHom K) (scaledEqualityTriple_translation_correlation hF)
  have hut : triplePairing V (pairShift (h, h⁻¹) T) = n ^ 2 * q * ε := by
    simpa only [triplePairing, pairShift, V, T, n, q, ε, signedProjectiveKernel, ha, hb,
      Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Int.coe_castRingHom] using congrArg (Int.castRingHom K)
        (scaledEqualityTriple_projectiveTriple_translation_correlation hF)
  have htu : triplePairing T (pairShift (h, h⁻¹) V) = -(n ^ 2 * q * ε) := by
    simpa only [triplePairing, pairShift, V, T, n, q, ε, signedProjectiveKernel, ha, hb,
      Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Int.cast_neg, Int.coe_castRingHom] using congrArg (Int.castRingHom K)
        (projectiveTriple_scaledEqualityTriple_translation_correlation hF hneg)
  have htt : triplePairing T (pairShift (h, h⁻¹) T) = -(n * q) := by
    simpa only [triplePairing, pairShift, T, n, q, signedProjectiveKernel, ha, hb,
      Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_neg,
      Int.coe_castRingHom, neg_mul] using congrArg (Int.castRingHom K)
        (projectiveTriple_translation_correlation hF hneg)
  have hshift : pairShift (h, h⁻¹) U = fun a b c => n⁻¹ * pairShift (h, h⁻¹) V a b c := by
    rw [hU]
    rfl
  change triplePairing U (pairShift (h, h⁻¹) U) = n * q ∧
    triplePairing U (pairShift (h, h⁻¹) T) = n * q * ε ∧
    triplePairing T (pairShift (h, h⁻¹) U) = -(n * q * ε) ∧
    triplePairing T (pairShift (h, h⁻¹) T) = -(n * q)
  refine ⟨?_, ?_, ?_, htt⟩
  · rw [hshift, hU, triplePairing_scale_left, triplePairing_scale_right, huv]
    field_simp
  · rw [hU, triplePairing_scale_left, hut]
    field_simp
  · rw [hshift, triplePairing_scale_right, htu]
    field_simp

/-- For the exact three-family set, the scalar is its literal union cardinality
divided by q-1. This uses the set once even when the three families coincide. -/
theorem projective_sourceRow_two_copy_block (hq : Fintype.card F % 4 = 3)
    (h : G) (ha : ∀ a : Option F, h • a = a.map (· + 1))
    (C : Finset (G × G)) (hC : ∀ p, p ∈ C ↔ p ∈ connection h)
    (hTi : DiagonalInvariant G (signedProjectiveKernel K (F := F)))
    (horbit : TripleClassTransitive G (signedProjectiveKernel K (F := F))) :
    let U := equalityKernel K (X := Option F)
    let T := signedProjectiveKernel K (F := F)
    let d : K := (C.card : K) / ((Fintype.card F : K) - 1)
    let ε : K := (quadraticChar F 2 : K)
    ∀ x y, sourceRowActionSum K C (contractPair U T (x, y)) =
      contractPair U T (d • (x + ε • y), -(d • (ε • x + y))) := by
  let U := equalityKernel K (X := Option F)
  let T := signedProjectiveKernel K (F := F)
  let B : Module.End K ((Option F × Option F) → K) := sourceRowActionSum K C
  let d : K := (C.card : K) / ((Fintype.card F : K) - 1)
  let ε : K := (quadraticChar F 2 : K)
  let q : K := Fintype.card F
  let n : K := (Fintype.card (Option F) : K)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq₀ : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq₁ : q - 1 ≠ 0 := by
    intro h'
    have he' : (Fintype.card F : K) = (1 : ℕ) := by
      rw [Nat.cast_one]
      exact sub_eq_zero.mp h'
    have he : Fintype.card F = 1 := Nat.cast_injective he'
    have := Fintype.one_lt_card (α := F)
    omega
  have hF : ringChar F ≠ 2 := by
    intro hc
    have he := FiniteField.even_card_of_char_two hc
    have ho := Nat.odd_of_mod_four_eq_three hq
    omega
  have hneg := (quadraticChar_neg_one_eq_neg_one_iff (F := F)).mpr hq
  have hUc : CyclicKernel U := equalityKernel_cycle
  have hTc : CyclicKernel T := signedProjectiveKernel_cycle
  have hUi : DiagonalInvariant G U := equalityKernel_diagonalInvariant
  have hTm : ZeroRightMean T := signedProjectiveKernel_rightMean hF
  have hrot (p : G × G) : p ∈ C ↔ rotatePair p ∈ C := by
    rw [hC, hC, connection_rotate]
  have hconj (u : G) (axis : G × G) : axis ∈ C ↔ conjugatePair u axis ∈ C := by
    rw [hC, hC]
    have move (g : G) (p : G × G) (hp : p ∈ connection h) :
        conjugatePair g p ∈ connection h := by
      let e := MulAut.conj g
      obtain ⟨x, hx, rfl | rfl | rfl⟩ := hp
      all_goals
        refine ⟨e x, hx.trans (isConj_iff.mpr ⟨g, rfl⟩), ?_⟩
      · exact Or.inl (Prod.ext rfl (map_inv e x))
      · exact Or.inr (Or.inl (Prod.ext rfl (map_pow e x 2)))
      · exact Or.inr (Or.inr (Prod.ext
          ((map_inv e (x ^ 2)).trans (congrArg Inv.inv (map_pow e x 2))) (map_inv e x)))
    refine ⟨move u axis, fun hp => ?_⟩
    have hcancel : conjugatePair u⁻¹ (conjugatePair u axis) = axis := by
      change MulAut.conj ((u, u) : G × G)⁻¹ (MulAut.conj (u, u) axis) = axis
      simp only [MulAut.conj_apply]
      group
    exact hcancel ▸ move u⁻¹ _ hp
  obtain ⟨hUU, hUT, hTU, hTT⟩ := projective_translation_pairings (K := K) hF hneg h ha
  have hnq : n = q + 1 := by simp [n, q, Fintype.card_option]
  let N := n * (n - 1) * (n - 2)
  have hN : N = n * q * (q - 1) := by dsimp [N]; rw [hnq]; ring
  have hg : N ≠ 0 := hN ▸ mul_ne_zero (mul_ne_zero hn hq₀) hq₁
  have hscale : d * N = (C.card : K) * (n * q) := by
    rw [hN]
    change (C.card : K) / (q - 1) * (n * q * (q - 1)) = (C.card : K) * (n * q)
    rw [mul_comm (n * q), ← mul_assoc, div_mul_cancel₀ _ hq₁]
  change ∀ x y, B (contractPair U T (x, y)) =
    contractPair U T (d • (x + ε • y), -(d • (ε • x + y)))
  apply two_copy_block_of_coefficients B T hn (by norm_num) signedProjectiveKernel_signed hTc hTm
    (signedProjectiveKernel_swap hneg) d ε hg
  · exact ⟨actKernel_sourceRow_cycle C hUc hUi hrot, actKernel_sourceRow_cycle C hTc hTi hrot⟩
  · exact ⟨actKernel_rightMean B (equalityKernel_rightMean hn), actKernel_rightMean B hTm⟩
  · exact ⟨kernelClassValues_of_diagonalInvariant horbit (actKernel_sourceRow_diagonalInvariant C hUi hconj),
      kernelClassValues_of_diagonalInvariant horbit (actKernel_sourceRow_diagonalInvariant C hTi hconj)⟩
  · change triplePairing U (actKernel (sourceRowActionSum K C) U) = d * N
    rw [triplePairing_actKernel_connection C h hC hUc hUi hUc hUi, hUU, hscale, hnq]
  · change triplePairing U (actKernel (sourceRowActionSum K C) T) = d * ε * N
    rw [triplePairing_actKernel_connection C h hC hTc hTi hUc hUi, hUT,
      mul_right_comm d ε N, hscale, hnq]
    ring
  · change triplePairing T (actKernel (sourceRowActionSum K C) U) = -(d * ε) * N
    rw [triplePairing_actKernel_connection C h hC hUc hUi hTc hTi, hTU,
      neg_mul, mul_right_comm d ε N, hscale, hnq]
    ring
  · change triplePairing T (actKernel (sourceRowActionSum K C) T) = -d * N
    rw [triplePairing_actKernel_connection C h hC hTc hTi hTc hTi, hTT, neg_mul, hscale, hnq]
    ring


theorem projective_sourceRow_jordan_tops (hq : Fintype.card F % 4 = 3)
    (h : G) (ha : ∀ a : Option F, h • a = a.map (· + 1))
    (C : Finset (G × G)) (hC : ∀ p, p ∈ C ↔ p ∈ connection h)
    (hTi : DiagonalInvariant G (signedProjectiveKernel K (F := F)))
    (horbit : TripleClassTransitive G (signedProjectiveKernel K (F := F))) :
    let B : Module.End K ((Option F × Option F) → K) := sourceRowActionSum K C
    ∃ tops : MeanZero (X := Option F) K →ₗ[K] ((Option F × Option F) → K),
      Function.Injective (B.comp tops) ∧ B.comp (B.comp tops) = 0 := by
  let ε : K := (quadraticChar F 2 : K)
  let d : K := (C.card : K) / ((Fintype.card F : K) - 1)
  have hF : ringChar F ≠ 2 := by
    intro hc
    have he := FiniteField.even_card_of_char_two hc
    have ho := Nat.odd_of_mod_four_eq_three hq
    omega
  have hε : ε * ε = 1 := by
    have he := quadraticChar_sq_one (Ring.two_ne_zero hF)
    simpa only [ε, Int.coe_castRingHom, Int.cast_pow, Int.cast_mul, pow_two, Int.cast_one] using
      congrArg (Int.castRingHom K) he
  have hd₁ : (Fintype.card F : K) - 1 ≠ 0 := by
    intro hz
    have he : (Fintype.card F : K) = (1 : ℕ) := by
      rw [Nat.cast_one]
      exact sub_eq_zero.mp hz
    have hcard := Nat.cast_injective he
    omega
  have hm : (h, h⁻¹) ∈ C := (hC _).mpr ⟨h, IsConj.refl h, Or.inl rfl⟩
  have hd : d ≠ 0 := div_ne_zero
    (Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem hm)) hd₁
  exact D5.S3.LinearAlgebra.Matrix.ZeroJordanChains.jordan_tops_of_two_copy_block _ _
    (projective_contractPair_injective hF) d ε hd hε
    (projective_sourceRow_two_copy_block hq h ha C hC hTi horbit)

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels
