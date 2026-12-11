/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/KernelContraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Injectivity of the centered equality and signed projective contractions. -/

import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.TripleKernels
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.CharacterSums

/-! Injectivity of the centered equality and signed projective contractions. -/

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]

/-- The checked integral projective sign kernel with coefficients in a characteristic-zero field. -/
def signedProjectiveKernel (K : Type*) [Field K] (a b c : Option F) : K :=
  (projectiveTriple a b c : K)

omit [Fintype F] [DecidableEq F] in
private theorem projectiveDet_eq_zero_iff (a b : Option F) : projectiveDet a b = 0 ↔ a = b := by
  cases a <;> cases b <;> simp [projectiveDet, sub_eq_zero]

theorem signedProjectiveKernel_signed :
    SignedKernel (signedProjectiveKernel K (F := F)) := by
  have h (a b c : Option F) :
      projectiveDet a b * projectiveDet b c * projectiveDet c a ≠ 0 ↔ DistinctTriple a b c := by
    simp [DistinctTriple, projectiveDet_eq_zero_iff, and_assoc]
  constructor
  · intro a b c hn
    have hz := not_ne_iff.mp (mt (h a b c).mp hn)
    simp [signedProjectiveKernel, projectiveTriple, hz]
  · intro a b c hd
    rcases quadraticChar_dichotomy ((h a b c).mpr hd) with hp | hm
    · left
      simp [signedProjectiveKernel, projectiveTriple, hp]
    · right
      simp [signedProjectiveKernel, projectiveTriple, hm]

theorem signedProjectiveKernel_cycle :
    CyclicKernel (signedProjectiveKernel K (F := F)) := by
  intro a b c
  rw [signedProjectiveKernel, signedProjectiveKernel, projectiveTriple_cycle]

theorem signedProjectiveKernel_rightMean (hF : ringChar F ≠ 2) :
    ZeroRightMean (signedProjectiveKernel K (F := F)) := by
  intro a b
  unfold signedProjectiveKernel
  rw [← Int.cast_sum, projectiveTriple_sum_right hF a b, Int.cast_zero]

theorem signedProjectiveKernel_swap (hneg : quadraticChar F (-1) = -1)
    (a b c : Option F) : signedProjectiveKernel K b a c = -signedProjectiveKernel K a b c := by
  unfold signedProjectiveKernel
  rw [projectiveTriple_swap hneg, Int.cast_neg]

variable [CharZero K]

theorem projective_kernel_span (hF : ringChar F ≠ 2) {f : TripleKernel K (Option F)}
    (hc : CyclicKernel f) (hm : ZeroRightMean f)
    (hclasses : KernelClassValues (signedProjectiveKernel K) f) :
    ∃ α β : K, ∀ a b c, f a b c = α * equalityKernel K a b c + β * signedProjectiveKernel K a b c :=
  kernel_span (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by norm_num)
    signedProjectiveKernel_signed signedProjectiveKernel_cycle
    (signedProjectiveKernel_rightMean hF) hc hm hclasses

private theorem char_gram_int (hF : ringChar F ≠ 2) (a b : F) :
    (∑ c : F, quadraticChar F (c - a) * quadraticChar F (c - b)) =
      (if a = b then (Fintype.card F : ℤ) else 0) - 1 := by
  by_cases hab : a = b
  · subst b
    have hterm (c : F) : quadraticChar F (c - a) * quadraticChar F (c - a) =
        if c = a then 0 else 1 := by
      by_cases h : c = a
      · simp [h]
      · rw [ite_eq_right h, ← pow_two, quadraticChar_sq_one (sub_ne_zero.mpr h)]
    have hterm' (c : F) : (if c = a then (0 : ℤ) else 1) = 1 - (if c = a then 1 else 0) := by
      split <;> simp
    simp_rw [hterm, hterm', sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    simp
  · rw [ite_eq_right hab, zero_sub, ← Equiv.sum_comp (Equiv.addRight a),
      ← quadraticChar_shifted_pair_sum hF (sub_ne_zero.mpr hab)]
    apply sum_congr rfl
    intro c _
    change quadraticChar F (c + a - a) * quadraticChar F (c + a - b) = _
    rw [add_sub_cancel_right, show c + a - b = c + (a - b) by ring, ← map_mul]

omit [CharZero K] in
private theorem char_gram (hF : ringChar F ≠ 2) (a b : F) :
    (∑ c : F, (quadraticChar F (c - a) : K) * (quadraticChar F (c - b) : K)) =
      (if a = b then (Fintype.card F : K) else 0) - 1 := by
  by_cases h : a = b <;>
    simpa only [h, ite_true, ite_false, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      Int.cast_one, Int.cast_zero, Int.coe_castRingHom] using
      congrArg (Int.castRingHom K) (char_gram_int hF a b)

/-- A one-infinity slice of the signing kernel recovers the finite coordinates
up to an additive constant. A second slice and the zero total fix that constant. -/
private theorem signedProjectiveKernel_contraction_injective (hF : ringChar F ≠ 2)
    (y : MeanZero (X := Option F) K)
    (hy : ∀ a b, (∑ c, signedProjectiveKernel K a b c * (y : Option F → K) c) = 0) :
    y = 0 := by
  let g : Option F → K := y
  let χ (x : F) : K := (quadraticChar F x : K)
  let q : K := Fintype.card F
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hz (a : F) : (∑ c : F, χ (a - c) * g (some c)) = 0 := by
    have h := hy (some a) none
    rw [Fintype.sum_option] at h
    simpa [signedProjectiveKernel, projectiveTriple, projectiveDet, χ, neg_sub, g] using h
  have hrow (b : F) : q * g (some b) = ∑ c : F, g (some c) := by
    have h (a c : F) : χ (a - b) * (χ (a - c) * g (some c)) =
        (χ (a - b) * χ (a - c)) * g (some c) := (mul_assoc ..).symm
    have hsum :
        (∑ a : F, χ (a - b) * ∑ c : F, χ (a - c) * g (some c)) = 0 := by simp [hz]
    have hgram (c : F) :
        (∑ a : F, χ (a - b) * χ (a - c)) = (if c = b then q else 0) - 1 := by
      simpa only [eq_comm] using (char_gram (K := K) hF b c)
    simp only [mul_sum, h] at hsum
    rw [sum_comm] at hsum
    simp only [← sum_mul, hgram, sub_mul, sum_sub_distrib, ite_mul, zero_mul, one_mul,
      sum_ite_eq', mem_univ, ite_true] at hsum
    exact sub_eq_zero.mp hsum
  let k : K := (∑ c : F, g (some c)) / q
  have hk (b : F) : g (some b) = k := (eq_div_iff hq).mpr (by simpa only [mul_comm] using hrow b)
  let a : Option F := some 0
  let b : Option F := some 1
  have hdis : DistinctTriple a b none := by simp [a, b, DistinctTriple, zero_ne_one]
  have hT : signedProjectiveKernel K a b none ≠ 0 := by
    rcases (signedProjectiveKernel_signed (K := K)).2 a b none hdis with hpos | hneg
    · rw [hpos]
      exact one_ne_zero
    · rw [hneg]
      exact neg_ne_zero.mpr one_ne_zero
  have hm := signedProjectiveKernel_rightMean (K := K) hF a b
  rw [Fintype.sum_option] at hm
  have hlast := hy a b
  rw [Fintype.sum_option] at hlast
  change signedProjectiveKernel K a b none * g none +
    (∑ c : F, signedProjectiveKernel K a b (some c) * g (some c)) = 0 at hlast
  have hm' : (∑ c : F, signedProjectiveKernel K a b (some c)) =
      -signedProjectiveKernel K a b none := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hm
  simp_rw [hk] at hlast
  rw [← sum_mul, hm', neg_mul, ← sub_eq_add_neg, ← mul_sub] at hlast
  have hnone : g none = k := sub_eq_zero.mp ((mul_eq_zero.mp hlast).resolve_left hT)
  have hall (p : Option F) : g p = k := by
    cases p with
    | none => exact hnone
    | some v => exact hk v
  have hzero := meanZero_sum y
  change (∑ p, g p) = 0 at hzero
  simp only [hall, sum_const, card_univ, nsmul_eq_mul] at hzero
  have hkzero := (mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  apply Subtype.ext
  funext p
  exact (hall p).trans hkzero

theorem projective_contractPair_injective (hF : ringChar F ≠ 2) :
    Function.Injective (contractPair (equalityKernel K) (signedProjectiveKernel K (F := F))) := by
  apply contractPair_injective_of_signed_contraction
  · intro h
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    rw [sub_eq_zero, Fintype.card_option] at h
    have hn : Fintype.card F + 1 = 2 := by exact_mod_cast h
    omega
  · intro a c
    exact signedProjectiveKernel_signed.1 a a c (fun h => h.1 rfl)
  · exact signedProjectiveKernel_contraction_injective hF

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels
