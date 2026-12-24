/- GID: D5/S3/Arith/SymmetricDiophantine/MiskaUlasLargeOrder
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Prefix estimates bound the last coordinate of a Miska–Ulas solution at large orders. -/

import D5.S3.Combinatorics.Graph.MultipartiteCHS.Extremal
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.Linarith

/-! Shifting the positive prefix by one gives the estimates for the two-coordinate equation. -/

set_option autoImplicit false

namespace D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargeOrder

open D5.S3.Combinatorics.Graph.MultipartiteCHS.Extremal (esymm_cons)

/-- The exact solved form for the last coordinate. -/
private theorem final_two_solved
    (A B C c d : ℚ)
    (hEq : A * c * d = B * (c + d) + C)
    (hA : A ≠ 0) (hT : A * c - B ≠ 0) :
    d = B / A + (B ^ 2 / A + C) / (A * c - B) := by
  field_simp [hA, hT]
  linear_combination A * hEq

/-- A denominator at least one gives the uniform final-coordinate bound. -/
private theorem final_two_upper
    (A B C c d : ℚ)
    (hEq : A * c * d = B * (c + d) + C)
    (hA : 0 < A)
    (hC : 0 ≤ C)
    (hT : 1 ≤ A * c - B) :
    d ≤ B * (B + 1) / A + C := by
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hN : 0 ≤ B ^ 2 / A + C := by positivity
  have hden : 0 < A * c - B := lt_of_lt_of_le (by positivity) hT
  have hdiv : (B ^ 2 / A + C) / (A * c - B) ≤ B ^ 2 / A + C := by
    exact div_le_self hN hT
  rw [final_two_solved A B C c d hEq hA0 (ne_of_gt hden)]
  have hBA : B / A + B ^ 2 / A + C = B * (B + 1) / A + C := by
    field_simp [hA0]
    ring
  linarith

/-- The printed coordinate polynomial, expressed at the original order. -/
private def bound (n : ℚ) : ℚ :=
  1 / 12 * (27 * n ^ 4 - 190 * n ^ 3 + 471 * n ^ 2 - 500 * n + 216)

private def prefixB (N : ℚ) : ℚ := (3 * N ^ 2 + N - 2) / 2

private def prefixC (N : ℚ) : ℚ :=
  N * (N - 1) * (N - 2) / 6 + (N + 1) * (N - 1) * (N - 2) / 2 + N * (N - 2)

private def slopeC (N : ℚ) : ℚ := (N - 2) * (N + 1) / 2

private theorem bound_prefix (N : ℚ) : bound (N + 2) = prefixB N * (prefixB N + 1) + prefixC N := by
  unfold bound prefixB prefixC
  ring

/-- The affine estimates on the prefix suffice for every (1\le A\le N^2). -/
private theorem moderate_gap_bound (N A B C c d : ℚ)
    (hN : 32 ≤ N) (hA : 1 ≤ A) (hAmax : A ≤ N ^ 2) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hEq : A * c * d = B * (c + d) + C) (hT : 1 ≤ A * c - B)
    (hB : B ≤ prefixB N + N * (A - 1))
    (hC : C ≤ prefixC N + slopeC N * (A - 1)) :
    d ≤ bound (N + 2) := by
  have hApos : 0 < A := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hL : 5 / 4 * N ^ 2 ≤ prefixB N - N := by
    unfold prefixB
    nlinarith [mul_nonneg (show 0 ≤ N - 32 by linarith) hN0]
  have hR : slopeC N ≤ N ^ 2 / 2 := by unfold slopeC; nlinarith
  have h1 : 0 ≤ 5 / 4 * N ^ 2 := by positivity
  have h2 : N ^ 2 + slopeC N ≤ 3 / 2 * N ^ 2 := by linarith
  have h3 : 0 ≤ N ^ 2 := sq_nonneg N
  have h4 : 0 ≤ N ^ 2 + slopeC N := by
    have : 0 ≤ slopeC N := by
      unfold slopeC
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    positivity
  have hK : A * (N ^ 2 + slopeC N) ≤ (prefixB N - N) * (prefixB N - N + 1) := by
    calc
      _ ≤ N ^ 2 * (N ^ 2 + slopeC N) := mul_le_mul_of_nonneg_right hAmax h4
      _ ≤ N ^ 2 * (3 / 2 * N ^ 2) := mul_le_mul_of_nonneg_left h2 h3
      _ ≤ (5 / 4 * N ^ 2) * (5 / 4 * N ^ 2) := by nlinarith [sq_nonneg (N ^ 2)]
      _ ≤ _ := mul_le_mul hL (by linarith) h1 (h1.trans hL)
  let U := prefixB N + N * (A - 1)
  have hF : U * (U + 1) / A + (prefixC N + slopeC N * (A - 1)) ≤ bound (N + 2) := by
    apply (le_of_mul_le_mul_right ?_ hApos)
    calc
      _ = U * (U + 1) + (prefixC N + slopeC N * (A - 1)) * A := by
        rw [add_mul, div_mul_cancel₀ _ hApos.ne']
      _ = bound (N + 2) * A +
          (A - 1) * (A * (N ^ 2 + slopeC N) - (prefixB N - N) * (prefixB N - N + 1)) := by
        rw [bound_prefix]
        dsimp [U]
        ring
      _ ≤ _ := by
        have : (A - 1) * (A * (N ^ 2 + slopeC N) -
            (prefixB N - N) * (prefixB N - N + 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hA) (sub_nonpos.mpr hK)
        linarith
  have hU : 0 ≤ U := hB0.trans hB
  have hprod : B * (B + 1) ≤ U * (U + 1) :=
    mul_le_mul hB (by linarith [show B ≤ U from hB]) (by positivity) hU
  exact (final_two_upper A B C c d hEq hApos hC0 hT).trans
    ((add_le_add (div_le_div_of_nonneg_right hprod hApos.le) hC).trans hF)

/-- A relative margin on the gap controls the last coordinate without dividing by (c). -/
private theorem last_le_of_margin (N A B C b c d r u : ℚ)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hEq : A * c * d = B * (c + d) + C)
    (hC : 3 * C ≤ (N - 2) * b * B) (hN2 : 2 ≤ N)
    (hMargin : B ≤ (1 - r) * A * b) (hRA : 0 ≤ (1 - r) * A)
    (hRatio : (N + 1) * B ≤ 3 * r * A * u)
    (hcancel : 0 < 3 * r * A * c) :
    d ≤ u := by
  have hm := mul_le_mul_of_nonneg_left hbc hRA
  have hmul := mul_le_mul_of_nonneg_right (hMargin.trans hm) hd
  have hCB := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbc (show 0 ≤ N - 2 by linarith)) hB
  have he : (A * c - B) * d = B * c + C := by linear_combination hEq
  have hnum := mul_le_mul_of_nonneg_right hRatio (hb.trans hbc)
  apply le_of_mul_le_mul_right _ hcancel
  nlinarith

/-- Large-order bounds, with the margin supplied by the prefix estimates. -/
private theorem large_gap_bound (N A B C b c d : ℚ)
    (hN : 32 ≤ N) (hA : 0 < A) (hb : 0 < b) (hbc : b ≤ c) (hd : 0 ≤ d)
    (hB : 0 ≤ B) (hEq : A * c * d = B * (c + d) + C)
    (hC : 3 * C ≤ (N - 2) * b * B)
    (hMargin : (b = 2 ∧ B ≤ (1 - 1 / N) * A * b) ∨
      (B ≤ (4 / 5) * A * b ∧ B ≤ (N + 3 / 2) * A)) :
    d ≤ bound (N + 2) := by
  have hn : 0 < N := by linarith
  have hc := hb.trans_le hbc
  have hpoly : 2 * N * (N + 1) / 3 ≤ bound (N + 2) ∧
      5 * (N + 1) * (N + 3 / 2) / 3 ≤ bound (N + 2) := by
    have hq : 0 ≤ N - 2 := by linarith
    have h3 : 0 ≤ (N - 2) ^ 3 := by positivity
    have h4 : 0 ≤ (N - 2) ^ 4 := by positivity
    unfold bound
    constructor <;> nlinarith [sq_nonneg (N - 2)]
  rcases hMargin with ⟨rfl, hm⟩ | ⟨hm, hRatio⟩
  · have hinv : 1 / N ≤ 1 := (div_le_iff₀ hn).2 (by linarith)
    have ratio : B ≤ 2 * A := by
      have : (1 - 1 / N) * A ≤ A := by nlinarith [div_nonneg (by norm_num : (0 : ℚ) ≤ 1) hn.le]
      nlinarith
    have hcancel : 0 < 3 * (1 / N) * A * c := by positivity
    have hr : (N + 1) * B ≤ 3 * (1 / N) * A * (2 * N * (N + 1) / 3) := by
      calc
        _ ≤ (N + 1) * (2 * A) := mul_le_mul_of_nonneg_left ratio (by positivity)
        _ = _ := by field_simp
    exact (last_le_of_margin N A B C 2 c d (1 / N) _ (by norm_num) hbc hd hB
      hEq hC (by linarith) hm (mul_nonneg (by linarith) hA.le) hr hcancel).trans hpoly.1
  · have hcancel : 0 < 3 * (1 / 5 : ℚ) * A * c := by positivity
    have hr : (N + 1) * B ≤
        3 * (1 / 5) * A * (5 * (N + 1) * (N + 3 / 2) / 3) := by
      calc
        _ ≤ (N + 1) * ((N + 3 / 2) * A) := mul_le_mul_of_nonneg_left hRatio (by positivity)
        _ = _ := by ring
    have hm' : B ≤ (1 - 1 / 5) * A * b := by norm_num; exact hm
    exact (last_le_of_margin N A B C b c d (1 / 5) _ hb.le hbc hd hB
      hEq hC (by linarith) hm' (by positivity) hr hcancel).trans hpoly.2

private theorem margin_two (N A B : ℚ) (hN : 32 ≤ N) (hA : N ^ 2 ≤ A)
    (hB : B ≤ 2 * N * (N - 1)) :
    B ≤ (1 - 1 / N) * A * 2 := by
  have hn : 0 < N := by linarith
  have hi : 1 / N ≤ 1 := (div_le_iff₀ hn).2 (by linarith)
  have hm := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hi)
  have he : (1 - 1 / N) * N ^ 2 = N * (N - 1) := by
    field_simp
  nlinarith

private theorem margin_three (N A B S : ℚ) (hN : 32 ≤ N) (hA : N ^ 2 ≤ A)
    (hB : B ≤ 9 * N * (N - 1) / 2)
    (hS0 : 0 ≤ S) (hBS : 2 * B ≤ S ^ 2)
    (hSmallA : A < 2 * N ^ 2 → S ≤ 2 * N) :
    B ≤ (3 / 4) * A * 3 := by
  by_cases h : A < 2 * N ^ 2
  · have hs := hSmallA h
    have hs2 := mul_le_mul hs hs hS0 (show 0 ≤ 2 * N by linarith)
    nlinarith [sq_nonneg N]
  · nlinarith

private theorem margin_four_or_more (N A B b : ℚ) (hN : 32 ≤ N) (hA : 0 ≤ A) (hb : 4 ≤ b)
    (hScaled : B * N ≤ A * b + (3 * N + 1) * A) :
    B ≤ (101 / 128) * A * b := by
  have hn : 0 < N := by linarith
  have hm : b + (3 * N + 1) ≤ (101 / 128) * b * N := by
    nlinarith [mul_nonneg (show 0 ≤ N - 32 by linarith) (show 0 ≤ b - 4 by linarith)]
  have hp := mul_le_mul_of_nonneg_left hm hA
  apply le_of_mul_le_mul_right _ hn
  nlinarith

private theorem ratio_from_affine (N A B : ℚ) (hN : 32 ≤ N) (hA : N ^ 2 ≤ A)
    (hB : B ≤ prefixB N + N * (A - 1)) :
    B ≤ (N + 3 / 2) * A := by
  unfold prefixB at hB
  nlinarith

/-- The shifted second-moment bound gives the required margin when the maximum is at least four. -/
private theorem scaled_from_shifted (N A B b T E : ℚ) (hN : 32 ≤ N) (hA : N ^ 2 ≤ A)
    (hb : 4 ≤ b) (hE : E ≤ A + N - 1)
    (hQuad : T ^ 2 - (b - 1) * T ≤ 2 * E)
    (hB : B = N * (N - 1) / 2 + (N - 1) * T + E) :
    B * N ≤ A * b + (3 * N + 1) * A := by
  have hn : 0 < N := by linarith
  let s : ℚ := 3 * A / (2 * N)
  have hs : s * (2 * N) = 3 * A := by dsimp [s]; field_simp
  have hsN : 3 * N / 2 ≤ s := by
    apply le_of_mul_le_mul_right _ (show 0 < 2 * N by positivity)
    nlinarith
  have hs0 : 0 ≤ s := by linarith
  have hSq : 2 * (A + N - 1) ≤ s ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hsN hs0,
      mul_nonneg (show 0 ≤ N - 32 by linarith) hn.le]
  have hT : T ≤ b - 1 + s := by
    by_contra! h
    have ht : s < T := by linarith
    have ht' : s < T - (b - 1) := by linarith
    have hprod := mul_lt_mul' ht.le ht' hs0 (show 0 < T by linarith)
    nlinarith
  have hProd : (N - 1) * T ≤ (b - 1) * (N - 1) + 3 * A / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hT (show 0 ≤ N - 1 by linarith)
    nlinarith
  have hBound : B ≤ (b - 1) * (N - 1) + 3 * A + (N - 1) := by
    nlinarith
  have hNprod : (N - 1) * N ≤ A := by nlinarith
  have hTerm := mul_le_mul_of_nonneg_left hNprod (show 0 ≤ b by linarith)
  have hFull := mul_le_mul_of_nonneg_right hBound hn.le
  nlinarith

private theorem affine_from_shifted (N A B C T E F : ℚ)
    (hT : T ≤ A + N) (hE : E ≤ A + N - 1)
    (hTotal : E + F ≤ A + N - 1)
    (hB : B = N * (N - 1) / 2 + (N - 1) * T + E)
    (hC : C = N * (N - 1) * (N - 2) / 6 + (N - 1) * (N - 2) / 2 * T +
      (N - 2) * E + F)
    (hF0 : 0 ≤ F) (hN3 : 3 ≤ N) :
    B ≤ prefixB N + N * (A - 1) ∧ C ≤ prefixC N + slopeC N * (A - 1) := by
  have ht := mul_le_mul_of_nonneg_left hT (show 0 ≤ N - 1 by linarith)
  have hc := mul_le_mul_of_nonneg_left hT
    (show 0 ≤ (N - 1) * (N - 2) / 2 by
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
  have he := mul_le_mul_of_nonneg_left hTotal (show 0 ≤ N - 2 by linarith)
  have hf := mul_le_mul_of_nonneg_right (show 1 ≤ N - 2 by linarith) hF0
  unfold prefixB prefixC slopeC
  constructor <;> nlinarith

private theorem esymm_two_cons (x : ℕ) (Z : Multiset ℕ) :
    (x ::ₘ Z).esymm 2 = Z.esymm 2 + x * Z.sum := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, esymm_cons]
  simp [Multiset.esymm, Multiset.powersetCard_one]

private theorem esymm_three_cons (x : ℕ) (Z : Multiset ℕ) :
    (x ::ₘ Z).esymm 3 = Z.esymm 3 + x * Z.esymm 2 :=
  esymm_cons x Z 2

private theorem recover_shift (Z : Multiset ℕ) (hpos : ∀ x ∈ Z, 0 < x) :
    (Z.map (· - 1)).map (· + 1) = Z := by
  rw [Multiset.map_map]
  simpa using Multiset.map_congr rfl (fun x hx => Nat.sub_add_cancel (hpos x hx))

/-- Expansion after replacing the entries of an arbitrary nonnegative prefix by their successors. -/
private theorem shifted_identities (Y : Multiset ℕ) :
    let Z : Multiset ℕ := Y.map (· + 1)
    let N : ℚ := Y.card
    let T : ℚ := Y.sum
    let E : ℚ := Y.esymm 2
    let F : ℚ := Y.esymm 3
    (Z.sum : ℚ) = N + T ∧
    ((Z.esymm 2 : ℕ) : ℚ) = N * (N - 1) / 2 + (N - 1) * T + E ∧
    ((Z.esymm 3 : ℕ) : ℚ) = N * (N - 1) * (N - 2) / 6 +
      (N - 1) * (N - 2) / 2 * T + (N - 2) * E + F := by
  induction Y using Multiset.induction_on with
  | empty =>
    have h₂ : (0 : Multiset ℕ).esymm 2 = 0 := Multiset.esymm_of_card_lt (by simp)
    have h₃ : (0 : Multiset ℕ).esymm 3 = 0 := Multiset.esymm_of_card_lt (by simp)
    norm_num [h₂, h₃]
  | cons y Y ih =>
    dsimp only at ih ⊢
    obtain ⟨hs, h₂, h₃⟩ := ih
    simp only [Multiset.map_cons, Multiset.card_cons, Multiset.sum_cons,
      esymm_two_cons, esymm_three_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [hs, h₂, h₃]
    exact ⟨by ring, by ring, by ring⟩

/-- The product of the successors includes all terms of shifted degree at most three. -/
private theorem shifted_product (Y : Multiset ℕ) :
    1 + Y.sum + Y.esymm 2 + Y.esymm 3 ≤ (Y.map (· + 1)).prod := by
  induction Y using Multiset.induction_on with
  | empty =>
    have h₂ : (0 : Multiset ℕ).esymm 2 = 0 := Multiset.esymm_of_card_lt (by simp)
    have h₃ : (0 : Multiset ℕ).esymm 3 = 0 := Multiset.esymm_of_card_lt (by simp)
    simp [h₂, h₃]
  | cons y Y ih =>
    simp only [Multiset.sum_cons, esymm_two_cons, esymm_three_cons, Multiset.map_cons,
      Multiset.prod_cons]
    calc
      _ ≤ (y + 1) * (1 + Y.sum + Y.esymm 2 + Y.esymm 3) := by
        calc
          _ ≤ _ + y * Y.esymm 3 := Nat.le_add_right _ _
          _ = _ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ih

/-- As soon as the product exceeds the constant and linear terms, it is at least twice the
shifted sum. The proof uses integrality of the positive shifted entries. -/
private theorem shifted_sum_bound (Y : Multiset ℕ)
    (hgap : 1 + Y.sum < (Y.map (· + 1)).prod) :
    2 * Y.sum ≤ (Y.map (· + 1)).prod := by
  induction Y using Multiset.induction_on with
  | empty => simp at hgap
  | cons y Y ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at hgap ⊢
    by_cases hy : y = 0
    · simpa [hy] using ih (by simpa [hy] using hgap)
    have htail : 1 + Y.sum ≤ (Y.map (· + 1)).prod :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (shifted_product Y))
    by_cases ht : Y.sum = 0
    · have hp : 2 ≤ (Y.map (· + 1)).prod := by
        by_contra! h
        have he : (Y.map (· + 1)).prod = 1 := by omega
        simp [he, ht] at hgap
      rw [ht, add_zero]
      calc
        2 * y ≤ (y + 1) * 2 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ hp
    · have hmul := Nat.mul_le_mul_left (y + 1) htail
      have hy' : (0 : ℤ) ≤ (y : ℤ) - 1 := by omega
      have ht' : (0 : ℤ) ≤ (Y.sum : ℤ) - 1 := by omega
      apply le_trans _ hmul
      exact_mod_cast (show (2 : ℤ) * ((y : ℤ) + (Y.sum : ℤ)) ≤
        ((y : ℤ) + 1) * (1 + (Y.sum : ℤ)) by nlinarith [mul_nonneg hy' ht'])

/-- The affine estimates hold for every positive prefix with positive defect and length at
least three. The moderate comparison imposes its own upper cutoff on the defect. -/
private theorem affine_prefix_estimates (Z : Multiset ℕ) (hpos : ∀ x ∈ Z, 0 < x)
    (hN : 3 ≤ Z.card) (hA : 1 ≤ (Z.prod : ℚ) - Z.sum) :
    let N : ℚ := Z.card
    let A : ℚ := (Z.prod : ℚ) - Z.sum
    (Z.esymm 2 : ℚ) ≤ prefixB N + N * (A - 1) ∧
      (Z.esymm 3 : ℚ) ≤ prefixC N + slopeC N * (A - 1) := by
  let Y := Z.map (· - 1)
  have hrecover : Y.map (· + 1) = Z := recover_shift Z hpos
  have hcard : Y.card = Z.card := Multiset.card_map _ _
  have ⟨hs, hB, hC⟩ := shifted_identities Y
  rw [hrecover, hcard] at hs hB hC
  have hProd := shifted_product Y
  rw [hrecover] at hProd
  have hProdQ : (1 : ℚ) + Y.sum + Y.esymm 2 + Y.esymm 3 ≤ Z.prod := by
    exact_mod_cast hProd
  have hgap : 1 + Y.sum < (Y.map (· + 1)).prod := by
    rw [hrecover]
    exact_mod_cast (show (1 : ℚ) + Y.sum < Z.prod by
      have hNQ : (3 : ℚ) ≤ Z.card := by exact_mod_cast hN
      linarith)
  have hTwo : (2 : ℚ) * Y.sum ≤ Z.prod := by
    have h := shifted_sum_bound Y hgap
    rw [hrecover] at h
    exact_mod_cast h
  exact affine_from_shifted Z.card ((Z.prod : ℚ) - Z.sum) (Z.esymm 2) (Z.esymm 3)
    Y.sum (Y.esymm 2) (Y.esymm 3)
    (by linarith) (by linarith [show (0 : ℚ) ≤ Y.esymm 3 by positivity])
    (by linarith) hB hC (by positivity) (by exact_mod_cast hN)

/-- Bounds on the second and third symmetric sums when every entry is at most `b`. -/
private theorem bounded_esymm (Z : Multiset ℕ) (b : ℕ)
    (hmax : ∀ x ∈ Z, x ≤ b) :
    (2 : ℚ) * Z.esymm 2 ≤ ((Z.card : ℚ) - 1) * b * Z.sum ∧
    (3 : ℚ) * Z.esymm 3 ≤ ((Z.card : ℚ) - 2) * b * Z.esymm 2 := by
  induction Z using Multiset.induction_on with
  | empty =>
    have h₂ : (0 : Multiset ℕ).esymm 2 = 0 := Multiset.esymm_of_card_lt (by simp)
    have h₃ : (0 : Multiset ℕ).esymm 3 = 0 := Multiset.esymm_of_card_lt (by simp)
    norm_num [h₂, h₃]
  | cons x Z ih =>
    have hxb : x ≤ b := hmax x (by simp)
    have htail : ∀ y ∈ Z, y ≤ b := fun y hy => hmax y (Multiset.mem_cons_of_mem hy)
    obtain ⟨h₂, h₃⟩ := ih htail
    have hS : (Z.sum : ℚ) ≤ (Z.card : ℚ) * b := by
      exact_mod_cast (show Z.sum ≤ Z.card * b from Z.sum_le_card_nsmul b htail)
    have hx : (x : ℚ) ≤ b := by exact_mod_cast hxb
    have hx0 : (0 : ℚ) ≤ x := by positivity
    simp only [Multiset.card_cons, Multiset.sum_cons, esymm_two_cons, esymm_three_cons,
      Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hS hx0,
        mul_le_mul_of_nonneg_right hx (show (0 : ℚ) ≤ Z.sum by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_left h₂ hx0,
        mul_le_mul_of_nonneg_right hx (show (0 : ℚ) ≤ Z.esymm 2 by positivity)]

private theorem sum_square (Z : Multiset ℕ) :
    (Z.sum : ℚ) ^ 2 = 2 * Z.esymm 2 + ((Z.map (fun x => x ^ 2)).sum : ℕ) := by
  induction Z using Multiset.induction_on with
  | empty =>
    have h₂ : (0 : Multiset ℕ).esymm 2 = 0 := Multiset.esymm_of_card_lt (by simp)
    simp [h₂]
  | cons x Z ih =>
    simp only [Multiset.sum_cons, esymm_two_cons, Multiset.map_cons, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow]
    nlinarith

private theorem pow_two_dominates (k : ℕ) (hk : 16 ≤ k) :
    8 * k ^ 2 + 6 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul_right 2 ih
    have h₁ : 0 ≤ (k - 16 : ℤ) := by omega
    have h₂ : 0 ≤ (k - 16 : ℤ) * k := by positivity
    have hstep : 8 * (k + 1) ^ 2 + 6 * (k + 1) ≤ (8 * k ^ 2 + 6 * k) * 2 := by
      exact_mod_cast (show (8 : ℤ) * ((k : ℤ) + 1) ^ 2 + 6 * ((k : ℤ) + 1) ≤
        (8 * (k : ℤ) ^ 2 + 6 * (k : ℤ)) * 2 by nlinarith)
    exact hstep.trans h

/-- When the prefix maximum is at most three, a sum above twice its length forces a
defect of at least twice the squared length. -/
private theorem sum_le_twice_of_small_defect (Z : Multiset ℕ)
    (hmax : ∀ x ∈ Z, 0 < x ∧ x ≤ 3) (hN : 32 ≤ Z.card)
    (hA : (Z.prod : ℚ) - Z.sum < 2 * (Z.card : ℚ) ^ 2) :
    (Z.sum : ℚ) ≤ 2 * (Z.card : ℚ) := by
  let H := Z.filter (fun x => 2 ≤ x)
  let L := Z.filter (fun x => ¬ 2 ≤ x)
  have hsplit : H + L = Z := Multiset.filter_add_not _ _
  have hH : ∀ x ∈ H, 2 ≤ x ∧ x ≤ 3 := by
    intro x hx
    obtain ⟨hm, htwo⟩ := Multiset.mem_filter.mp hx
    exact ⟨htwo, (hmax x hm).2⟩
  have hL : ∀ x ∈ L, x = 1 := by
    intro x hx
    obtain ⟨hm, ht⟩ := Multiset.mem_filter.mp hx
    exact Nat.le_antisymm (by omega) (hmax x hm).1
  have hsumH : H.sum ≤ H.card * 3 := H.sum_le_card_nsmul 3 (fun x hx => (hH x hx).2)
  have hsumL : L.sum ≤ L.card := by
    simpa using L.sum_le_card_nsmul 1 (fun x hx => (hL x hx).le)
  have hsumAll : Z.sum ≤ Z.card * 3 := Z.sum_le_card_nsmul 3 (fun x hx => (hmax x hx).2)
  have hprodH : 2 ^ H.card ≤ H.prod := Multiset.pow_card_le_prod (fun x hx => (hH x hx).1)
  have hprodL : 1 ≤ L.prod := Multiset.one_le_prod_of_one_le (fun x hx => (hL x hx).ge)
  have hprod : 2 ^ H.card ≤ Z.prod := by
    rw [← hsplit, Multiset.prod_add]
    simpa using Nat.mul_le_mul hprodH hprodL
  by_contra! hS
  have hSn : 2 * Z.card < Z.sum := by exact_mod_cast hS
  have hc : H.card + L.card = Z.card := by rw [← Multiset.card_add, hsplit]
  have hs : H.sum + L.sum = Z.sum := by rw [← Multiset.sum_add, hsplit]
  have hn : Z.card ≤ 2 * H.card := by omega
  have hk : 16 ≤ H.card := by omega
  have hgrow := pow_two_dominates H.card hk
  have hsq := Nat.mul_le_mul hn hn
  have hfinal : 2 * Z.card ^ 2 + Z.sum ≤ Z.prod := by
    calc
      _ ≤ 8 * H.card ^ 2 + 6 * H.card := by nlinarith
      _ ≤ _ := hgrow.trans hprod
  have hfinalQ : (2 : ℚ) * (Z.card : ℚ) ^ 2 + Z.sum ≤ Z.prod := by exact_mod_cast hfinal
  linarith

private theorem large_prefix_estimates (Z : Multiset ℕ) (b : ℕ)
    (hmax : ∀ x ∈ Z, 0 < x ∧ x ≤ b) (hN : 32 ≤ Z.card)
    (hA : (Z.card : ℚ) ^ 2 < (Z.prod : ℚ) - Z.sum) :
    let N : ℚ := Z.card
    let A : ℚ := (Z.prod : ℚ) - Z.sum
    let B : ℚ := Z.esymm 2
    let C : ℚ := Z.esymm 3
    3 * C ≤ (N - 2) * b * B ∧
      ((b = 2 ∧ B ≤ (1 - 1 / N) * A * b) ∨
        (B ≤ (4 / 5) * A * b ∧ B ≤ (N + 3 / 2) * A)) := by
  let N : ℚ := Z.card
  let A : ℚ := (Z.prod : ℚ) - Z.sum
  let B : ℚ := Z.esymm 2
  let C : ℚ := Z.esymm 3
  change N ^ 2 < A at hA
  change 3 * C ≤ (N - 2) * b * B ∧
    ((b = 2 ∧ B ≤ (1 - 1 / N) * A * b) ∨
      (B ≤ (4 / 5) * A * b ∧ B ≤ (N + 3 / 2) * A))
  have hpos : ∀ x ∈ Z, 0 < x := fun x hx => (hmax x hx).1
  have hNQ : 32 ≤ N := by
    dsimp [N]
    exact_mod_cast hN
  have hA1 : 1 ≤ A := by nlinarith [sq_nonneg (N - 32)]
  have hAff := (affine_prefix_estimates Z hpos (by omega) hA1).1
  have hBound := bounded_esymm Z b (fun x hx => (hmax x hx).2)
  refine ⟨hBound.2, ?_⟩
  have hratio : B ≤ (N + 3 / 2) * A := ratio_from_affine N A B hNQ hA.le hAff
  have hb2 : 2 ≤ b := by
    by_contra! hb
    have hp : Z.prod ≤ 1 := by
      simpa using Z.prod_le_pow_card 1 (fun x hx => (hmax x hx).2.trans (by omega))
    have hpQ : (Z.prod : ℚ) ≤ 1 := by exact_mod_cast hp
    have hs : (0 : ℚ) ≤ Z.sum := by positivity
    change N ^ 2 < (Z.prod : ℚ) - Z.sum at hA
    nlinarith [sq_nonneg (N - 32)]
  have hS : (Z.sum : ℚ) ≤ N * b := by
    dsimp [N]
    exact_mod_cast (show Z.sum ≤ Z.card * b from
      Z.sum_le_card_nsmul b (fun x hx => (hmax x hx).2))
  have hBcap : 2 * B ≤ (N - 1) * b * (N * b) := by
    exact hBound.1.trans (mul_le_mul_of_nonneg_left hS
      (mul_nonneg (by linarith) (by positivity)))
  rcases eq_or_lt_of_le hb2 with rfl | hb
  · norm_num at hBcap
    exact Or.inl ⟨rfl, margin_two N A B hNQ hA.le (by linarith)⟩
  refine Or.inr ⟨?_, hratio⟩
  by_cases hb3 : b = 3
  · subst b
    norm_num at hBcap
    have hSq : 2 * B ≤ (Z.sum : ℚ) ^ 2 := by
      have h := sum_square Z
      have h0 : (0 : ℚ) ≤ ((Z.map (fun x => x ^ 2)).sum : ℕ) := by positivity
      change 2 * (Z.esymm 2 : ℚ) ≤ _
      linarith
    have hm := margin_three N A B Z.sum hNQ hA.le (by linarith) (by positivity) hSq
      (sum_le_twice_of_small_defect Z hmax hN)
    linarith [show (0 : ℚ) ≤ A from (zero_le_one.trans hA1)]
  · have hb4 : (4 : ℚ) ≤ b := by exact_mod_cast (show 4 ≤ b by omega)
    let Y := Z.map (· - 1)
    have hrecover : Y.map (· + 1) = Z := recover_shift Z hpos
    have hcard : Y.card = Z.card := Multiset.card_map _ _
    obtain ⟨hs, hB, _⟩ := shifted_identities Y
    rw [hrecover, hcard] at hs hB
    have hProd := shifted_product Y
    rw [hrecover] at hProd
    have hProdQ : (1 : ℚ) + Y.sum + Y.esymm 2 + Y.esymm 3 ≤ Z.prod := by
      exact_mod_cast hProd
    have hE : (Y.esymm 2 : ℚ) ≤ A + N - 1 := by
      dsimp [A, N]
      linarith [show (0 : ℚ) ≤ Y.esymm 3 by positivity]
    have hMoment : (Y.sum : ℚ) ^ 2 - ((b : ℚ) - 1) * Y.sum ≤ 2 * Y.esymm 2 := by
      have ht : (Y.map (fun x => x ^ 2)).sum ≤ (Y.map (fun x => (b - 1) * x)).sum := by
        apply Multiset.sum_map_le_sum_map
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        rw [pow_two]
        exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hmax x hx).2 1)
      rw [Multiset.sum_map_mul_left] at ht
      have ht' : (Y.map (fun x => x ^ 2)).sum ≤ (b - 1) * Y.sum := by
        simpa using ht
      have htQ : (↑((Y.map (fun x => x ^ 2)).sum : ℕ) : ℚ) ≤
          (↑(b - 1 : ℕ) : ℚ) * Y.sum := by
        exact_mod_cast ht'
      rw [Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one] at htQ
      linarith [sum_square Y]
    have hScaled := scaled_from_shifted N A B b Y.sum (Y.esymm 2) hNQ hA.le hb4 hE hMoment hB
    have hm := margin_four_or_more N A B b hNQ (by linarith) hb4 hScaled
    exact hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (101 / 128 : ℚ) ≤ 4 / 5) (by linarith))
      (by positivity))

/-- The final coordinate is bounded by the Miska–Ulas quartic when the positive
prefix has at least 32 entries and the two-coordinate equation has an integer gap. -/
theorem last_coordinate_le (Z : Multiset ℕ) (b c d : ℕ) (hN : 32 ≤ Z.card)
    (hmax : ∀ x ∈ Z, 0 < x ∧ x ≤ b) (hb : 0 < b) (hbc : b ≤ c)
    (ha : (0 : ℚ) < (Z.prod : ℚ) - Z.sum)
    (he : ((Z.prod : ℚ) - Z.sum) * c * d = (Z.esymm 2 : ℚ) * ((c : ℚ) + d) + Z.esymm 3)
    (ht : (1 : ℚ) ≤ ((Z.prod : ℚ) - Z.sum) * c - Z.esymm 2) :
    let n : ℚ := (Z.card : ℚ) + 2
    (d : ℚ) ≤ 1 / 12 * (27 * n ^ 4 - 190 * n ^ 3 + 471 * n ^ 2 - 500 * n + 216) := by
  let N : ℚ := Z.card
  let A : ℚ := (Z.prod : ℚ) - Z.sum
  let B : ℚ := Z.esymm 2
  let C : ℚ := Z.esymm 3
  change (d : ℚ) ≤ bound (N + 2)
  change A * c * d = B * ((c : ℚ) + d) + C at he
  change 0 < A at ha
  change 1 ≤ A * c - B at ht
  have hNQ : 32 ≤ N := by
    dsimp [N]
    exact_mod_cast hN
  have hZ : ∀ x ∈ Z, 0 < x := fun x hx => (hmax x hx).1
  by_cases hcase : A ≤ N ^ 2
  · have hNat : Z.sum < Z.prod := by
      exact_mod_cast (show (Z.sum : ℚ) < Z.prod by dsimp [A] at ha; linarith)
    have hA : 1 ≤ A := by
      have h : (1 : ℚ) + Z.sum ≤ Z.prod := by
        exact_mod_cast (show 1 + Z.sum ≤ Z.prod by omega)
      dsimp [A]
      linarith
    have hAffine := affine_prefix_estimates Z hZ (by omega) hA
    obtain ⟨hB, hC⟩ := hAffine
    exact moderate_gap_bound N A B C c d hNQ hA hcase (by positivity) (by positivity)
      he ht hB hC
  · have hbpos : (0 : ℚ) < b := by exact_mod_cast hb
    have hbcQ : (b : ℚ) ≤ c := by exact_mod_cast hbc
    obtain ⟨hC, hMargin⟩ := large_prefix_estimates Z b hmax hN (lt_of_not_ge hcase)
    apply large_gap_bound N A B C b c d hNQ ha hbpos hbcQ (by positivity) (by positivity) he hC
    rcases hMargin with ⟨hb2, hm⟩ | hOther
    · exact Or.inl ⟨by exact_mod_cast hb2, hm⟩
    · exact Or.inr hOther

end D5.S3.Arith.SymmetricDiophantine.MiskaUlasLargeOrder
