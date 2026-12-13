/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerWordEndpoint
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerWordEndpoint
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Word Endpoint for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSchurReduction
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticCancellation
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticFold
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSquareRowBounds
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerSixBoundary

section

open Polynomial BlattnerContinuants
open BlattnerBounds (diagonalWeight edgeProduct)

namespace BlattnerWordEndpoint

noncomputable section

local notation "W" => diagonalWeight
local notation "B" => edgeProduct

def halfDiagonal (s : ℕ → ℤ) (i : ℕ) : ℤ := W s i / 2

private theorem twice_halfDiagonal (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (i : ℕ) : 2 * halfDiagonal s i = W s i := by
  rcases hs (2 * i) with h₀ | h₀ <;> rcases hs (2 * i + 1) with h₁ | h₁ <;>
    norm_num [halfDiagonal, diagonalWeight, h₀, h₁]

private theorem halfDiagonal_sign (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (i : ℕ) : halfDiagonal s i = 0 ∨ halfDiagonal s i = 1 ∨ halfDiagonal s i = -1 := by
  rcases hs (2 * i) with h₀ | h₀ <;> rcases hs (2 * i + 1) with h₁ | h₁ <;>
    norm_num [halfDiagonal, diagonalWeight, h₀, h₁]

private theorem edgeProduct_sign (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (i : ℕ) : B s i = 1 ∨ B s i = -1 := by
  rcases hs (2 * i + 1) with h₀ | h₀ <;> rcases hs (2 * (i + 1)) with h₁ | h₁ <;>
    norm_num [edgeProduct, h₀, h₁]

/-- The first exact decimation identifies the word polynomial with the Schur input
after the coefficient map to ZMod 16. The two central products use the same sign. -/
theorem signed_map_eq_reducedPolynomial (s : ℕ → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (G n : ℕ) (hG : G = 2 * (n + 1))
    (hcenter : W s (2 * G - 1) = 0)
    (hdiag : ∀ i < 2 * G - 1, W s (4 * G - 2 - i) = (-1 : ℤ) ^ (i + 1) * W s i)
    (hedge : ∀ i < 2 * G - 2, B s (4 * G - 3 - i) = -B s i)
    (hcentralEdges : B s (2 * G - 1) = B s (2 * G - 2))
    (hpaired : ∀ j < 2 * G - 1, j ≠ G - 1 → B s (2 * j) + B s (2 * j + 1) = 0) :
    (signed s 0 (8 * G - 1)).map (Int.castRingHom (ZMod 16)) =
      BlattnerSchurMod16.reducedPolynomial n (fun j => B s (2 * j))
        (fun j => halfDiagonal s (2 * j)) (fun j => halfDiagonal s (2 * j + 1))
        (B s (2 * G - 2)) := by
  let m := G - 1
  have hm : 2 * n + 1 = m := by dsimp [m]; omega
  have hlen : 2 * (4 * G - 1) + 1 = 8 * G - 1 := by omega
  rw [← hlen, BlattnerUnitDecimation.signed_eq_reduced_interval,
    ← Polynomial.coe_mapRingHom, interval_map, Polynomial.coe_mapRingHom]
  let diag (i : ℕ) : ℤ := if i % 2 = 0 then
    BlattnerSchurMod16.reflectedOdd m (fun j => halfDiagonal s (2 * j)) (i / 2)
    else if i / 2 < m then halfDiagonal s (2 * (i / 2) + 1)
    else if i / 2 = m then 0 else halfDiagonal s (2 * (2 * m - i / 2) + 1)
  let prod (i : ℕ) : ℤ :=
    if i % 2 = 0 then
      if i / 2 < m then B s (2 * (i / 2)) else
        if i / 2 = m then B s (2 * G - 2) else B s (2 * (2 * m - i / 2))
    else if i / 2 < m then -B s (2 * (i / 2)) else
      if i / 2 = m then B s (2 * G - 2) else -B s (2 * (2 * m - i / 2))
  have hd (i : ℕ) (hi : i < 4 * G - 1) : W s i = 2 * diag i := by
    let j := i / 2
    have hm' : m = G - 1 := rfl
    by_cases he : i % 2 = 0
    · have hi' : i = 2 * j := by dsimp [j]; omega
      simp only [diag, ite_eq_left he, ← show j = i / 2 from rfl, BlattnerSchurMod16.reflectedOdd]
      by_cases hj : j ≤ m
      · rw [ite_eq_left hj, twice_halfDiagonal s hs, ← hi']
      · rw [ite_eq_right hj, mul_neg, twice_halfDiagonal s hs]
        let k := 2 * (2 * m + 1 - j)
        have hr := hdiag k (by dsimp [k]; omega)
        rw [show 4 * G - 2 - k = i by dsimp [k]; omega,
          show k + 1 = 2 * (2 * m + 1 - j) + 1 by rfl, pow_succ, pow_mul] at hr
        simpa [k] using hr
    · have hi' : i = 2 * j + 1 := by dsimp [j]; omega
      simp only [diag, ite_eq_right he, ← show j = i / 2 from rfl]
      by_cases hj : j < m
      · rw [ite_eq_left hj, twice_halfDiagonal s hs, ← hi']
      · rw [ite_eq_right hj]
        by_cases hc : j = m
        · rw [ite_eq_left hc, mul_zero, show i = 2 * G - 1 by omega]
          exact hcenter
        · rw [ite_eq_right hc, twice_halfDiagonal s hs]
          let k := 2 * (2 * m - j) + 1
          have hr := hdiag k (by dsimp [k]; omega)
          rw [show 4 * G - 2 - k = i by dsimp [k]; omega,
            show k + 1 = 2 * (2 * m - j + 1) by dsimp [k]; omega, pow_mul] at hr
          simpa [k] using hr
  have he (i : ℕ) (hi : i + 1 < 4 * G - 1) : B s i = prod i := by
    let j := i / 2
    have hm' : m = G - 1 := rfl
    simp only [prod, ← show j = i / 2 from rfl]
    by_cases hl : j < m
    · by_cases hp : i % 2 = 0
      · rw [ite_eq_left hp, ite_eq_left hl, show 2 * j = i by dsimp [j]; omega]
      · rw [ite_eq_right hp, ite_eq_left hl, show i = 2 * j + 1 by dsimp [j]; omega]
        linarith [hpaired j (by omega) (by omega)]
    · by_cases hc : j = m
      · simp only [ite_eq_right hl, ite_eq_left hc, ite_self]
        rcases show i = 2 * G - 2 ∨ i = 2 * G - 1 by dsimp [j] at hc; omega with h | h
        · rw [h]
        · rw [h, hcentralEdges]
      · let k := 2 * m - j
        have hk : k < m := by dsimp [k]; omega
        by_cases hp : i % 2 = 0
        · rw [ite_eq_left hp, ite_eq_right hl, ite_eq_right hc]
          have hr := hedge (2 * k + 1) (by omega)
          rw [show 4 * G - 3 - (2 * k + 1) = i by dsimp [k, j] at *; omega] at hr
          linarith [hpaired k (by omega) (by omega)]
        · rw [ite_eq_right hp, ite_eq_right hl, ite_eq_right hc]
          have hr := hedge (2 * k) (by omega)
          rwa [show 4 * G - 3 - 2 * k = i by dsimp [k, j] at *; omega] at hr
  unfold BlattnerSchurMod16.reducedPolynomial BlattnerSchurMod16.alternating
  simp only [hm, show 2 * (2 * m + 1) + 1 = 4 * G - 1 by dsimp [m]; omega]
  have hd' (i : ℕ) :
      (if i % 2 = 0 then
          1 - 2 * C (BlattnerSchurMod16.reflectedOdd m
            (fun j => halfDiagonal s (2 * j)) (i / 2) : ZMod 16) * X
        else 1 - 2 * C ((if i / 2 < m then halfDiagonal s (2 * (i / 2) + 1)
          else if i / 2 = m then 0 else halfDiagonal s (2 * (2 * m - i / 2) + 1) : ℤ)
          : ZMod 16) * X) =
      (1 - 2 * C (diag i : ZMod 16) * X : (ZMod 16)[X]) := by
    by_cases h : i % 2 = 0 <;> simp [diag, h]
  have he' (i : ℕ) :
      (if i % 2 = 0 then -C ((if i / 2 < m then B s (2 * (i / 2))
          else if i / 2 = m then B s (2 * G - 2) else B s (2 * (2 * m - i / 2)) : ℤ)
          : ZMod 16) * X ^ 2
        else -C ((if i / 2 < m then -B s (2 * (i / 2))
          else if i / 2 = m then B s (2 * G - 2) else -B s (2 * (2 * m - i / 2)) : ℤ)
          : ZMod 16) * X ^ 2) = (-C (prod i : ZMod 16) * X ^ 2 : (ZMod 16)[X]) := by
    by_cases h : i % 2 = 0 <;> simp [prod, h]
  change interval _ _ 0 (4 * G - 1) = interval _ _ 0 (4 * G - 1)
  erw [show _ = (fun i => 1 - 2 * C (diag i : ZMod 16) * X) from funext hd',
    show _ = (fun i => -C (prod i : ZMod 16) * X ^ 2) from funext he']
  trans interval (fun i => 1 - 2 * C (diag (4 * G - 1 - 1 - i) : ZMod 16) * X)
    (fun i => -C (prod (4 * G - 1 - 2 - i) : ZMod 16) * X ^ 2) 0 (4 * G - 1)
  · apply interval_reverse
    · intro i hi
      simp [show 4 * G - 1 - 1 - (4 * G - 1 - 1 - i) = i by omega, hd i hi]
    · intro i hi
      simp [show 4 * G - 1 - 2 - (4 * G - 1 - 2 - i) = i by omega, he i hi]
  · apply interval_reverse
    · intro i _
      simp
    · intro i _
      simp

private theorem oddDefectCount_le_defectCount (s : ℕ → ℤ) (G c : ℕ) (hG : G = 2 * c) :
    BlattnerMod16.oddDefectCount c (fun j => halfDiagonal s (2 * j)) ≤
      BlattnerDefects.defectCount s (2 * G - 1) := by
  unfold BlattnerMod16.oddDefectCount BlattnerDefects.defectCount
  apply Finset.card_le_card_of_injOn (fun j => 2 * j)
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, fun hw => hj.2 (by simp [halfDiagonal, hw])⟩
  · intro i _ j _ hij
    change 2 * i = 2 * j at hij
    omega

/-- The degree bound, dyadic size, and reduced anti-fold relations force the left
defect count to vanish. This only needs the off-center left diagonal reflection. -/
theorem defects_eq_zero_and_degree_eq_two_of_reduced_antifold
    (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (G n e : ℕ)
    (hG : G = 2 * (n + 1)) (hn : n + 1 = 2 ^ e) (hsize : 6 < G)
    (hcenter : W s (2 * G - 1) = 0)
    (hdiag : ∀ i < 2 * G - 1, W s (4 * G - 2 - i) = (-1 : ℤ) ^ (i + 1) * W s i)
    (hedge : ∀ i < 2 * G - 2, B s (4 * G - 3 - i) = -B s i)
    (hcentralEdges : B s (2 * G - 1) = B s (2 * G - 2))
    (hpaired : ∀ j < 2 * G - 1, j ≠ G - 1 → B s (2 * j) + B s (2 * j + 1) = 0)
    (hleftDiag : ∀ i < G - 1, W s (2 * G - 2 - i) = -W s i)
    (hleftProd : ∀ j < n, B s (2 * (2 * n - j)) = -B s (2 * j))
    (hd : (signed s 0 (8 * G - 1)).natDegree ≤ 3) :
    BlattnerDefects.defectCount s (2 * G - 1) = 0 ∧
      (signed s 0 (8 * G - 1)).natDegree = 2 ∧
      signed s 0 (8 * G - 1) = 1 - C (2 * B s (2 * G - 2)) * X ^ 2 := by
  let eps (j : ℕ) := halfDiagonal s (2 * j)
  let a (j : ℕ) := halfDiagonal s (2 * j + 1)
  have hε (j : ℕ) (hj : j < n + 1) : eps (2 * n + 1 - j) = -eps j := by
    have hr := hleftDiag (2 * j) (by omega)
    rw [show 2 * G - 2 - 2 * j = 2 * (2 * n + 1 - j) by omega] at hr
    dsimp [eps]
    rw [← twice_halfDiagonal s hs, ← twice_halfDiagonal s hs] at hr
    omega
  have ha (j : ℕ) (hj : j < n) : a (2 * n - j) = -a j := by
    have hr := hleftDiag (2 * j + 1) (by omega)
    rw [show 2 * G - 2 - (2 * j + 1) = 2 * (2 * n - j) + 1 by omega] at hr
    dsimp [a]
    rw [← twice_halfDiagonal s hs, ← twice_halfDiagonal s hs] at hr
    omega
  have hN := BlattnerDefects.defects_le_six_of_equation_one
    s hs G (by omega) hcenter hdiag hedge hcentralEdges hd
  have hmap := signed_map_eq_reducedPolynomial s hs G n hG hcenter hdiag hedge hcentralEdges hpaired
  have hO : BlattnerMod16.oddDefectCount (n + 1) eps = 0 :=
    BlattnerSchurMod16.oddDefectCount_eq_zero_of_reducedPolynomial
      (signed s 0 (8 * G - 1)) n e (BlattnerDefects.defectCount s (2 * G - 1))
      (fun j => B s (2 * j)) eps a (B s (2 * G - 2))
      hn (by omega) (fun j _ => edgeProduct_sign s hs (2 * j)) hleftProd hε ha
      (fun j _ => halfDiagonal_sign s hs (2 * j)) hmap hd
      (oddDefectCount_le_defectCount s G (n + 1) hG) hN (by omega)
  unfold BlattnerMod16.oddDefectCount at hO
  rw [Finset.card_filter_eq_zero_iff] at hO
  have hodd (j : ℕ) (hj : j < G) : W s (2 * j) = 0 := by
    have hz : eps j = 0 := not_not.mp (hO j (Finset.mem_range.mpr (by omega)))
    rw [← twice_halfDiagonal s hs, show halfDiagonal s (2 * j) = eps j from rfl, hz, mul_zero]
  have hend := BlattnerUnitDecimation.defects_eq_zero_and_degree_eq_two_of_odd_diagonals_zero
    s hs G (by omega) hcenter hdiag hedge hcentralEdges hpaired hodd hd
  refine ⟨hend.1, hend.2, ?_⟩
  let F : ℤ[X] := 1 - C (2 * B s (2 * G - 2)) * X ^ 2
  let P := BlattnerUnitDecimation.leftBlock s G
  have hfactor : signed s 0 (8 * G - 1) = F * P ^ 2 :=
    BlattnerUnitDecimation.signed_factor_of_odd_diagonals_zero
      s G (by omega) hcenter hdiag hedge hcentralEdges hpaired hodd
  have hP2 : (P ^ 2).coeff 0 = 1 := by
    have hF0 : F.coeff 0 = 1 := by simp [F, coeff_X_pow]
    have h := congrArg (fun Q : ℤ[X] => Q.coeff 0) hfactor
    simpa only [signed_coeff_zero, mul_coeff_zero, hF0, one_mul] using h.symm
  have hPne : P ≠ 0 := by
    intro h
    simp [h] at hP2
  have hb : 2 * B s (2 * G - 2) ≠ 0 := by
    rcases edgeProduct_sign s hs (2 * G - 2) with h | h <;> simp [h]
  have hFdegree : F.natDegree = 2 := by
    dsimp only [F]
    rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_C_mul_X_pow 2 _ hb]
    rw [natDegree_one, natDegree_C_mul_X_pow 2 _ hb]
    decide
  have hFne : F ≠ 0 := by
    intro h
    simp [h] at hFdegree
  rw [hfactor, natDegree_mul hFne (pow_ne_zero _ hPne), hFdegree, natDegree_pow] at hd
  have hPconst : (P ^ 2).natDegree = 0 := by rw [natDegree_pow]; omega
  rw [hfactor, eq_C_of_natDegree_eq_zero hPconst, hP2, map_one, mul_one]

/-- Word-level relations for this reduction. The global mirror uses the
zero-based period −,−,+,+ and flips the central pair. The left mirror
negates the signs away from its own central pair. -/
structure WordRelations (s : ℕ → ℤ) (G : ℕ) : Prop where
  sign : ∀ i, s i = 1 ∨ s i = -1
  mirror : ∀ i < 4 * G - 2, s (8 * G - 3 - i) = if i % 4 < 2 then -s i else s i
  center : s (4 * G - 1) = -s (4 * G - 2)
  leftMirror : ∀ i < 2 * G - 2, s (4 * G - 3 - i) = -s i
  pairs : ∀ j < G - 1,
    s (4 * j + 1) * s (4 * j + 2) + s (4 * j + 3) * s (4 * j + 4) = 0

/-- Exact degree two and zero left defects from the original edge word.
The left central pair plays no role in the implication. -/
theorem defects_eq_zero_and_degree_eq_two_of_word
    (s : ℕ → ℤ) (G n e : ℕ) (hG : G = 2 * (n + 1)) (hn : n + 1 = 2 ^ e)
    (hsize : 6 < G) (hw : WordRelations s G)
    (hd : (signed s 0 (8 * G - 1)).natDegree ≤ 3) :
    BlattnerDefects.defectCount s (2 * G - 1) = 0 ∧
      (signed s 0 (8 * G - 1)).natDegree = 2 ∧
      signed s 0 (8 * G - 1) = 1 - C (2 * B s (2 * G - 2)) * X ^ 2 := by
  have hcenter : W s (2 * G - 1) = 0 := by
    unfold diagonalWeight
    rw [show 2 * (2 * G - 1) = 4 * G - 2 by omega,
      show 4 * G - 2 + 1 = 4 * G - 1 by omega, hw.center]
    ring
  have hdiag (i : ℕ) (hi : i < 2 * G - 1) :
      W s (4 * G - 2 - i) = (-1 : ℤ) ^ (i + 1) * W s i := by
    unfold diagonalWeight
    rw [show 2 * (4 * G - 2 - i) = 8 * G - 3 - (2 * i + 1) by omega,
      show 8 * G - 3 - (2 * i + 1) + 1 = 8 * G - 3 - (2 * i) by omega,
      hw.mirror (2 * i + 1) (by omega), hw.mirror (2 * i) (by omega)]
    by_cases he : i % 2 = 0
    · rw [ite_eq_left (by omega), ite_eq_left (by omega),
        show i + 1 = 2 * (i / 2) + 1 by omega, pow_succ, pow_mul]
      norm_num
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show i + 1 = 2 * (i / 2 + 1) by omega, pow_mul]
      norm_num
      ring
  have hedge (i : ℕ) (hi : i < 2 * G - 2) :
      B s (4 * G - 3 - i) = -B s i := by
    unfold edgeProduct
    rw [show 2 * (4 * G - 3 - i) + 1 = 8 * G - 3 - (2 * (i + 1)) by omega,
      show 2 * (4 * G - 3 - i + 1) = 8 * G - 3 - (2 * i + 1) by omega,
      hw.mirror (2 * (i + 1)) (by omega), hw.mirror (2 * i + 1) (by omega)]
    by_cases he : i % 2 = 0
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      ring
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      ring
  have hcentralEdges : B s (2 * G - 1) = B s (2 * G - 2) := by
    unfold edgeProduct
    rw [show 2 * (2 * G - 1) + 1 = 4 * G - 1 by omega,
      show 2 * (2 * G - 1 + 1) = 8 * G - 3 - (4 * G - 3) by omega,
      hw.center, hw.mirror (4 * G - 3) (by omega), ite_eq_left (by omega),
      show 2 * (2 * G - 2) + 1 = 4 * G - 3 by omega,
      show 2 * (2 * G - 2 + 1) = 4 * G - 2 by omega]
    ring
  have hleftPairs (j : ℕ) (hj : j < G - 1) :
      B s (2 * j) + B s (2 * j + 1) = 0 := by
    unfold edgeProduct
    simpa only [show 2 * (2 * j) + 1 = 4 * j + 1 by omega,
      show 2 * (2 * j + 1) = 4 * j + 2 by omega,
      show 2 * (2 * j + 1) + 1 = 4 * j + 3 by omega,
      show 2 * (2 * j + 1 + 1) = 4 * j + 4 by omega] using hw.pairs j hj
  have hpaired (j : ℕ) (hj : j < 2 * G - 1) (hne : j ≠ G - 1) :
      B s (2 * j) + B s (2 * j + 1) = 0 := by
    by_cases hl : j < G - 1
    · exact hleftPairs j hl
    · let k := 2 * G - 2 - j
      have h₀ := hedge (2 * k) (by dsimp [k]; omega)
      have h₁ := hedge (2 * k + 1) (by dsimp [k]; omega)
      rw [show 4 * G - 3 - 2 * k = 2 * j + 1 by dsimp [k]; omega] at h₀
      rw [show 4 * G - 3 - (2 * k + 1) = 2 * j by dsimp [k]; omega] at h₁
      linarith [hleftPairs k (by dsimp [k]; omega)]
  have hleftDiag (i : ℕ) (hi : i < G - 1) :
      W s (2 * G - 2 - i) = -W s i := by
    unfold diagonalWeight
    rw [show 2 * (2 * G - 2 - i) = 4 * G - 3 - (2 * i + 1) by omega,
      show 4 * G - 3 - (2 * i + 1) + 1 = 4 * G - 3 - 2 * i by omega,
      hw.leftMirror (2 * i + 1) (by omega), hw.leftMirror (2 * i) (by omega)]
    ring
  have hleftProd (j : ℕ) (hj : j < n) : B s (2 * (2 * n - j)) = -B s (2 * j) := by
    let k := 2 * n - j
    have hr : B s (2 * k + 1) = B s (2 * j) := by
      unfold edgeProduct
      rw [show 2 * (2 * k + 1) + 1 = 4 * G - 3 - (2 * (2 * j + 1)) by dsimp [k]; omega,
        show 2 * (2 * k + 1 + 1) = 4 * G - 3 - (2 * (2 * j) + 1) by dsimp [k]; omega,
        hw.leftMirror (2 * (2 * j + 1)) (by omega), hw.leftMirror (2 * (2 * j) + 1) (by omega)]
      ring
    have hp := hleftPairs k (by dsimp [k]; omega)
    change B s (2 * k) = -B s (2 * j)
    linarith
  exact defects_eq_zero_and_degree_eq_two_of_reduced_antifold s hw.sign G n e hG hn hsize
    hcenter hdiag hedge hcentralEdges hpaired hleftDiag hleftProd hd

/-- The left mirror and pair cancellation force the central raw signs of
the left word to agree. That pair is a left defect, so the degree-at-most-three
case is impossible for the raw anti-fold. -/
theorem three_lt_degree_of_word_antifold
    (s : ℕ → ℤ) (G n e : ℕ) (hG : G = 2 * (n + 1)) (hn : n + 1 = 2 ^ e)
    (hsize : 6 < G) (hw : WordRelations s G) :
    3 < (signed s 0 (8 * G - 1)).natDegree := by
  have hleftCenter : s (2 * G - 1) = s (2 * G - 2) := by
    have hmirror := hw.leftMirror (2 * G - 3) (by omega)
    rw [show 4 * G - 3 - (2 * G - 3) = 2 * G by omega] at hmirror
    have hp := hw.pairs n (by omega)
    rw [show 4 * n + 1 = 2 * G - 3 by omega,
      show 4 * n + 2 = 2 * G - 2 by omega, show 4 * n + 3 = 2 * G - 1 by omega,
      show 4 * n + 4 = 2 * G by omega, hmirror] at hp
    rcases hw.sign (2 * G - 3) with h | h <;> rw [h] at hp <;> linarith
  by_contra! hd
  have hN := (defects_eq_zero_and_degree_eq_two_of_word s G n e hG hn hsize hw hd).1
  rw [BlattnerDefects.defectCount, Finset.card_filter_eq_zero_iff] at hN
  apply hN (G - 1) (Finset.mem_range.mpr (by omega))
  unfold diagonalWeight
  rw [show 2 * (G - 1) = 2 * G - 2 by omega,
    show 2 * G - 2 + 1 = 2 * G - 1 by omega, hleftCenter]
  rcases hw.sign (2 * G - 2) with h | h <;> simp [h]

end
end BlattnerWordEndpoint

end

section

open Polynomial BlattnerContinuants BlattnerBounds BlattnerFoldCount BlattnerAffine.Cubic

namespace BlattnerAffine


private theorem flip_reflection_transfer (a b c d : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (h : (bit (negativeBit (fun _ => a) 0) : F) + (bit (negativeBit (fun _ => c) 0) : F) +
      ((bit (negativeBit (fun _ => b) 0) : F) + (bit (negativeBit (fun _ => c) 0) : F)) =
      (bit (decide (d = -1)) : F))
    (hd : d = 1 ∨ d = -1) : b = d * a := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> first | rfl | contradiction

private theorem flip_pairs_transfer (s r : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hr : ∀ i, r i = 1 ∨ r i = -1) (j : ℕ)
    (hpair : edgeProduct r (2*j) + edgeProduct r (2*j+1) = 0)
    (h : let z : ℕ → F := fun e => (bit (negativeBit s e) : F) + (bit (negativeBit r e) : F)
      z (4*j+1) + z (4*j+2) + z (4*j+3) + z (4*j+4) = 0) :
    edgeProduct s (2*j) + edgeProduct s (2*j+1) = 0 := by
  let v (x : Bool) : ℤ := if x then -1 else 1
  have hv (w : ℕ → ℤ) (hw : ∀ i, w i = 1 ∨ w i = -1) (i : ℕ) :
      w i = v (negativeBit w i) := by rcases hw i with h | h <;> simp [v, negativeBit, h]
  have check : ∀ a b c d A B C D : Bool, v A*v B+v C*v D=0 →
      ((bit a : F)+(bit A : F))+((bit b : F)+(bit B : F))+
        ((bit c : F)+(bit C : F))+((bit d : F)+(bit D : F))=0 →
      v a*v b+v c*v d=0 := by decide
  simp only [edgeProduct, show 2*(2*j)+1=4*j+1 by omega,
    show 2*(2*j+1)=4*j+2 by omega,
    show 2*(2*j+1+1)=4*j+4 by omega] at hpair ⊢
  rw [hv s hs (4*j+1), hv s hs (4*j+2), hv s hs (4*j+3), hv s hs (4*j+4)]
  rw [hv r hr (4*j+1), hv r hr (4*j+2), hv r hr (4*j+3), hv r hr (4*j+4)] at hpair
  exact check _ _ _ _ _ _ _ _ hpair h

theorem quadratic_false_large_left_structure (s : ℕ → ℤ) (k : ℕ) (hk : 4 ≤ k)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hl : ModFourLabel s (k+3) false true false)
    (hd : (matchingPolynomial s (k+3)).natDegree ≤ 3)
    (hcenter : s (halfSize (k+3)-2) = 1) :
    (∀ e < 2*2^k-2, s (4*2^k-3-e) = s e) ∧
    (∀ j < 2^k-1, edgeProduct s (2*j)+edgeProduct s (2*j+1)=0) := by
  let G : ℕ := 2^k
  have hg : 16 ≤ G := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hk
  have hL : halfSize (k+3) = 4*G := by
    unfold halfSize G
    rw [show k+3-1=k+2 by omega, pow_add, Nat.mul_comm]
    rfl
  have hpow : 2^(k+3)=8*G := by rw [pow_add, Nat.mul_comm]; rfl
  obtain ⟨r₀, hr₀, hrl₀, hrc₀, hrd₀, hcancel₀⟩ := quadratic_reference (k+3) (by omega) false
  obtain ⟨r, hr, hrsame, hrpoly⟩ := all_signs r₀ (k+3) hr₀
  have hrl : ModFourLabel r (k+3) false true false := by
    unfold ModFourLabel
    rw [hrpoly]
    exact hrl₀
  have hrc : r (halfSize (k+3)-2) = 1 := (hrsame _ (by omega)).trans hrc₀
  have hrd : (matchingPolynomial r (k+3)).natDegree = 2 := hrpoly ▸ hrd₀
  have hcancel : BlattnerOrdered.PairCancellation r (edges k + 1) := by
    intro j hj
    rw [BlattnerOrdered.leftPairs_add_three] at hj
    rw [hrsame _ (by omega), hrsame _ (by omega)]
    exact hcancel₀ j (by simpa [G] using hj)
  have hrf := BlattnerOrdered.reference_raw_left r hr k (by omega) hrl hrd hcancel
  have hrp (j : ℕ) (hj : j < G-1) := BlattnerOrdered.reference_edgePairs r hr k hrl hrd hcancel j
    (by rw [edges_eq_pow_sub]; omega)
  obtain ⟨hfold, hpair⟩ := quadratic_false_flip_constraints s r (k+3) (by omega)
    (fun i _ => hs i) (fun i _ => hr i) hl hrl hcenter hrc hd hrd.le
  rw [hL] at hfold hpair
  have hp (j : ℕ) (hj : j < G-1) :
      edgeProduct s (2*j)+edgeProduct s (2*j+1)=0 :=
    flip_pairs_transfer s r hs hr j (hrp j hj) (hpair j (by omega))
  refine ⟨?_, hp⟩
  let z : ℕ → F := fun e => (bit (negativeBit s e) : F) + (bit (negativeBit r e) : F)
  rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) (total (4*G) z) with h0 | h1
  · intro e he
    have h := hfold e (by omega)
    dsimp only at h
    simp only [negativeBit, show r (4*G-3-e) = r e from hrf e he] at h
    change _ = total (4*G) z at h
    rw [h0] at h
    simpa using flip_reflection_transfer (s e) (s (4*2^k-3-e)) (r e) 1
      (hs _) (hs _) (hr _) (by simpa [negativeBit, bit] using h) (by simp)
  · exfalso
    have hleft (e : ℕ) (he : e < 2*G-2) : s (4*G-3-e) = -s e := by
      have h := hfold e (by omega)
      dsimp only at h
      simp only [negativeBit, show r (4*G-3-e) = r e from hrf e he] at h
      change _ = total (4*G) z at h
      rw [h1] at h
      simpa using flip_reflection_transfer (s e) (s (4*G-3-e)) (r e) (-1)
        (hs _) (hs _) (hr _) (by simpa [negativeBit, bit] using h) (by simp)
    obtain ⟨hm, hc⟩ := quadratic_label_mirror s (k+3) false (by omega) (fun i _ => hs i) hl
    rw [show 2^(k+3-3)=G by simp [G]] at hm hc
    have hw : BlattnerWordEndpoint.WordRelations s G := by
      refine ⟨hs, ?_, by simpa using hc, hleft, ?_⟩
      · intro i hi
        simpa using hm i hi
      · intro j hj
        simpa only [edgeProduct, show 2*(2*j)+1=4*j+1 by omega,
          show 2*(2*j+1)=4*j+2 by omega,
          show 2*(2*j+1+1)=4*j+4 by omega] using hp j hj
    let n := 2^(k-1)-1
    have hn : n+1=2^(k-1) := Nat.sub_add_cancel (Nat.two_pow_pos _)
    have hGn : G=2*(n+1) := by
      rw [hn]
      dsimp [G]
      conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ']
    have hb := BlattnerWordEndpoint.three_lt_degree_of_word_antifold
      s G n (k-1) hGn hn (by omega) hw
    unfold matchingPolynomial at hd
    rw [hpow] at hd
    omega

end BlattnerAffine

end

section

open Polynomial Matrix BlattnerContinuants BlattnerDecimation BlattnerBounds
open BlattnerDefects BlattnerOrdered

namespace BlattnerAffine

theorem ordinary_fold_degree_two_of_pairs_zero (s : ℕ → ℤ) (k : ℕ) (hk : 4 ≤ k)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hl : ModFourLabel s (k+3) false true false)
    (hp : ∀ j < 2^k-1, edgeProduct s (2*j)+edgeProduct s (2*j+1)=0)
    (hw : ∀ j < 2^k, diagonalWeight s (2*j)=0)
    (hd : (matchingPolynomial s (k+3)).natDegree ≤ 3) :
    (matchingPolynomial s (k+3)).natDegree = 2 := by
  let G : ℕ := 2^k
  have hG : 2 ≤ G := by
    change 2^1 ≤ 2^k
    exact Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (by omega)
  have hpow : 2^(k+3) = 8*G := by rw [pow_add, Nat.mul_comm]; rfl
  obtain ⟨hm, hc⟩ := quadratic_label_mirror s (k+3) false (by omega) (fun i _ => hs i) hl
  rw [show 2^(k+3-3)=G by simp [G]] at hm hc
  obtain ⟨hcen, hr, hedge, hec⟩ := quadratic_reduced_reflection s G false (by omega) hm hc
  have hdiag (i : ℕ) (hi : i < 2*G-1) :
      diagonalWeight s (4*G-2-i) = (-1 : ℤ)^(i+1)*diagonalWeight s i := by
    by_cases hpar : i%2=0
    · simpa [hpar, show i+1=2*(i/2)+1 by omega, pow_succ, pow_mul] using hr i hi
    · simpa [hpar, show i+1=2*(i/2+1) by omega, pow_mul] using hr i hi
  have hpaired (j : ℕ) (hj : j < 2*G-1) (hne : j ≠ G-1) :
      edgeProduct s (2*j) + edgeProduct s (2*j+1) = 0 := by
    by_cases h : j < G-1
    · exact hp j h
    · let p := 2*G-2-j
      have h₀ := hedge (2*p) (by dsimp [p]; omega)
      have h₁ := hedge (2*p+1) (by dsimp [p]; omega)
      rw [show 4*G-3-2*p=2*j+1 by dsimp [p]; omega] at h₀
      rw [show 4*G-3-(2*p+1)=2*j by dsimp [p]; omega] at h₁
      linarith [hp p (by dsimp [p]; omega)]
  have hd' : (signed s 0 (8*G-1)).natDegree ≤ 3 := by
    simpa only [matchingPolynomial, hpow] using hd
  have H := (BlattnerUnitDecimation.defects_eq_zero_and_degree_eq_two_of_odd_diagonals_zero
    s hs G hG (by simpa using hcen) hdiag hedge hec hpaired hw hd').2
  simpa only [matchingPolynomial, hpow] using H

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants BlattnerBounds

namespace BlattnerAffine

def OrdinaryFoldCubicExclusion : Prop :=
  ∀ (s : ℕ → ℤ) (k : ℕ), 4 ≤ k →
    (∀ i, s i = 1 ∨ s i = -1) → ModFourLabel s (k+3) false true false →
    (∀ e < 2*2^k-2, s (4*2^k-3-e) = s e) →
    (∀ j < 2^k-1, edgeProduct s (2*j) + edgeProduct s (2*j+1) = 0) →
    (∃ j < 2^k, diagonalWeight s (2*j) ≠ 0) →
    (matchingPolynomial s (k+3)).natDegree ≠ 3

theorem degree_three_exclusion_of_ordinary_fold (hfold : OrdinaryFoldCubicExclusion)
    (s : ℕ → ℤ) (K : ℕ) (hK : 4 ≤ K) (hs : EdgeSigns s K) :
    (matchingPolynomial s K).natDegree ≠ 3 := by
  intro hd
  obtain ⟨hK', hl, _⟩ := degree_three_remaining_large s K hK hs hd
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 3 := ⟨K-3, by omega⟩
  have hk : 4 ≤ k := by omega
  obtain ⟨t, ht, _, heq⟩ := all_signs s (k+3) hs
  have htl : ModFourLabel t (k+3) false true false := by
    unfold ModFourLabel
    rw [heq]
    exact hl
  have htd : (matchingPolynomial t (k+3)).natDegree = 3 := heq ▸ hd
  have core (r : ℕ → ℤ) (hr : ∀ i, r i = 1 ∨ r i = -1)
      (hrl : ModFourLabel r (k+3) false true false)
      (hrd : (matchingPolynomial r (k+3)).natDegree = 3)
      (hrc : r (halfSize (k+3)-2) = 1) : False := by
    obtain ⟨hf, hp⟩ := quadratic_false_large_left_structure r k hk hr hrl hrd.le hrc
    by_cases hzero : ∀ j < 2^k, diagonalWeight r (2*j) = 0
    · have htwo := ordinary_fold_degree_two_of_pairs_zero r k hk hr hrl hp hzero hrd.le
      omega
    · push Not at hzero
      exact hfold r k hk hr hrl hf hp hzero hrd
  rcases ht (halfSize (k+3)-2) with hc | hc
  · exact core t ht htl htd hc
  · apply core (fun i => -t i) _ (mod_four_label_negate htl)
      ((matchingPolynomial_negate_degree t (k+3)).trans htd) (by simp [hc])
    intro i
    rcases ht i with h | h <;> simp [h]

theorem corless_cubic_multiplicity_exclusion_of_ordinary_fold (hfold : OrdinaryFoldCubicExclusion)
    (s : ℕ → ℤ) (u : ℕ → ℂ) (K : ℕ) (hK : 4 ≤ K) (hs : EdgeSigns s K)
    (hu : ∀ i < 2^K-2, u i ^ 2 = (s i : ℂ)) :
    ((corlessMatrix (2^K-1) u).charpoly).rootMultiplicity 0 ≠ (2^K-1)-6 := by
  intro hm
  exact degree_three_exclusion_of_ordinary_fold hfold s K hK hs
    ((corless_multiplicity_eq_sub_six_iff s u K hK hs hu).mp hm)

end BlattnerAffine

end
