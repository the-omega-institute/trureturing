/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerQuadraticResidueStructure
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerQuadraticResidueStructure
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Quadratic Residue Structure for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticTrace
import Mathlib.Algebra.Polynomial.Expand
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerOrderedWords
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticResidueColumns
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerPairCancellation
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicCoordinateRows
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticCounting

section

open Polynomial BlattnerContinuants
open BlattnerBounds (diagonalWeight edgeProduct)

namespace BlattnerAffine

private theorem interval_congr_range {R : Type*} [CommSemiring R]
    (d w e v : ℕ → R) (a n : ℕ)
    (hd : ∀ i < n, d (a + i) = e (a + i))
    (hw : ∀ i, i + 1 < n → w (a + i) = v (a + i)) :
    interval d w a n = interval e v a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hd 0 (by omega)
  | more n ih₀ ih₁ =>
      rw [interval_right, interval_right, Nat.add_assoc a n 1, hd (n + 1) (by omega), hw n (by omega),
        ih₀ (fun i hi => hd i (by omega)) (fun i hi => hw i (by omega)),
        ih₁ (fun i hi => hd i (by omega)) (fun i hi => hw i (by omega))]

private theorem center_diagonal_change {R : Type*} [CommRing R] (d e w : ℕ → R) (m : ℕ)
    (hde : ∀ i < m + 2 + (m + 1), i ≠ m + 1 → d i = e i) :
    interval d w 0 (m + 2 + (m + 1)) =
      interval e w 0 (m + 2 + (m + 1)) +
        (d (m + 1) - e (m + 1)) * interval e w 0 (m + 1) *
          interval e w (m + 2) (m + 1) := by
  rw [interval_center d w 0 m m, interval_center e w 0 m m]
  simp only [Nat.zero_add]
  have hc (a n : ℕ) (ha : a + n ≤ m + 2 + (m + 1))
      (hv : ∀ i < n, a + i ≠ m + 1) : interval d w a n = interval e w a n :=
    interval_congr_range _ _ _ _ _ _ (fun i hi => hde _ (by omega) (hv i hi)) (fun _ _ => rfl)
  rw [hc 0 (m + 1) (by omega) (by omega), hc 0 m (by omega) (by omega),
    hc (m + 2) (m + 1) (by omega) (by omega), hc (m + 3) m (by omega) (by omega)]
  ring

/-- If only the central pair fails to cancel, the degree-three coefficient has
the same value as the linear coefficient of an even polynomial, hence is zero. -/
theorem coeff_three_zero_of_pair_cancellation (s : ℕ → ℤ) (G : ℕ) (hG : 0 < G)
    (hd : ∀ i < 4 * G - 1, i ≠ 2 * G - 1 → diagonalWeight s i = 0)
    (he : ∀ i < 2 * G - 2, edgeProduct s (4 * G - 3 - i) = -edgeProduct s i) :
    (signed s 0 (8 * G - 1)).coeff 3 = 0 := by
  let m := 2 * G - 2
  let v : ℕ → ℤ := fun i => -edgeProduct s i
  let S : ℤ[X] := signed v 0 (m + 2 + (m + 1))
  let P : ℤ[X] := signed v 0 (m + 1)
  let Q : ℤ[X] := P * P.comp (-X)
  let d : ℕ → ℤ[X] := fun i => 1 - C (diagonalWeight s i) * X
  let w : ℕ → ℤ[X] := fun i => C (v i) * X^2
  have hcomp (a n : ℕ) : interval (fun _ => 1) w a n = (signed v a n).comp (X^2) := by
    rw [signed_eq_interval]
    change _ = (Polynomial.compRingHom (X^2 : ℤ[X])) _
    rw [interval_map]
    simp [w]
  have hsym : (P.comp (-X)) = signed v (m + 2) (m + 1) := by
    rw [signed_comp_neg_X]
    apply signed_reverse
    intro i hi
    simp only [Nat.zero_add, v, neg_neg]
    have he' := he i (by dsimp [m] at hi; omega)
    rw [show m + 2 + (m + 1 - 2 - i) = 4 * G - 3 - i by dsimp [m]; omega,
      he', neg_neg]
  have hpoly : signed s 0 (8 * G - 1) = S.comp (X^2) -
      C (diagonalWeight s (m + 1)) * X * Q.comp (X^2) := by
    have hsize : 8 * G - 1 = 2 * (m + 2 + (m + 1)) + 1 := by dsimp [m]; omega
    rw [hsize, BlattnerUnitDecimation.signed_eq_reduced_interval]
    have hw : (fun j => -C (edgeProduct s j) * X ^ 2) = w := by
      funext j
      simp [w, v]
    rw [hw]
    change interval d w 0 _ = _
    rw [center_diagonal_change d (fun _ => 1) w m (fun i hi hn => by
      simp [d, hd i (by dsimp [m] at hi; omega) (by dsimp [m] at hn; omega)]),
      hcomp, hcomp, hcomp]
    change S.comp (X^2) + (d (m + 1) - 1) * P.comp (X^2) *
      (signed v (m + 2) (m + 1)).comp (X^2) = _
    rw [← hsym]
    simp only [d, Q, mul_comp]
    ring
  have hQ : Q.coeff 1 = 0 := by
    have hpc : (P.comp (-X)).coeff 1 = -P.coeff 1 := by
      change ((signed v 0 (m + 1)).comp (-X)).coeff 1 = _
      rw [signed_comp_neg_X, signed_coeff_eq_sum_matchings, signed_coeff_eq_sum_matchings,
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro M hM
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp ((mem_matchings _ _ _).mp hM).1
      simp
    rw [show Q.coeff 1 = P.coeff 0 * (P.comp (-X)).coeff 1 +
      P.coeff 1 * (P.comp (-X)).coeff 0 by simp [Q, coeff_mul, Finset.Nat.antidiagonal_succ]]
    simp [hpc, P, coeff_zero_eq_eval_zero, eval_comp]
    ring
  rw [hpoly, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul]
  have h₁ : (S.comp (X ^ 2)).coeff 3 = 0 := by
    rw [← expand_eq_comp_X_pow, coeff_expand (by decide : 0 < 2)]
    norm_num
  have h₂ : (Q.comp (X ^ 2)).coeff 2 = Q.coeff 1 := by
    rw [← expand_eq_comp_X_pow, coeff_expand (by decide : 0 < 2)]
    norm_num
  rw [h₁, h₂, hQ]
  ring

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants BlattnerBounds BlattnerDefects BlattnerFoldCount
open BlattnerAffine.Cubic

namespace BlattnerAffine

theorem matchingPolynomial_negate_degree (s : ℕ → ℤ) (K : ℕ) :
    (matchingPolynomial (fun i => -s i) K).natDegree = (matchingPolynomial s K).natDegree := by
  have h : matchingPolynomial (fun i => -s i) K = (matchingPolynomial s K).comp (-X) :=
    (signed_comp_neg_X s 0 (2^K-1)).symm
  rw [h, natDegree_comp]
  simp

theorem quadratic_reference (K : ℕ) (hK : 6 ≤ K) (a : Bool) :
    ∃ t : ℕ → ℤ, EdgeSigns t K ∧ ModFourLabel t K a true false ∧
      t (halfSize K - 2) = 1 ∧ (matchingPolynomial t K).natDegree = 2 ∧
      ∀ j < 2 * 2^(K-3) - 1, t (2*j+1) = -t (2*j) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 3 := ⟨K-3, by omega⟩
  have h := BlattnerOrdered.card_paired_degree_two k a
  have hpos : 0 < Nat.card {w : BlattnerOrdered.OrderedWord (k+3) //
      ModFourLabel (edgeSign w) (k+3) a true false ∧
      (BlattnerOrdered.polynomial w).natDegree = 2 ∧
      BlattnerOrdered.PairCancellation (edgeSign w) (edges k+1)} := by
    rw [h]
    exact Nat.two_pow_pos _
  obtain ⟨⟨w, hl, hd, hc⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  let t := edgeSign w
  have hs : EdgeSigns t (k+3) := fun i _ => edgeSign_sign w i
  have hr : edges k + 1 = 2 * 2 ^ (k+3-3) - 1 := by
    rw [edges_eq_pow_sub, Nat.add_sub_cancel, pow_succ']
    have := Nat.two_pow_pos k
    omega
  have hpair : ∀ j < 2 * 2^(k+3-3) - 1, t (2*j+1) = -t (2*j) := by
    rw [← hr]
    exact hc
  rcases edgeSign_sign w (halfSize (k+3)-2) with hp | hn
  · exact ⟨t, hs, hl, hp, hd, hpair⟩
  · refine ⟨fun i => -t i, ?_, mod_four_label_negate hl, ?_,
      (matchingPolynomial_negate_degree t (k+3)).trans hd, ?_⟩
    · intro i hi
      rcases hs i hi with hh | hh <;> simp [hh]
    · change -(edgeSign w _) = 1
      rw [hn]
      decide
    · intro j hj
      change -t (2*j+1) = -(-t (2*j))
      rw [hpair j hj]

theorem all_signs (s : ℕ → ℤ) (K : ℕ) (hs : EdgeSigns s K) :
    ∃ t : ℕ → ℤ, (∀ i, t i = 1 ∨ t i = -1) ∧
      (∀ e < 2^K-2, t e = s e) ∧ matchingPolynomial t K = matchingPolynomial s K := by
  let t : ℕ → ℤ := fun e => if e < 2^K-2 then s e else 1
  refine ⟨t, ?_, fun e he => ite_eq_left he, ?_⟩
  · intro i
    by_cases hi : i < 2^K-2
    · simpa only [t, ite_eq_left hi] using hs i hi
    · exact Or.inl (ite_eq_right hi)
  · unfold matchingPolynomial
    ext d
    rw [signed_coeff_eq_sum_matchings, signed_coeff_eq_sum_matchings]
    apply Finset.sum_congr rfl
    intro M hM
    apply Finset.prod_congr rfl
    intro e he
    have h := ((mem_matchings _ _ _).mp hM).2.1 e he
    simp [t, show e < 2^K-2 by omega]

theorem defect_bit_of_flips (s t : ℕ → ℤ) (j : ℕ)
    (hs₀ : s (2*j) = 1 ∨ s (2*j) = -1) (hs₁ : s (2*j+1) = 1 ∨ s (2*j+1) = -1)
    (ht₀ : t (2*j) = 1 ∨ t (2*j) = -1) (ht : t (2*j+1) = -t (2*j)) :
    let v : ℕ → F := fun e => (bit (negativeBit s e) : F) + (bit (negativeBit t e) : F)
    v (2*j) + v (2*j+1) = ind (diagonalWeight s j ≠ 0) := by
  rcases hs₀ with h₁ | h₁ <;> rcases hs₁ with h₂ | h₂ <;> rcases ht₀ with h₃ | h₃ <;>
    simp only [ht, negativeBit, h₁, h₂, h₃, diagonalWeight, ind, bit] <;> decide

theorem quadratic_true_coeff_three_zero (s : ℕ → ℤ) (K : ℕ) (hK : 6 ≤ K)
    (hs : EdgeSigns s K) (hl : ModFourLabel s K true true false)
    (hd : (matchingPolynomial s K).natDegree ≤ 3) :
    (matchingPolynomial s K).coeff 3 = 0 := by
  let G : ℕ := 2^(K-3)
  have hG : 8 ≤ G := by
    change 2^3 ≤ 2^(K-3)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hGe : G%2 = 0 := by
    dsimp [G]
    rw [show K-3 = K-4+1 by omega, pow_succ]
    omega
  have hL : halfSize K = 4 * G := by
    unfold halfSize G
    rw [show K-1 = 2+(K-3) by omega, pow_add]
    rfl
  have hsize : 2^K = 8*G := by have := dyadicSize K (by omega); omega
  have core (s : ℕ → ℤ) (hs : EdgeSigns s K) (hl : ModFourLabel s K true true false)
      (hd : (matchingPolynomial s K).natDegree ≤ 3)
      (hcenter : s (halfSize K-2) = 1) : (matchingPolynomial s K).coeff 3 = 0 := by
    obtain ⟨t, ht, hts, heq⟩ := all_signs s K hs
    have ht' : EdgeSigns t K := fun i _ => ht i
    have htl : ModFourLabel t K true true false := by unfold ModFourLabel; rw [heq]; exact hl
    have htd : (matchingPolynomial t K).natDegree ≤ 3 := heq ▸ hd
    have htc : t (halfSize K-2) = 1 := (hts _ (by omega)).trans hcenter
    obtain ⟨r, hrs, hrl, hrc, hrd, hrp⟩ := quadratic_reference K hK true
    let D := matchingPolynomial t K
    let R := matchingPolynomial r K
    let v : ℕ → F := fun e => (bit (negativeBit t e) : F) + (bit (negativeBit r e) : F)
    let p : F := (((D.coeff 1 - R.coeff 1) / 4 : ℤ) : F)
    let q : F := (((D.coeff 2 - R.coeff 2) / 4 : ℤ) : F)
    let γ : F := ((D.coeff 3 / 4 : ℤ) : F)
    have hprefix (u : ℕ) (hu : 0 < u) (hU : u < halfSize K) :=
      quadratic_prefix_of_reference t r K hK true ht' hrs htl hrl htc hrc htd hrd.le
        (quadratic_column_formula K true (by omega)) u hu hU
    have hpref : QuadraticPrefixes (4*G) true v p q γ := by
      rw [← hL]
      intro u hu hU
      exact (hprefix u hu hU).2
    have hpair (j : ℕ) (hj : j < 2*G-1) :
        ind (diagonalWeight t j ≠ 0) = γ * ind (j%2=0) := by
      have hh := flip_pairs_of_quadratic_prefixes G (by omega) hGe true v p q γ hpref j hj
      change v (2*j) + v (2*j+1) = _ at hh
      rw [← hh]
      exact (defect_bit_of_flips t r j (ht _) (ht _) (hrs _ (by omega)) (hrp j hj)).symm
    obtain ⟨hm, hc⟩ := quadratic_label_mirror t K true (by omega) ht' htl
    have hdd : (signed t 0 (8*G-1)).natDegree ≤ 3 := by
      unfold matchingPolynomial at htd
      rwa [hsize] at htd
    have hN := defects_le_six_of_quadratic_mirror t ht G true (by omega) hm hc hdd
    have hind : ∀ x : F, x = 0 ∨ x = 1 := by decide
    have hγ : γ = 0 := by
      rcases hind γ with h0 | h1
      · exact h0
      · exfalso
        have hinj : Set.InjOn (fun j : ℕ => 2*j) (Finset.range G) := by
          intro i _ j _ hij
          change 2*i = 2*j at hij
          omega
        have hsubset : (Finset.range G).image (fun j => 2*j) ⊆
            (Finset.range (2*G-1)).filter (fun j => diagonalWeight t j ≠ 0) := by
          intro j hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          have hi' := Finset.mem_range.mp hi
          have hbound : 2*i < 2*G-1 := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbound, ?_⟩
          have hh := hpair (2*i) hbound
          rw [h1, one_mul] at hh
          by_contra hn
          have hz : diagonalWeight t (2*i) = 0 := by simpa using hn
          simp [ind, hz, show (2*i)%2=0 by omega] at hh
        have hh := Finset.card_le_card hsubset
        rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hh
        change G ≤ defectCount t (2*G-1) at hh
        omega
    have hleft (j : ℕ) (hj : j < 2*G-1) : diagonalWeight t j = 0 := by
      have hh := hpair j hj
      rw [hγ, zero_mul] at hh
      by_contra hn
      simp [ind, hn] at hh
    obtain ⟨_, hdiag, hedge, _⟩ := quadratic_reduced_reflection t G true (by omega) hm hc
    have hdiag' (j : ℕ) (hj : j < 4*G-1) (hne : j ≠ 2*G-1) : diagonalWeight t j = 0 := by
      by_cases hj' : j < 2*G-1
      · exact hleft j hj'
      · let i := 4*G-2-j
        have hi : i < 2*G-1 := by dsimp [i]; omega
        have hh := hdiag i hi
        have he : 4*G-2-i = j := by dsimp [i]; omega
        rw [he, hleft i hi, neg_zero, ite_self] at hh
        exact hh
    rw [← heq, matchingPolynomial, hsize]
    exact coeff_three_zero_of_pair_cancellation t G (by omega) hdiag' hedge
  have hindex : halfSize K-2 < 2^K-2 := by omega
  rcases hs _ hindex with hp | hn
  · exact core s hs hl hd hp
  · have hs' : EdgeSigns (fun i => -s i) K := by
      intro i hi
      rcases hs i hi with h | h <;> simp [h]
    have hd' : (matchingPolynomial (fun i => -s i) K).natDegree ≤ 3 :=
      (matchingPolynomial_negate_degree s K).trans_le hd
    have hz := core (fun i => -s i) hs' (mod_four_label_negate hl) hd' (by simp [hn])
    unfold matchingPolynomial at hz
    rw [signed_coeff_negate] at hz
    norm_num at hz
    exact hz

end BlattnerAffine

end

section

open Polynomial BlattnerContinuants BlattnerBounds BlattnerFoldCount BlattnerAffine
open BlattnerAffine.Cubic

namespace BlattnerOrdered

theorem halfSize_add_three (k : ℕ) : halfSize (k+3) = 4 * 2^k := by
  unfold halfSize
  rw [show k+3-1 = 2+k by omega, pow_add]
  rfl

theorem leftPairs_add_three (k : ℕ) : edges k+1 = 2*2^k-1 := by
  rw [edges_eq_pow_sub, pow_succ']
  have := Nat.two_pow_pos k
  omega

private theorem normalized_reference (k : ℕ) (a : Bool) :
    ∃ t : ℕ → ℤ, (∀ i, t i = 1 ∨ t i = -1) ∧ ModFourLabel t (k+3) a true false ∧
      t (halfSize (k+3) - 2) = 1 ∧ (matchingPolynomial t (k+3)).natDegree = 2 ∧
      PairCancellation t (edges k+1) := by
  have h := BlattnerOrdered.card_paired_degree_two k a
  have hpos : 0 < Nat.card {w : BlattnerOrdered.OrderedWord (k+3) //
      ModFourLabel (edgeSign w) (k+3) a true false ∧
      (BlattnerOrdered.polynomial w).natDegree = 2 ∧
      BlattnerOrdered.PairCancellation (edgeSign w) (edges k+1)} := by
    rw [h]
    exact Nat.two_pow_pos _
  obtain ⟨⟨w, hl, hd, hc⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  let t := edgeSign w
  have hs : ∀ i, t i = 1 ∨ t i = -1 := edgeSign_sign w
  rcases edgeSign_sign w (halfSize (k+3)-2) with hp | hn
  · exact ⟨t, hs, hl, hp, hd, hc⟩
  · refine ⟨fun i => -t i, ?_, mod_four_label_negate hl, ?_,
      (matchingPolynomial_negate_degree t (k+3)).trans hd, ?_⟩
    · intro i
      rcases hs i with hh | hh <;> simp [hh]
    · change -(edgeSign w _) = 1
      rw [hn]
      decide
    · intro j hj
      change -t (2*j+1) = -(-t (2*j))
      exact congrArg Neg.neg (hc j hj)

theorem quadraticPrefixes_of_degree_two (s : ℕ → ℤ) (k : ℕ) (a : Bool)
    (hs : EdgeSigns s (k+3)) (hl : ModFourLabel s (k+3) a true false)
    (hd : (matchingPolynomial s (k+3)).natDegree = 2)
    (hc : s (halfSize (k+3)-2) = 1) :
    ∃ t : ℕ → ℤ, (∀ i, t i = 1 ∨ t i = -1) ∧ ModFourLabel t (k+3) a true false ∧
      (matchingPolynomial t (k+3)).natDegree = 2 ∧ PairCancellation t (edges k+1) ∧
      ∃ p q : F,
        QuadraticPrefixes (4*2^k) a
          (fun e => (bit (negativeBit s e) : F) + (bit (negativeBit t e) : F)) p q 0 := by
  obtain ⟨t, ht, htl, htc, htd, htp⟩ := normalized_reference k a
  let D := matchingPolynomial s (k+3)
  let R := matchingPolynomial t (k+3)
  let p : F := (((D.coeff 1 - R.coeff 1) / 4 : ℤ) : F)
  let q : F := (((D.coeff 2 - R.coeff 2) / 4 : ℤ) : F)
  refine ⟨t, ht, htl, htd, htp, p, q, ?_⟩
  rw [← halfSize_add_three]
  let L := halfSize (k+3)
  have hD := matchingPolynomial_eq_fiber s (k+3) a true false (by omega) hs hl
  have hR := matchingPolynomial_eq_fiber t (k+3) a true false (by omega) (fun i _ => ht i) htl
  have hz : D.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by change D.natDegree = 2 at hd; omega)
  have hsD : D.natDegree ≤ 3 := hd.le.trans (by decide)
  have hrD : R.natDegree ≤ 2 := htd.le
  change D = _ at hD
  change R = _ at hR
  rw [hD] at hsD
  rw [hR] at hrD
  have h := (flipCorrection_eq_cubic (L-1) _ (negativeBit s) (negativeBit t)
    (normalized_negativeBit hc) (normalized_negativeBit htc) hsD hrD).2
  rw [← hD, ← hR, hz] at h
  simp only [Int.zero_ediv, Int.cast_zero, map_zero, zero_mul, add_zero] at h
  intro u hu hU
  apply quadratic_prefix_of_columns L a _ _ p q 0
    (quadratic_column_formula (k+3) a (by omega)) ?_ u hu hU
  simpa only [p, q, map_zero, zero_mul, add_zero] using h

theorem pairCancellation_true_of_degree_two (k : ℕ) (hk : 1 ≤ k)
    (w : LabelWords (k+3) true true false) :
    PairCancellation (edgeSign w.1) (edges k+1) := by
  have core (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
      (hl : ModFourLabel s (k+3) true true false)
      (hd : (matchingPolynomial s (k+3)).natDegree = 2)
      (hc : s (halfSize (k+3)-2) = 1) : PairCancellation s (edges k+1) := by
    obtain ⟨t, ht, _, _, htp, p, q, hpref⟩ :=
      quadraticPrefixes_of_degree_two s k true (fun i _ => hs i) hl hd hc
    let G : ℕ := 2^k
    have hGe : G % 2 = 0 := by
      dsimp [G]
      rw [show k = (k-1)+1 by omega, pow_succ]
      omega
    have hG : 0 < G := Nat.two_pow_pos _
    have hpair : edges k+1 = 2*G-1 := leftPairs_add_three k
    intro j hj
    have h := flip_pairs_of_quadratic_prefixes G hG hGe true _ p q 0 hpref j (by omega)
    simp only [ite_true, zero_mul] at h
    rw [defect_bit_of_flips s t j (hs _) (hs _) (ht _) (htp j hj)] at h
    by_contra hn
    have hne : diagonalWeight s j ≠ 0 := by
      unfold diagonalWeight
      intro hz
      apply hn
      linarith
    simp [ind, hne] at h
  let s := edgeSign w.1
  rcases edgeSign_sign w.1 (halfSize (k+3)-2) with hp | hn
  · exact core s (edgeSign_sign w.1) w.2.1 w.2.2 hp
  · have hs (i : ℕ) : (-s i) = 1 ∨ (-s i) = -1 := by
      rcases edgeSign_sign w.1 i with h | h <;> simp [s, h]
    have hd := (matchingPolynomial_negate_degree s (k+3)).trans w.2.2
    have h := core (fun i => -s i) hs (mod_four_label_negate w.2.1) hd (by simp [s, hn])
    intro j hj
    have he := h j hj
    change -s (2*j+1) = -(-s (2*j)) at he
    exact neg_injective he

theorem cancellationComplete_true : CancellationComplete true :=
  pairCancellation_true_of_degree_two

end BlattnerOrdered

end
