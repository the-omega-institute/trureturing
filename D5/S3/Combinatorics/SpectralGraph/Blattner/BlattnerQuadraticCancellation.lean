/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerQuadraticCancellation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerQuadraticCancellation
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Quadratic Cancellation for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerPairCancellation
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticTrace
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticResidueStructure
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticCounting

section

open Polynomial
open BlattnerBounds (diagonalWeight edgeProduct)
open BlattnerContinuants (interval interval_right interval_fold_square signed)
open scoped BigOperators

namespace BlattnerUnitDecimation

noncomputable section

local notation "W" => diagonalWeight
local notation "B" => edgeProduct

/-- The signed edge weight after the second elimination. -/
def secondEdge (s : ℕ → ℤ) (j : ℕ) : ℤ[X] :=
  -C (B s (2 * j + 1) * B s (2 * j + 2)) * X ^ 4

/-- The left block of the second reduced continuant, after pair cancellation. -/
def leftBlock (s : ℕ → ℤ) (G : ℕ) : ℤ[X] :=
  interval (fun j => 1 - C (W s (2 * j + 1)) * X) (secondEdge s) 0 (G - 1)

/-- The exact factorization used once the odd defect count is zero.
The reflection hypotheses use the indices of the existing spectral bound. -/
theorem signed_factor_of_odd_diagonals_zero (s : ℕ → ℤ) (G : ℕ) (hG : 2 ≤ G)
    (hcenter : W s (2 * G - 1) = 0)
    (hdiag : ∀ i < 2 * G - 1, W s (4 * G - 2 - i) = (-1 : ℤ) ^ (i + 1) * W s i)
    (hedge : ∀ i < 2 * G - 2, B s (4 * G - 3 - i) = -B s i)
    (hcentralEdges : B s (2 * G - 1) = B s (2 * G - 2))
    (hpaired : ∀ j < 2 * G - 1, j ≠ G - 1 → B s (2 * j) + B s (2 * j + 1) = 0)
    (hodd : ∀ j < G, W s (2 * j) = 0) :
    signed s 0 (8 * G - 1) =
      (1 - C (2 * B s (2 * G - 2)) * X ^ 2) * leftBlock s G ^ 2 := by
  let d (i : ℕ) : ℤ[X] := 1 - C (W s i) * X
  let u (i : ℕ) : ℤ[X] := -C (B s i) * X ^ 2
  let D (j : ℕ) : ℤ[X] := d (2 * j + 1) + u (2 * j) + u (2 * j + 1)
  have first : signed s 0 (8 * G - 1) = interval d u 0 (2 * (2 * G - 1) + 1) := by
    simpa only [show 2 * (2 * (2 * G - 1) + 1) + 1 = 8 * G - 1 by omega] using
      signed_eq_reduced_interval s (2 * (2 * G - 1) + 1)
  have hunit (j : ℕ) (hj : j ≤ 2 * G - 1) : d (2 * j) = 1 := by
    have hz : W s (2 * j) = 0 := by
      by_cases hjG : j < G
      · exact hodd j hjG
      · have hr := hdiag (2 * (2 * G - 1 - j)) (by omega)
        rw [show 4 * G - 2 - 2 * (2 * G - 1 - j) = 2 * j by omega,
          hodd (2 * G - 1 - j) (by omega), mul_zero] at hr
        exact hr
    simp [d, hz]
  have second : interval d u 0 (2 * (2 * G - 1) + 1) =
      interval D (secondEdge s) 0 (2 * G - 1) := by
    rw [interval_unit_decimation d u (2 * G - 1) hunit]
    congr 1
    funext j
    simp only [u, secondEdge, map_mul]
    ring
  have hplain (j : ℕ) (hj : j < 2 * G - 1) (hne : j ≠ G - 1) :
      D j = d (2 * j + 1) := by
    have hp : C (B s (2 * j)) + C (B s (2 * j + 1)) = 0 := by
      rw [← map_add, hpaired j hj hne, map_zero]
    change d (2 * j + 1) + -C (B s (2 * j)) * X ^ 2 +
      -C (B s (2 * j + 1)) * X ^ 2 = d (2 * j + 1)
    calc
      _ = d (2 * j + 1) - (C (B s (2 * j)) + C (B s (2 * j + 1))) * X ^ 2 := by ring
      _ = _ := by rw [hp, zero_mul, sub_zero]
  have hmiddle : D (G - 1) = 1 - C (2 * B s (2 * G - 2)) * X ^ 2 := by
    dsimp only [D, d, u]
    rw [show 2 * (G - 1) + 1 = 2 * G - 1 by omega,
      show 2 * (G - 1) = 2 * G - 2 by omega, hcenter, hcentralEdges]
    simp only [map_zero, zero_mul, sub_zero, map_mul, map_ofNat]
    ring
  have hD (j : ℕ) (hj : j ≤ G - 2) : D j = D (2 * G - 2 - j) := by
    rw [hplain j (by omega) (by omega), hplain (2 * G - 2 - j) (by omega) (by omega)]
    have hr := hdiag (2 * j + 1) (by omega)
    rw [show 4 * G - 2 - (2 * j + 1) = 2 * (2 * G - 2 - j) + 1 by omega,
      show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul] at hr
    norm_num at hr
    simp only [d, hr]
  have hU (j : ℕ) (hj : j < G - 2) : secondEdge s j = secondEdge s (2 * G - 3 - j) := by
    unfold secondEdge
    rw [show 2 * (2 * G - 3 - j) + 1 = 4 * G - 3 - (2 * j + 2) by omega,
      show 2 * (2 * G - 3 - j) + 2 = 4 * G - 3 - (2 * j + 1) by omega,
      hedge (2 * j + 2) (by omega), hedge (2 * j + 1) (by omega),
      neg_mul_neg, mul_comm (B s (2 * j + 2))]
  have hcancel : secondEdge s (G - 2) + secondEdge s (G - 1) = 0 := by
    have hr := hedge (2 * G - 3) (by omega)
    rw [show 4 * G - 3 - (2 * G - 3) = 2 * G by omega] at hr
    unfold secondEdge
    rw [show 2 * (G - 2) + 1 = 2 * G - 3 by omega,
      show 2 * (G - 2) + 2 = 2 * G - 2 by omega,
      show 2 * (G - 1) + 1 = 2 * G - 1 by omega,
      show 2 * (G - 1) + 2 = 2 * G by omega, hcentralEdges, hr]
    simp only [mul_neg, map_neg, neg_neg, map_mul]
    ring
  have hfold := interval_fold_square D (secondEdge s) 0 (G - 2)
    (fun j hj => by
      simpa only [Nat.zero_add, show G - 2 + 2 + (G - 2 - j) = 2 * G - 2 - j by omega]
        using hD j hj)
    (fun j hj => by
      simpa only [Nat.zero_add,
        show G - 2 + 2 + (G - 2 - 1 - j) = 2 * G - 3 - j by omega] using hU j hj)
    (by simpa only [Nat.zero_add, show G - 2 + 1 = G - 1 by omega] using hcancel)
  rw [Nat.zero_add, show G - 2 + 1 = G - 1 by omega,
    show G - 2 + 2 + (G - 1) = 2 * G - 1 by omega, hmiddle] at hfold
  have hleft (n : ℕ) (hn : n ≤ G - 1) :
      interval D (secondEdge s) 0 n =
        interval (fun j => d (2 * j + 1)) (secondEdge s) 0 n := by
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one =>
        simpa only [BlattnerContinuants.interval_one] using hplain 0 (by omega) (by omega)
    | more n ih₀ ih₁ =>
        rw [interval_right D, interval_right (fun j => d (2 * j + 1))]
        simp only [Nat.zero_add, hplain (n + 1) (by omega) (by omega),
          ih₀ (by omega), ih₁ (by omega)]
  rw [first, second, hfold, hleft _ le_rfl]
  rfl

/-- Apply the factorization and the low-coefficient identities to the
original degree hypothesis and the existing left defect count. -/
theorem defects_eq_zero_and_degree_eq_two_of_odd_diagonals_zero
    (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (G : ℕ) (hG : 2 ≤ G)
    (hcenter : W s (2 * G - 1) = 0)
    (hdiag : ∀ i < 2 * G - 1, W s (4 * G - 2 - i) = (-1 : ℤ) ^ (i + 1) * W s i)
    (hedge : ∀ i < 2 * G - 2, B s (4 * G - 3 - i) = -B s i)
    (hcentralEdges : B s (2 * G - 1) = B s (2 * G - 2))
    (hpaired : ∀ j < 2 * G - 1, j ≠ G - 1 → B s (2 * j) + B s (2 * j + 1) = 0)
    (hodd : ∀ j < G, W s (2 * j) = 0)
    (hd : (signed s 0 (8 * G - 1)).natDegree ≤ 3) :
    BlattnerDefects.defectCount s (2 * G - 1) = 0 ∧
      (signed s 0 (8 * G - 1)).natDegree = 2 := by
  let P := leftBlock s G
  let F : ℤ[X] := 1 - C (2 * B s (2 * G - 2)) * X ^ 2
  let c (i : ℕ) : ℤ := -W s (2 * i + 1)
  let v (i : ℕ) : ℤ[X] := -C (B s (2 * i + 1) * B s (2 * i + 2)) * X
  have hv : (fun i => (X : ℤ[X]) ^ 3 * v i) = secondEdge s := by
    funext i
    simp only [v, secondEdge]
    ring
  have hc := BlattnerContinuants.interval_low_coeff c v 0 (G - 1)
  dsimp only at hc
  rw [hv] at hc
  simp only [Nat.zero_add] at hc
  have hlin : (fun i => (1 : ℤ[X]) + C (c i) * X) =
      fun i => 1 - C (W s (2 * i + 1)) * X := by
    funext i
    simp [c, sub_eq_add_neg]
  rw [hlin] at hc
  change P.coeff 0 = 1 ∧ P.coeff 1 = _ ∧ 2 * P.coeff 2 + _ = _ at hc
  obtain ⟨hP0, hP1, hP2⟩ := hc
  have hPne : P ≠ 0 := by
    intro h
    simp [h] at hP0
  have hb : 2 * B s (2 * G - 2) ≠ 0 := by
    rcases hs (2 * (2 * G - 2) + 1) with h₀ | h₀ <;>
      rcases hs (2 * ((2 * G - 2) + 1)) with h₁ | h₁ <;>
      norm_num [edgeProduct, h₀, h₁]
  have hF : F.natDegree = 2 := by
    dsimp only [F]
    rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_C_mul_X_pow 2 _ hb]
    rw [natDegree_one, natDegree_C_mul_X_pow 2 _ hb]
    decide
  have hFne : F ≠ 0 := by
    intro h
    simp [h] at hF
  have hfactor : signed s 0 (8 * G - 1) = F * P ^ 2 :=
    signed_factor_of_odd_diagonals_zero s G hG hcenter hdiag hedge hcentralEdges hpaired hodd
  rw [hfactor, natDegree_mul hFne (pow_ne_zero _ hPne), hF, natDegree_pow] at hd
  have hP : P = 1 := by
    rw [eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega), hP0, map_one]
  have hsum : ∑ i ∈ Finset.range (G - 1), c i ^ 2 = 0 := by
    rw [hP] at hP1 hP2
    simp only [coeff_one, Nat.one_ne_zero, ite_false, OfNat.ofNat_ne_zero] at hP1 hP2
    rw [← hP1] at hP2
    simpa using hP2
  have hz := (Finset.sum_sq_eq_zero_iff (Finset.range (G - 1)) c).mp hsum
  constructor
  · rw [BlattnerDefects.defectCount, Finset.card_filter_eq_zero_iff]
    intro i hi hne
    rw [Finset.mem_range] at hi
    by_cases he : i % 2 = 0
    · exact hne (by rw [show i = 2 * (i / 2) by omega]; exact hodd _ (by omega))
    · have h := hz (i / 2) (Finset.mem_range.mpr (by omega))
      change -W s (2 * (i / 2) + 1) = 0 at h
      exact hne (by rw [show i = 2 * (i / 2) + 1 by omega]; exact neg_eq_zero.mp h)
  · rw [hfactor, hP, one_pow, mul_one, hF]

end
end BlattnerUnitDecimation

end

section

open Polynomial BlattnerContinuants BlattnerBounds BlattnerDefects
open BlattnerFoldCount BlattnerAffine BlattnerAffine.Cubic

namespace BlattnerOrdered

private theorem folded_edgeSign {n : ℕ} (u : Word n) (b : Bool) (e : ℕ) (he : e < 2*n+2) : edgeSign (fold false u b) e =
      if e < n then edgeSign u e else
        if e = n then sign b else
          if e = n+1 then -sign b else edgeSign u (2*n+1-e) := by
  simp [edgeSign, fold, he]
  split <;> rename_i h
  · rfl
  · by_cases h₀ : e = n
    · simp [h₀]
    · by_cases h₁ : e = n+1
      · simp [h₁]
      · simp [h₀, h₁, show 2*n+1-e < n by omega]

private theorem folded_edgePair {n : ℕ} (u : Word n) (b : Bool)
    (hn : n % 2 = 0)
    (hu : ∀ j, 2*j+1 < n → edgeSign u (2*j+1) = -edgeSign u (2*j))
    (j : ℕ) (hj : 2*j+1 < 2*n+2) :
    edgeSign (fold false u b) (2*j+1) = -edgeSign (fold false u b) (2*j) := by
  rw [folded_edgeSign u b _ hj, folded_edgeSign u b _ (by omega)]
  by_cases h : 2*j < n
  · simpa only [ite_eq_left h, ite_eq_left (show 2*j+1 < n by omega)] using hu j (by omega)
  by_cases hc : 2*j = n
  · simp [hc]
  have hj' : 2*(n-j)+1 < n := by omega
  rw [ite_eq_right h, ite_eq_right (show ¬ 2*j+1 < n by omega), ite_eq_right hc,
    ite_eq_right (show 2*j+1 ≠ n by omega), ite_eq_right (show 2*j ≠ n+1 by omega),
    ite_eq_right (show 2*j+1 ≠ n+1 by omega),
    show 2*n+1-(2*j+1) = 2*(n-j) by omega,
    show 2*n+1-2*j = 2*(n-j)+1 by omega, hu _ hj', neg_neg]

private theorem nilpotent_edgePair (k : ℕ) (u : Word (edges k))
    (hu : u ∈ nilpotentFamily k) (j : ℕ) (hj : 2*j+1 < edges k) :
    edgeSign u (2*j+1) = -edgeSign u (2*j) := by
  induction k generalizing j with
  | zero => simp [edges] at hj
  | succ k ih =>
    obtain ⟨b, v, hv, rfl⟩ := hu
    have hne : edges k % 2 = 0 := by cases k <;> simp [edges]
    exact folded_edgePair v b hne (fun i hi => ih v hv i hi) j hj

private theorem reducedLeft_edgeProduct (t : ℕ → ℤ) (ht : ∀ i, t i = 1 ∨ t i = -1)
    (k i : ℕ) (hi : i < edges k) :
    edgeSign (reducedLeft t k) i = -edgeProduct t i := by
  rw [edgeSign, dite_eq_left hi]
  change sign (decide (-(t (2*i+1)*t (2*i+2)) = 1)) = _
  rw [edgeProduct, show 2*(i+1)=2*i+2 by omega]
  apply sign_of_decide
  rcases ht (2*i+1) with h | h <;> rcases ht (2*i+2) with h' | h' <;> norm_num [h, h']

private theorem reference_nilpotent (t : ℕ → ℤ) (ht : ∀ i, t i = 1 ∨ t i = -1)
    (k : ℕ) (hl : ModFourLabel t (k+3) false true false)
    (hd : (matchingPolynomial t (k+3)).natDegree = 2)
    (hc : PairCancellation t (edges k+1)) :
    reducedLeft t k ∈ nilpotentFamily k := by
  have hm := quadraticMirror_of_label t k false (fun i _ => ht i) hl
  have hsize := ordered_size k
  unfold matchingPolynomial at hd
  rw [show 2^(k+3)-1=4*(edges k+1)+3 by omega] at hd
  exact (signed_degree_two_iff_nilpotent_of_pairCancellation t k false ht hm hc).mp hd

theorem reference_edgePairs (t : ℕ → ℤ) (ht : ∀ i, t i = 1 ∨ t i = -1)
    (k : ℕ) (hl : ModFourLabel t (k+3) false true false)
    (hd : (matchingPolynomial t (k+3)).natDegree = 2)
    (hc : PairCancellation t (edges k+1)) :
    ∀ j, 2*j+1 < edges k → edgeProduct t (2*j)+edgeProduct t (2*j+1)=0 := by
  have hn := reference_nilpotent t ht k hl hd hc
  intro j hj
  have h := nilpotent_edgePair k _ hn j hj
  rw [reducedLeft_edgeProduct t ht k (2*j+1) hj,
    reducedLeft_edgeProduct t ht k (2*j) (by omega), neg_neg] at h
  linarith

private theorem prefix_four (G : ℕ) (z : ℕ → F) (j : ℕ) (hj : j < G-1)
    (he : prefixSum (4*G) z (4*j+2) = prefixSum (4*G) z (4*j+6)) :
    z (4*j+1)+z (4*j+2)+z (4*j+3)+z (4*j+4)=0 := by
  have h₀ := prefix_succ (4*G) z (4*j+2) (by omega) (by omega)
  have h₁ := prefix_succ (4*G) z (4*j+3) (by omega) (by omega)
  have h₂ := prefix_succ (4*G) z (4*j+4) (by omega) (by omega)
  have h₃ := prefix_succ (4*G) z (4*j+5) (by omega) (by omega)
  change prefixSum (4*G) z (4*j+3) =
    prefixSum (4*G) z (4*j+2) + z (4*j+1) at h₀
  change prefixSum (4*G) z (4*j+4) =
    prefixSum (4*G) z (4*j+3) + z (4*j+2) at h₁
  change prefixSum (4*G) z (4*j+5) =
    prefixSum (4*G) z (4*j+4) + z (4*j+3) at h₂
  change prefixSum (4*G) z (4*j+6) =
    prefixSum (4*G) z (4*j+5) + z (4*j+4) at h₃
  linear_combination -h₀-h₁-h₂-h₃-he

private theorem paired_products_transfer
    (s t : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (ht : ∀ i, t i = 1 ∨ t i = -1)
    (j : ℕ) (htPair : edgeProduct t (2*j) + edgeProduct t (2*j+1) = 0)
    (hflip : let z : ℕ → F := fun i => (bit (negativeBit s i) : F) + (bit (negativeBit t i) : F)
      z (4*j+1)+z (4*j+2)+z (4*j+3)+z (4*j+4)=0) :
    edgeProduct s (2*j) + edgeProduct s (2*j+1) = 0 := by
  let v (b : Bool) : ℤ := if b then -1 else 1
  have value (u : ℕ → ℤ) (hu : ∀ i, u i = 1 ∨ u i = -1) (i : ℕ) :
      u i = v (negativeBit u i) := by
    rcases hu i with h | h <;> simp [v, negativeBit, h]
  have check : ∀ (a b c d e f g h : Bool),
      v e*v f+v g*v h=0 →
      ((bit a : F)+(bit e : F))+((bit b : F)+(bit f : F))+
      ((bit c : F)+(bit g : F))+((bit d : F)+(bit h : F))=0 →
      v a*v b+v c*v d=0 := by decide
  simp only [edgeProduct, show 2*(2*j)+1=4*j+1 by omega,
    show 2*(2*j+1)=4*j+2 by omega,
    show 2*(2*j+1+1)=4*j+4 by omega] at htPair ⊢
  rw [value s hs (4*j+1), value s hs (4*j+2), value s hs (4*j+3), value s hs (4*j+4)]
  rw [value t ht (4*j+1), value t ht (4*j+2), value t ht (4*j+3), value t ht (4*j+4)]
    at htPair
  exact check _ _ _ _ _ _ _ _ htPair hflip

theorem square_label_left_products_normalized (s : ℕ → ℤ) (k : ℕ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hl : ModFourLabel s (k+3) false true false)
    (hd : (matchingPolynomial s (k+3)).natDegree = 2)
    (hc : s (halfSize (k+3)-2) = 1) :
    ∀ j < 2^k-1, edgeProduct s (2*j)+edgeProduct s (2*j+1)=0 := by
  obtain ⟨t, ht, htl, htd, htp, p, q, hpref⟩ :=
    quadraticPrefixes_of_degree_two s k false (fun i _ => hs i) hl hd hc
  let G : ℕ := 2^k
  have hG : 0 < G := Nat.two_pow_pos _
  have hlen := leftPairs_add_three k
  change edges k+1 = 2*G-1 at hlen
  have he : edges k = 2*G-2 := by omega
  have H := (zero_cubic_prefixes G hG _ p q hpref).1
  intro j hj
  change j < G-1 at hj
  apply paired_products_transfer s t hs ht j (reference_edgePairs t ht k htl htd htp j (by omega))
  exact prefix_four G _ j hj ((H (4*j+2) (by omega) (by omega) (by omega)).trans
      (H (4*j+6) (by omega) (by omega) (by omega)).symm)

theorem square_label_cancel_of_odd_diagonals_zero (k : ℕ) (hk : 1 ≤ k)
    (w : LabelWords (k+3) false true false)
    (hodd : ∀ j < 2^k, diagonalWeight (edgeSign w.1) (2*j) = 0) :
    PairCancellation (edgeSign w.1) (edges k+1) := by
  let G : ℕ := 2^k
  have hG : 2 ≤ G := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hk
  let s := edgeSign w.1
  have hs : ∀ i, s i = 1 ∨ s i = -1 := edgeSign_sign w.1
  have hlen : edges k+1 = 2*G-1 := leftPairs_add_three k
  have hd := w.2.2
  change (polynomial w.1).natDegree = 2 at hd
  rw [polynomial_eq_signed, hlen, show 4*(2*G-1)+3=8*G-1 by omega] at hd
  change (signed s 0 (8*G-1)).natDegree = 2 at hd
  have hdM : (matchingPolynomial s (k+3)).natDegree = 2 := w.2.2
  have hleft : ∀ j < G-1, edgeProduct s (2*j)+edgeProduct s (2*j+1)=0 := by
    rcases hs (halfSize (k+3)-2) with hp | hn
    · exact square_label_left_products_normalized s k hs w.2.1 hdM hp
    · have hs' (i : ℕ) : -s i = 1 ∨ -s i = -1 := by
        rcases hs i with h | h <;> simp [h]
      have hd' := (matchingPolynomial_negate_degree s (k+3)).trans hdM
      have ht := square_label_left_products_normalized (fun i => -s i) k hs'
        (mod_four_label_negate w.2.1) hd' (by simp [hn])
      intro j hj
      simpa only [edgeProduct, neg_mul_neg] using ht j hj
  obtain ⟨hm, hc⟩ := quadratic_label_mirror s (k+3) false (by omega)
    (fun i _ => hs i) w.2.1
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
    · exact hleft j h
    · let p := 2*G-2-j
      have h₀ := hedge (2*p) (by dsimp [p]; omega)
      have h₁ := hedge (2*p+1) (by dsimp [p]; omega)
      rw [show 4*G-3-2*p=2*j+1 by dsimp [p]; omega] at h₀
      rw [show 4*G-3-(2*p+1)=2*j by dsimp [p]; omega] at h₁
      linarith [hleft p (by dsimp [p]; omega)]
  have hN := (BlattnerUnitDecimation.defects_eq_zero_and_degree_eq_two_of_odd_diagonals_zero
    s hs G hG (by simpa using hcen) hdiag hedge hec hpaired hodd (hd.le.trans (by decide))).1
  rw [defectCount, Finset.card_filter_eq_zero_iff] at hN
  intro j hj
  have hz := not_not.mp (hN j (Finset.mem_range.mpr (by omega)))
  unfold diagonalWeight at hz
  change s (2*j+1) = -s (2*j)
  linarith

theorem reference_raw_left (t : ℕ → ℤ) (ht : ∀ i, t i = 1 ∨ t i = -1)
    (k : ℕ) (hk : 1 ≤ k) (hl : ModFourLabel t (k+3) false true false)
    (hd : (matchingPolynomial t (k+3)).natDegree = 2)
    (hc : PairCancellation t (edges k+1)) :
    ∀ e < 2*2^k-2, t (4*2^k-3-e) = t e := by
  let G : ℕ := 2^k
  have hG : 2 ≤ G := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hk
  have hlen : edges k+1 = 2*G-1 := leftPairs_add_three k
  have he : edges k = 2*G-2 := by omega
  let u (j : ℕ) := t (2*j)
  have hp (j : ℕ) (hj : j < edges k) :
      edgeSign (reducedLeft t k) j = u j * u (j+1) := by
    rw [reducedLeft_edgeProduct t ht k j hj, edgeProduct, hc j (by omega)]
    simp [u]
  have hreflect (j : ℕ) (hj : j < G-1) :
      u (2*G-3-j) * u (2*G-2-j) =
        if j = G-2 then -(u j * u (j+1)) else u j * u (j+1) := by
    have hn := reference_nilpotent t ht k hl hd hc
    obtain ⟨l, hlk⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
    let v := reducedLeft t k
    have hv : v ∈ nilpotentFamily k := hn
    have htail : ∀ (i : ℕ), i < G-1 →
        edgeSign v (2*G-3-i) =
          if i = G-2 then -edgeSign v i else edgeSign v i := by
      revert v
      rw [hlk]
      intro v hv i hi
      obtain ⟨b, p, _, hfold⟩ := hv
      rw [← hfold]
      change @edgeSign (2*edges l+2) (fold false p b) (2*G-3-i) =
        if i = G-2 then -edgeSign (fold false p b) i else edgeSign (fold false p b) i
      have hℓ : edges l = G-2 := by
        have hx : edges k = 2*edges l+2 := by rw [hlk, edges]
        omega
      rw [folded_edgeSign p b (2*G-3-i) (by omega), folded_edgeSign p b i (by omega)]
      by_cases hmid : i = G-2
      · have hi' : i = edges l := by omega
        have hr : 2*G-3-i = edges l+1 := by omega
        subst i
        simp [hr, hℓ]
      · have hi' : i < edges l := by omega
        have hr₀ : ¬ 2*G-3-i < edges l := by omega
        have hr₁ : 2*G-3-i ≠ edges l := by omega
        have hr₂ : 2*G-3-i ≠ edges l+1 := by omega
        rw [ite_eq_right hr₀, ite_eq_right hr₁, ite_eq_right hr₂, ite_eq_left hi',
          ite_eq_right hmid, show 2*edges l+1-(2*G-3-i)=i by omega]
    have h := htail j hj
    change edgeSign (reducedLeft t k) _ = _ at h
    rw [hp _ (by omega), hp j (by omega), show 2*G-3-j+1=2*G-2-j by omega] at h
    exact h
  have hu (j : ℕ) : u j ≠ 0 := by rcases ht (2*j) with h | h <;> simp [u, h]
  have hsign (d : ℕ) (hd : d ≤ G-2) : u (2*G-2-(G-2-d)) = -u (G-2-d) := by
    induction d with
    | zero =>
      simp only [Nat.sub_zero]
      have hh := hreflect (G-2) (by omega)
      rw [ite_eq_left rfl,
        show 2*G-3-(G-2)=G-2+1 by omega] at hh
      have heq : u (G-2+1) * u (2*G-2-(G-2)) =
          u (G-2+1) * (-u (G-2)) := by linarith
      exact mul_left_cancel₀ (hu _) heq
    | succ d ih =>
      let j := G-2-(d+1)
      have hj : j+1 = G-2-d := by dsimp [j]; omega
      have hh := hreflect j (by dsimp [j]; omega)
      have hprev := ih (by omega)
      rw [← hj, show 2*G-2-(j+1)=2*G-3-j by dsimp [j]; omega] at hprev
      rw [ite_eq_right (by dsimp [j]; omega), hprev] at hh
      have heq : u (j+1) * u (2*G-2-j) = u (j+1) * (-u j) := by linarith
      exact mul_left_cancel₀ (hu _) heq
  have hsign' (j : ℕ) (hj : j < G-1) : u (2*G-2-j) = -u j := by
    have hh := hsign (G-2-j) (by omega)
    rwa [show G-2-(G-2-j)=j by omega] at hh
  intro e he'
  change e < 2*G-2 at he'
  change t (4*G-3-e) = t e
  let j := e/2
  have hj : j < G-1 := by dsimp [j]; omega
  have h := hsign' j hj
  change t (2*(2*G-2-j)) = -t (2*j) at h
  by_cases hpar : e%2=0
  · rw [show e=2*j by dsimp [j]; omega, show 4*G-3-2*j=2*(2*G-2-j)+1 by omega,
      hc _ (by omega), h, neg_neg]
  · rw [show e=2*j+1 by dsimp [j]; omega, show 4*G-3-(2*j+1)=2*(2*G-2-j) by omega,
      h, hc _ (by omega)]

theorem square_label_left_reflection_normalized (s : ℕ → ℤ) (k : ℕ) (hk : 1 ≤ k)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hl : ModFourLabel s (k+3) false true false)
    (hd : (matchingPolynomial s (k+3)).natDegree = 2)
    (hc : s (halfSize (k+3)-2) = 1) :
    ∃ a : Bool, ∀ e < 2*2^k-2, s (4*2^k-3-e) = if a then -s e else s e := by
  obtain ⟨t, ht, htl, htd, htp, p, q, hpref⟩ :=
    quadraticPrefixes_of_degree_two s k false (fun i _ => hs i) hl hd hc
  let G : ℕ := 2^k
  have hG : 2 ≤ G := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hk
  let z : ℕ → F := fun i => (bit (negativeBit s i) : F) + (bit (negativeBit t i) : F)
  have hflip := (zero_cubic_prefixes G (by omega) z p q hpref).2
  let a := decide (total (4*G) z = 1)
  refine ⟨a, ?_⟩
  intro e he
  change e < 2*G-2 at he
  let f := 4*G-3-e
  change s f = if a then -s e else s e
  have hr : t f = t e := reference_raw_left t ht k hk htl htd htp e he
  have hh := hflip (e+1) (by omega) (by omega)
  rw [show e+1-1=e by omega, show 4*G-2-(e+1)=f by dsimp [f]; omega] at hh
  have ha : total (4*G) z = (bit a : F) := by
    have hbin : ∀ y : F, y = (bit (decide (y=1)) : F) := by decide
    exact hbin _
  rw [ha] at hh
  change (bit (negativeBit s e) : F) + (bit (negativeBit t e) : F) +
    ((bit (negativeBit s f) : F) + (bit (negativeBit t f) : F)) = (bit a : F) at hh
  rcases hs e with h | h <;> rcases hs f with h' | h' <;> rcases ht e with h'' | h'' <;>
    cases ha' : a <;> simp [hr, h, h', h'', negativeBit, bit, ha'] at hh ⊢ <;>
    (revert hh; decide)


end BlattnerOrdered

end

section

open Polynomial BlattnerBounds BlattnerFoldCount

namespace BlattnerOrdered

/-- The square label only requires the vanishing of the odd diagonals
(one-based) of the first decimation. -/
theorem card_degree_two_of_odd_diagonals_zero (K : ℕ) (hK : 4 ≤ K)
    (hodd : ∀ k ≥ 1, ∀ w : LabelWords (k+3) false true false,
      ∀ j < 2^k, diagonalWeight (edgeSign w.1) (2*j) = 0) :
    Nat.card {w : Fin (2^K-2) → Bool // (polynomial w).natDegree = 2} = 3*2^(K-1) :=
  card_degree_two K hK
    (fun k hk w => square_label_cancel_of_odd_diagonals_zero k hk w (hodd k hk w))
    cancellationComplete_true

end BlattnerOrdered

end

section

open Polynomial Matrix BlattnerContinuants BlattnerBounds BlattnerDefects
open BlattnerAffine BlattnerDecimation BlattnerFoldCount

namespace BlattnerOrdered

private theorem sum_two_root_squares_lt (rs : Multiset ℂ)
    (hc : rs.card = 2) (hr : ∀ z ∈ rs, ‖z‖ < 4) :
    ‖(rs.map fun z => z ^ 2).sum‖ < 32 := by
  obtain ⟨z, w, rfl⟩ := Multiset.card_eq_two.mp hc
  have hz := hr z (by simp)
  have hw := hr w (by simp)
  have hz' : ‖z ^ 2‖ < 16 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have hw' : ‖w ^ 2‖ < 16 := by rw [norm_pow]; nlinarith [norm_nonneg w]
  simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton] using
    (norm_add_le (z ^ 2) (w ^ 2)).trans_lt (by linarith : ‖z ^ 2‖ + ‖w ^ 2‖ < 32)

theorem four_defects_at_most_of_quadratic_mirror
    (s : ℕ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (G : ℕ) (a : Bool) (hG : 0 < G)
    (hm : ∀ i < 4*G-2, s (8*G-3-i) =
      if a ^^ decide (i%4<2) then -s i else s i)
    (hc : s (4*G-1) = if a then s (4*G-2) else -s (4*G-2))
    (hd : (signed s 0 (8*G-1)).natDegree = 2) :
    defectCount s (2*G-1) ≤ 4 ∧
      (defectCount s (2*G-1) = 4 → a = false ∧ edgeProduct s (2*G-2) = -1) := by
  let E := decimated (pathWeight s) (4*G-1)
  let N := defectCount s (2*G-1)
  let b := edgeProduct s (2*G-2)
  have hsize : 8*G-1 = 2*(4*G-1)+1 := by omega
  have hc' : (E.charpoly.roots.filter (· ≠ 0)).card = 2 := by
    rw [BlattnerTrace.card_nonzero_roots]
    change (decimated (pathWeight s) (4*G-1)).charpolyRev.natDegree = 2
    rw [← signed_int_eq_charpolyRev s hs, natDegree_map_eq_of_injective Int.cast_injective,
      ← hsize]
    exact hd
  have hn := sum_two_root_squares_lt (E.charpoly.roots.filter (· ≠ 0)) hc'
    (fun z hz => decimated_root_norm_lt_four _ (pathWeight_norm s) _ z
      (isRoot_of_mem_roots (Multiset.mem_filter.mp hz).1))
  rw [← BlattnerTrace.trace_sq_eq_sum_nonzero_roots,
    trace_sq_of_quadratic_mirror s hs G a hG hm hc] at hn
  have hreal := (Complex.re_le_norm _).trans_lt hn
  change (8 * (N : ℂ) + 4 * ((bit a : ℂ) + (b : ℂ))).re < 32 at hreal
  have hreal' : 8 * (N : ℝ) + 4 * ((bit a : ℝ) + (b : ℝ)) < 32 := by
    simpa [Complex.mul_re] using hreal
  have htraceInt : 8 * (N : ℤ) + 4 * ((bit a : ℤ) + b) < 32 := by
    exact_mod_cast hreal'
  have hb : b = 1 ∨ b = -1 := by
    dsimp [b, edgeProduct]
    rcases hs (2*(2*G-2)+1) with h | h <;>
      rcases hs (2*(2*G-2+1)) with h' | h' <;> norm_num [h, h']
  change N ≤ 4 ∧ (N = 4 → a = false ∧ b = -1)
  rcases hb with hb | hb <;> cases a <;> simp [hb, bit] at htraceInt ⊢ <;> omega

end BlattnerOrdered

end

section

open Polynomial Matrix BlattnerBounds BlattnerDefects BlattnerDecimation

namespace BlattnerOrdered

private theorem sum_filter_nonzero (rs : Multiset ℂ) :
    (rs.filter (· ≠ 0)).sum = rs.sum := by
  induction rs using Multiset.induction_on with
  | empty => simp
  | cons a rs ih => by_cases hz : a = 0 <;> simp [hz, ih]

theorem roots_of_degree_two {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℂ)
    (hd : E.charpolyRev.natDegree = 2) :
    ∃ z v : ℂ, E.charpoly.IsRoot z ∧ E.charpoly.IsRoot v ∧
      z + v = E.trace ∧ z^2 + v^2 = (E^2).trace := by
  let rs := E.charpoly.roots.filter (· ≠ 0)
  have hc : rs.card = 2 := (BlattnerTrace.card_nonzero_roots E).trans hd
  obtain ⟨z, v, h⟩ := Multiset.card_eq_two.mp hc
  have hz : z ∈ rs := by rw [h]; simp
  have hv : v ∈ rs := by rw [h]; simp
  refine ⟨z, v, isRoot_of_mem_roots (Multiset.mem_filter.mp hz).1,
    isRoot_of_mem_roots (Multiset.mem_filter.mp hv).1, ?_, ?_⟩
  · rw [Matrix.trace_eq_sum_roots_charpoly, ← sum_filter_nonzero]
    change z + v = rs.sum
    rw [h]
    simp [Multiset.insert_eq_cons]
  · rw [BlattnerTrace.trace_sq_eq_sum_nonzero_roots]
    change z^2 + v^2 = (rs.map (· ^ 2)).sum
    rw [h]
    simp [Multiset.insert_eq_cons]

theorem trace_sq_real_lt_of_re_sum_four (z v : ℂ) (hz : ‖z‖ < 4) (hv : ‖v‖ < 4)
    (h : (z+v).re = 4 ∨ (z+v).re = -4) :
    (z^2+v^2).re < 16 := by
  have zlt := (Complex.re_le_norm z).trans_lt hz
  have vlt := (Complex.re_le_norm v).trans_lt hv
  have zgt := (neg_le_abs z.re).trans_lt ((Complex.abs_re_le_norm z).trans_lt hz)
  have vgt := (neg_le_abs v.re).trans_lt ((Complex.abs_re_le_norm v).trans_lt hv)
  rw [Complex.add_re] at h
  rw [Complex.add_re, pow_two, pow_two, Complex.mul_re, Complex.mul_re]
  rcases h with h | h
  · have hp : 0 < z.re * v.re := mul_pos (by linarith) (by linarith)
    nlinarith [congrArg (· ^ 2) h, sq_nonneg z.im, sq_nonneg v.im]
  · have hp : 0 < z.re * v.re := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    nlinarith [congrArg (· ^ 2) h, sq_nonneg z.im, sq_nonneg v.im]

end BlattnerOrdered

end
