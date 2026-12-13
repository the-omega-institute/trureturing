/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCorlessMatrix
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCorlessMatrix
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: The multiplicity of zero in the tridiagonal matrix is determined by the continuant degree. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticResidueStructure
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicUniform

section

open Polynomial BlattnerContinuants BlattnerBounds BlattnerDefects
open BlattnerAffine.Cubic

namespace BlattnerAffine

theorem quadratic_false_coeff_three_dvd_eight (s : ℕ → ℤ) (K : ℕ) (hK : 7 ≤ K)
    (hs : EdgeSigns s K) (hl : ModFourLabel s K false true false)
    (hd : (matchingPolynomial s K).natDegree ≤ 3) :
    (8 : ℤ) ∣ (matchingPolynomial s K).coeff 3 := by
  let G : ℕ := 2^(K-3)
  have hG : 16 ≤ G := by
    change 2^4 ≤ 2^(K-3)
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
  have core (s : ℕ → ℤ) (hs : EdgeSigns s K) (hl : ModFourLabel s K false true false)
      (hd : (matchingPolynomial s K).natDegree ≤ 3)
      (hcenter : s (halfSize K-2) = 1) : (8 : ℤ) ∣ (matchingPolynomial s K).coeff 3 := by
    obtain ⟨t, ht, hts, heq⟩ := all_signs s K hs
    have ht' : EdgeSigns t K := fun i _ => ht i
    have htl : ModFourLabel t K false true false := by unfold ModFourLabel; rw [heq]; exact hl
    have htd : (matchingPolynomial t K).natDegree ≤ 3 := heq ▸ hd
    have htc : t (halfSize K-2) = 1 := (hts _ (by omega)).trans hcenter
    obtain ⟨r, hrs, hrl, hrc, hrd, hrp⟩ := quadratic_reference K (by omega) false
    let D := matchingPolynomial t K
    let R := matchingPolynomial r K
    let v : ℕ → F := fun e => (bit (negativeBit t e) : F) + (bit (negativeBit r e) : F)
    let p : F := (((D.coeff 1 - R.coeff 1) / 4 : ℤ) : F)
    let q : F := (((D.coeff 2 - R.coeff 2) / 4 : ℤ) : F)
    let γ : F := ((D.coeff 3 / 4 : ℤ) : F)
    have hprefix (u : ℕ) (hu : 0 < u) (hU : u < halfSize K) :=
      quadratic_prefix_of_reference t r K (by omega) false ht' hrs htl hrl htc hrc htd hrd.le
        (quadratic_column_formula K false (by omega)) u hu hU
    have hpref : QuadraticPrefixes (4*G) false v p q γ := by
      rw [← hL]
      intro u hu hU
      exact (hprefix u hu hU).2
    have hv (j : ℕ) (hj : j < 2*G-1) :
        v (2*j) + v (2*j+1) = ind (diagonalWeight t j ≠ 0) :=
      defect_bit_of_flips t r j (ht _) (ht _) (hrs _ (by omega)) (hrp j hj)
    have hpair (j : ℕ) (hj : j < 2*G-1) :
        ind (diagonalWeight t j ≠ 0) + ind (diagonalWeight t (2*G-2-j) ≠ 0) =
          γ * ind (j%2=0) := by
      have hh := flip_pairs_of_quadratic_prefixes G (by omega) hGe false v p q γ hpref j hj
      change (v (2*j) + v (2*j+1)) +
        (v (2*(2*G-2-j)) + v (2*(2*G-2-j)+1)) = _ at hh
      rw [hv j hj, hv _ (by omega)] at hh
      exact hh
    obtain ⟨hm, hc⟩ := quadratic_label_mirror t K false (by omega) ht' htl
    have hdd : (signed t 0 (8*G-1)).natDegree ≤ 3 := by
      unfold matchingPolynomial at htd
      rwa [hsize] at htd
    have hN := defects_le_six_of_quadratic_mirror t ht G false (by omega) hm hc hdd
    have hind : ∀ x : F, x = 0 ∨ x = 1 := by decide
    have hγ : γ = 0 := by
      rcases hind γ with h0 | h1
      · exact h0
      · exfalso
        let f (i : ℕ) := if diagonalWeight t (2*i) ≠ 0 then 2*i else 2*G-2-2*i
        have hinj : Set.InjOn f (Finset.range (G/2)) := by
          intro i hi j hj hij
          have hi' : i < G/2 := Finset.mem_range.mp hi
          have hj' : j < G/2 := Finset.mem_range.mp hj
          dsimp [f] at hij
          split at hij <;> split at hij <;> omega
        have hsubset : (Finset.range (G/2)).image f ⊆
            (Finset.range (2*G-1)).filter (fun j => diagonalWeight t j ≠ 0) := by
          intro j hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          have hi' := Finset.mem_range.mp hi
          have hbound : 2*i < 2*G-1 := by omega
          have hh := hpair (2*i) hbound
          rw [h1, one_mul, show ind ((2*i)%2=0) = 1 by simp [ind]] at hh
          dsimp [f]
          split
          · rename_i hn
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbound, hn⟩
          · rename_i hn
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            by_contra hn'
            simp [ind, hn, hn'] at hh
        have hh := Finset.card_le_card hsubset
        rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hh
        change G/2 ≤ defectCount t (2*G-1) at hh
        omega
    have h4 : (4 : ℤ) ∣ D.coeff 3 := (hprefix 1 (by omega) (by omega)).1
    have h2 : (2 : ℤ) ∣ D.coeff 3 / 4 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hγ
    change (8 : ℤ) ∣ (matchingPolynomial s K).coeff 3
    rw [← heq]
    change (8 : ℤ) ∣ D.coeff 3
    omega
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

open Polynomial BlattnerContinuants BlattnerBounds BlattnerDefects Matrix

namespace BlattnerAffine

/-- A cubic word must have the residue label `x²`. At the boundary
`K = 6` its cubic coefficient is divisible by four and at every larger
size it is divisible by eight. -/
theorem degree_three_remaining (s : ℕ → ℤ) (K : ℕ) (hK : 4 ≤ K)
    (hs : EdgeSigns s K) (hd : (matchingPolynomial s K).natDegree = 3) :
    (K = 6 ∨ 7 ≤ K) ∧ ModFourLabel s K false true false ∧
      (4 : ℤ) ∣ (matchingPolynomial s K).coeff 3 ∧
      (7 ≤ K → (8 : ℤ) ∣ (matchingPolynomial s K).coeff 3) := by
  obtain ⟨hlarge, a, hl, hdiv⟩ := quadratic_label_of_degree_three s K hK hs hd
  have h₃ : (matchingPolynomial s K).coeff 3 ≠ 0 := by
    rw [← hd, ← leadingCoeff, leadingCoeff_ne_zero]
    intro hz
    simp [hz] at hd
  cases a
  · exact ⟨by omega, hl, hdiv, fun h => quadratic_false_coeff_three_dvd_eight s K h hs hl hd.le⟩
  · exact (h₃ (quadratic_true_coeff_three_zero s K hlarge hs hl hd.le)).elim

/-- The paper's matrix, whose two off-diagonals have opposite signs. -/
def corlessMatrix (m : ℕ) (u : ℕ → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => if i.val+1 = j.val then u i.val
    else if j.val+1 = i.val then -u j.val else 0

private theorem diag_conj_corless (m : ℕ) (u : ℕ → ℂ) :
    corlessMatrix m u = Matrix.diagonal (fun i : Fin m => Complex.I ^ i.val) *
      BlattnerDecimation.adjacency (fun i => Complex.I * u i) m *
      Matrix.diagonal (fun i : Fin m => (-Complex.I) ^ i.val) := by
  ext i j : 1
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, BlattnerDecimation.adjacency_apply]
  have hpow (k : ℕ) : Complex.I ^ k * (-Complex.I) ^ k = 1 := by
    rw [← mul_pow, mul_neg, ← pow_two, Complex.I_sq, neg_neg, one_pow]
  have hI : Complex.I * (-Complex.I) = 1 := by
    rw [mul_neg, ← pow_two, Complex.I_sq, neg_neg]
  by_cases h₁ : i.val+1 = j.val
  · simp only [corlessMatrix, h₁, ite_true]
    rw [← h₁, pow_succ]
    calc
      u i.val = u i.val * (Complex.I ^ i.val * (-Complex.I) ^ i.val) *
          (Complex.I * (-Complex.I)) := by rw [hpow, hI, mul_one, mul_one]
      _ = _ := by ring
  · by_cases h₂ : j.val+1 = i.val
    · simp only [corlessMatrix, h₁, ite_false, h₂, ite_true]
      rw [← h₂, pow_succ]
      calc
        -u j.val = u j.val * (Complex.I ^ j.val * (-Complex.I) ^ j.val) * Complex.I^2 := by
          rw [hpow, Complex.I_sq, mul_one, mul_neg_one]
        _ = _ := by ring
    · simp [corlessMatrix, h₁, h₂]

private theorem corless_charpoly (m : ℕ) (u : ℕ → ℂ) :
    (corlessMatrix m u).charpoly =
      (BlattnerDecimation.adjacency (fun i => Complex.I * u i) m).charpoly := by
  let d : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun i => Complex.I ^ i.val)
  let e : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun i => (-Complex.I) ^ i.val)
  let A := BlattnerDecimation.adjacency (fun i => Complex.I * u i) m
  have hd : e * d = 1 := by
    dsimp [e, d]
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← mul_pow, neg_mul, ← pow_two, Complex.I_sq, neg_neg, one_pow]
  rw [diag_conj_corless]
  change (d * A * e).charpoly = A.charpoly
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, hd, one_mul]

/-- Conjecture 5.3 uses algebraic multiplicity at zero for this matrix. -/
theorem corless_zero_multiplicity (s : ℕ → ℤ) (u : ℕ → ℂ) (K : ℕ) (hK : 4 ≤ K)
    (hs : EdgeSigns s K)
    (hu : ∀ i < 2^K-2, u i ^ 2 = (s i : ℂ)) :
    ((corlessMatrix (2^K-1) u).charpoly).rootMultiplicity 0 =
      (2^K-1) - 2*(matchingPolynomial s K).natDegree := by
  let h := halfSize K - 1
  have hsize : 2^K-1 = 2*h+1 := by
    have hL := dyadicSize K (by omega)
    have hp : 0 < halfSize K := Nat.two_pow_pos _
    dsimp [h]
    omega
  let a : ℕ → ℂ := fun i => Complex.I * u i
  have hA : ∀ i < 2^K-2, a i ^ 2 = -(s i : ℂ) := by
    intro i hi
    dsimp [a]
    rw [mul_pow, Complex.I_sq, hu i hi, neg_one_mul]
  obtain ⟨t, ht, hts, hP⟩ := all_signs s K hs
  let b : ℕ → ℂ := fun i => if i < 2^K-2 then a i else pathWeight t i
  have hb : ∀ i, b i ^ 2 = -(t i : ℂ) := by
    intro i
    by_cases hi : i < 2^K-2
    · simp only [b, ite_eq_left hi, hA i hi, hts i hi]
    · simpa only [b, ite_eq_right hi] using pathWeight_sq t ht i
  have hab : BlattnerDecimation.adjacency a (2^K-1) =
      BlattnerDecimation.adjacency b (2^K-1) := by
    ext i j : 1
    rw [BlattnerDecimation.adjacency_apply, BlattnerDecimation.adjacency_apply]
    split
    · rename_i H
      exact (ite_eq_left (by have := j.isLt; omega)).symm
    · split
      · rename_i H
        exact (ite_eq_left (by have := i.isLt; omega)).symm
      · rfl
  have hrev : (corlessMatrix (2^K-1) u).charpolyRev =
      ((matchingPolynomial s K).map (Int.castRingHom ℂ)).comp (X^2) := by
    rw [← Matrix.reverse_charpoly, corless_charpoly]
    change (BlattnerDecimation.adjacency a (2^K-1)).charpoly.reverse = _
    rw [Matrix.reverse_charpoly, hab, hsize, BlattnerDecimation.adjacency_charpolyRev,
      ← BlattnerDecimation.signed_eq_charpolyRev b (fun i => t i) hb,
      ← hP, matchingPolynomial, hsize]
    congr 1
    induction (2*h+1 : ℕ) using Nat.twoStepInduction with
    | zero => simp [signed, D5.S3.Combinatorics.NarayanaStrip.CiglerStripProductAlgebra.cont]
    | one => simp
    | more n ih₀ ih₁ =>
        rw [signed_step, signed_step, Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_mul, map_C, map_X, ← ih₀, ← ih₁]
        rfl
  have hdeg : (corlessMatrix (2^K-1) u).charpolyRev.natDegree =
      2*(matchingPolynomial s K).natDegree := by
    rw [hrev, natDegree_comp, natDegree_map_eq_of_injective Int.cast_injective,
      natDegree_X_pow, Nat.mul_comm]
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree']
  have hM := ((corlessMatrix (2^K-1) u).charpoly).natDegree_eq_reverse_natDegree_add_natTrailingDegree
  rw [Matrix.reverse_charpoly, hdeg, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hM
  omega

/-- The forbidden multiplicity and degree conditions in Conjecture 5.3 are equivalent. -/
theorem corless_multiplicity_eq_sub_six_iff (s : ℕ → ℤ) (u : ℕ → ℂ)
    (K : ℕ) (hK : 4 ≤ K) (hs : EdgeSigns s K)
    (hu : ∀ i < 2^K-2, u i ^ 2 = (s i : ℂ)) :
    ((corlessMatrix (2^K-1) u).charpoly).rootMultiplicity 0 = (2^K-1)-6 ↔
      (matchingPolynomial s K).natDegree = 3 := by
  rw [corless_zero_multiplicity s u K hK hs hu]
  have hpow : 16 ≤ 2^K := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hK
  omega

end BlattnerAffine

end
