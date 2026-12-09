/- GID: D5/S3/Quantum/Information/GramGeometry/FiveByFiveFlatProductPurity
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/FiveByFiveFlatProductPurity
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: A spectral bound and octonion compression determine the maximum five-by-five real flat product purity and its equality spectrum. -/

import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum
import D5.S3.QuantumBounds.SpectralTracePrefix
import Mathlib.Analysis.Matrix.Order

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix Finset
open scoped MatrixOrder RealInnerProductSpace

namespace D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity

open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum (five_by_five_tail_prefix_bounds)

private def prefixSum (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, x i

private theorem prefixSum_succ (x : ℕ → ℝ) (n : ℕ) :
    prefixSum x (n + 1) = prefixSum x n + x n :=
  sum_range_succ _ _

private theorem prefix_sub (x y : ℕ → ℝ) (n : ℕ) :
    prefixSum (fun i => x i - y i) n = prefixSum x n - prefixSum y n :=
  sum_sub_distrib x y

private theorem partial_summation (a b : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), a i * b i) =
      prefixSum a (n + 1) * b n +
        ∑ i ∈ range n, prefixSum a (i + 1) * (b i - b (i + 1)) := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [sum_range_succ _ (n + 1), ih, sum_range_succ _ n, prefixSum_succ a (n + 1)]
    ring

private theorem squared_distance_add_energy_le_of_prefix {n : ℕ} {x y : ℕ → ℝ}
    (hx : ∀ i < n, x (i + 1) ≤ x i)
    (hpre : ∀ i ≤ n, prefixSum x i ≤ prefixSum y i)
    (htrace : prefixSum x (n + 1) = prefixSum y (n + 1)) :
    (∑ i ∈ range (n + 1), (y i - x i) ^ 2) + (∑ i ∈ range (n + 1), x i ^ 2) ≤
      ∑ i ∈ range (n + 1), y i ^ 2 := by
  have h := partial_summation (fun i => y i - x i) x n
  rw [prefix_sub, htrace, sub_self, zero_mul, zero_add] at h
  have hn : 0 ≤ (∑ i ∈ range (n + 1), (y i - x i) * x i) := by
    rw [h]
    exact sum_nonneg fun i hi => by
      have hin := mem_range.mp hi
      rw [prefix_sub]
      exact mul_nonneg (sub_nonneg.mpr (hpre (i + 1) hin)) (sub_nonneg.mpr (hx i hin))
  have hs : ∑ i ∈ range (n + 1), ((y i - x i) ^ 2 + x i ^ 2 + 2 * ((y i - x i) * x i)) =
      ∑ i ∈ range (n + 1), y i ^ 2 := by
    apply sum_congr rfl
    intro i _
    ring
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hs
  linarith only [hn, hs]

private theorem sum_tail_zero (f : ℕ → ℝ) {cut n : ℕ}
    (h : ∀ i, cut ≤ i → f i = 0) (hn : cut ≤ n) :
    prefixSum f n = prefixSum f cut := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [prefixSum_succ, h n hn, add_zero, ih]

private theorem prefix_le_total (x : ℕ → ℝ) (hx : ∀ i < 25, 0 ≤ x i)
    (htrace : prefixSum x 25 = 25) (k : ℕ) (hk : k ≤ 25) : prefixSum x k ≤ 25 := by
  rw [← htrace]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hk)
    (fun i hi _ => hx i (mem_range.mp hi))

private def paddedSpectrum (v : List ℝ) (i : ℕ) : ℝ := v[i]?.getD 0

private theorem padded_zero (v : List ℝ) (h : v.length ≤ 9) (i : ℕ) (hi : 9 ≤ i) :
    paddedSpectrum v i = 0 := by
  have he : v[i]? = none := List.getElem?_eq_none_iff.mpr (h.trans hi)
  simp [paddedSpectrum, he]

private theorem compare_with_short_list (x : ℕ → ℝ) (v : List ℝ)
    (hLen : v.length ≤ 9)
    (hdec : ∀ i < 24, x (i+1) ≤ x i)
    (hx : ∀ i < 25, 0 ≤ x i) (htrace : prefixSum x 25 = 25)
    (hvtrace : prefixSum (paddedSpectrum v) 9 = 25)
    (hpre : ∀ i ≤ 8, prefixSum x i ≤ prefixSum (paddedSpectrum v) i) :
    (∑ i ∈ range 25, (paddedSpectrum v i - x i) ^ 2) + (∑ i ∈ range 25, x i ^ 2) ≤
      prefixSum (fun i => paddedSpectrum v i ^ 2) 9 := by
  have hv (k : ℕ) (hk : 9 ≤ k) : prefixSum (paddedSpectrum v) k = 25 :=
    (sum_tail_zero _ (padded_zero v hLen) hk).trans hvtrace
  have h := squared_distance_add_energy_le_of_prefix (n := 24) (x := x) (y := paddedSpectrum v) hdec
    (fun i hi => by
      by_cases hk : i ≤ 8
      · exact hpre i hk
      · rw [hv i (by omega)]
        exact prefix_le_total x hx htrace i (by omega))
    (by
      change prefixSum x 25 = prefixSum (paddedSpectrum v) 25
      rw [htrace, hv 25 (by decide)])
  exact h.trans_eq (sum_tail_zero _ (fun i hi => by rw [padded_zero v hLen i hi, zero_pow (by decide)]) (by decide))

private noncomputable def majorizer (a b t : ℝ) : List ℝ :=
  let fifth := min b (11-a-2*t)
  [a,4,4,4,fifth,11-a-t-fifth,t,t,2-t]

private theorem energy_majorizer (a b t : ℝ) :
    prefixSum (fun i => paddedSpectrum (majorizer a b t) i ^ 2) 9 =
      a^2 + 48 + (min b (11-a-2*t))^2 +
        (11-a-t-min b (11-a-2*t))^2 + 2*t^2 + (2-t)^2 := by
  norm_num [prefixSum, sum_range_succ, paddedSpectrum, majorizer]
  ring

/-- A decreasing spectrum with bounded first, second and fifth entries
is majorized by a nine-coordinate spectrum at its clamped seventh entry. -/
private theorem square_sum_le_majorizer (x : ℕ → ℝ) (a b : ℝ)
    (hdec : ∀ i < 24, x (i+1) ≤ x i) (hx : ∀ i < 25, 0 ≤ x i)
    (hsum : prefixSum x 25 = 25) (hfirst : x 0 ≤ a) (hsecond : x 1 ≤ 4)
    (hfifth : x 4 ≤ b) (h6 : prefixSum x 6 ≤ 22) (h7 : prefixSum x 7 ≤ 23)
    (ha₅ : a ≤ 5) (hb₄ : b ≤ 4)
    (t : ℝ) (ht : t = max 1 (min 2 (x 6))) :
    (∑ i ∈ range 25, (paddedSpectrum (majorizer a b t) i - x i) ^ 2) +
      (∑ i ∈ range 25, x i ^ 2) ≤
      a^2 + 48 + (min b (11-a-2*t))^2 +
        (11-a-t-min b (11-a-2*t))^2 + 2*t^2 + (2-t)^2 := by
  have ht₁ : 1 ≤ t := by rw [ht]; exact le_max_left _ _
  have ht₂ : t ≤ 2 := by rw [ht, max_le_iff]; norm_num
  have h2 := hdec 1 (by decide)
  have h3 := hdec 2 (by decide)
  have h5 := hdec 4 (by decide)
  have h6dec := hdec 5 (by decide)
  have h7dec := hdec 6 (by decide)
  have h4 : prefixSum x 4 ≤ a + 12 := by
    unfold prefixSum
    norm_num [sum_range_succ]
    linarith only [hfirst,hsecond,h2,h3]
  have h5sum : prefixSum x 5 ≤ a+12+b := by
    rw [prefixSum_succ x 4]
    linarith only [h4, hfifth]
  have h7eq : prefixSum x 7 = prefixSum x 6 + x 6 := prefixSum_succ _ _
  have h6eq : prefixSum x 6 = prefixSum x 5 + x 5 := prefixSum_succ _ _
  have h5alt : prefixSum x 5 ≤ 23-2*t := by
    by_cases h : x 6 ≤ 1
    · have he : t = 1 := by rw [ht, min_eq_right (by linarith only [h]), max_eq_left h]
      rw [he]
      linarith only [h5sum,ha₅,hb₄]
    · have hxt : t ≤ x 6 := by rw [ht]; exact max_le (le_of_lt (lt_of_not_ge h)) (min_le_right _ _)
      linarith only [h7,h7eq,h6eq,h6dec,hxt]
  have h6alt : prefixSum x 6 ≤ 23-t := by
    by_cases h : x 6 ≤ 1
    · have he : t = 1 := by rw [ht, min_eq_right (by linarith only [h]), max_eq_left h]
      rw [he]
      linarith only [h6]
    · have hxt : t ≤ x 6 := by rw [ht]; exact max_le (le_of_lt (lt_of_not_ge h)) (min_le_right _ _)
      linarith only [h7,h7eq,hxt]
  have h8alt : prefixSum x 8 ≤ 23+t := by
    by_cases h : 2 ≤ x 6
    · have he : t = 2 := by rw [ht, min_eq_left h]; norm_num
      rw [he]
      simpa only [show (23 : ℝ) + 2 = 25 by norm_num] using prefix_le_total x hx hsum 8 (by decide)
    · have hxt : x 6 ≤ t := by rw [ht, min_eq_right (le_of_lt (lt_of_not_ge h))]; exact le_max_right _ _
      rw [prefixSum_succ x 7]
      linarith only [h7,h7dec,hxt]
  rw [← energy_majorizer]
  refine compare_with_short_list x (majorizer a b t) (by simp [majorizer]) hdec hx hsum
    (by norm_num [prefixSum, sum_range_succ, paddedSpectrum, majorizer]; ring)
    (fun i hi => ?_)
  · interval_cases i
    · simp [prefixSum]
    · simpa [prefixSum, sum_range_succ, paddedSpectrum, majorizer] using hfirst
    · norm_num [prefixSum, sum_range_succ, paddedSpectrum, majorizer]
      linarith only [hfirst,hsecond]
    · norm_num [prefixSum, sum_range_succ, paddedSpectrum, majorizer]
      linarith only [hfirst,hsecond,h2]
    · norm_num [prefixSum, sum_range_succ, paddedSpectrum, majorizer] at h4 ⊢
      convert h4 using 1
      ring
    · have hcap : prefixSum x 5 ≤ a+12+min b (11-a-2*t) := by
        rcases le_total b (11-a-2*t) with h | h
        · rwa [min_eq_left h]
        · rw [min_eq_right h]
          linarith only [h5alt]
      convert hcap using 1
      norm_num [prefixSum, sum_range_succ, paddedSpectrum, majorizer]
      ring
    · convert h6alt using 1
      norm_num [prefixSum, sum_range_succ, paddedSpectrum, majorizer]
      ring
    · convert h7 using 1
      norm_num [prefixSum, sum_range_succ, paddedSpectrum, majorizer]
      ring
    · convert h8alt using 1
      norm_num [prefixSum, sum_range_succ, paddedSpectrum, majorizer]
      ring

private theorem near_energy (t : ℝ) (ht₁ : 1 ≤ t) (ht₂ : t ≤ 2) :
    (5 : ℝ)^2 + 48 + (min 3 (11-5-2*t))^2 +
      (11-5-t-min 3 (11-5-2*t))^2 + 2*t^2 + (2-t)^2 ≤ 89 := by
  by_cases h : (3 : ℝ) ≤ 11-5-2*t
  · rw [min_eq_left h]
    have h₁ : 0 ≤ (t-1)*(3/2-t) := mul_nonneg (by linarith only [ht₁]) (by linarith only [h])
    nlinarith only [h₁]
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    have h₂ : 0 ≤ (t-3/2)*(2-t) := mul_nonneg (by linarith only [h]) (by linarith only [ht₂])
    nlinarith only [h₂]

private theorem far_energy (t : ℝ) (ht₁ : 1 ≤ t) (ht₂ : t ≤ 2) :
    (17/4 : ℝ)^2 + 48 + (min 4 (11-17/4-2*t))^2 +
      (11-17/4-t-min 4 (11-17/4-2*t))^2 + 2*t^2 + (2-t)^2 ≤ 705/8 := by
  by_cases h : (4 : ℝ) ≤ 11-17/4-2*t
  · rw [min_eq_left h]
    have h₁ : 0 ≤ (t-1)*(11/8-t) := mul_nonneg (by linarith only [ht₁]) (by linarith only [h])
    nlinarith only [h₁]
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    have h₂ : 0 ≤ (t-11/8)*(2-t) := mul_nonneg (by linarith only [h]) (by linarith only [ht₂])
    nlinarith only [h₂,ht₂]

/-- Global raw purity 89 follows from the sharper fifth eigenvalue bound,
together with the leading and two tail estimates. -/
private theorem five_by_five_square_sum_and_equality (x : ℕ → ℝ)
    (hdec : ∀ i < 24, x (i+1) ≤ x i) (hx : ∀ i < 25, 0 ≤ x i)
    (hsum : ∑ i ∈ range 25, x i = 25) (hfirst : x 0 ≤ 5) (hsecond : x 1 ≤ 4)
    (h6 : ∑ i ∈ range 6, x i ≤ 22) (h7 : ∑ i ∈ range 7, x i ≤ 23)
    (hfifth : 4 ≤ x 0 → x 4 ≤ 4 - 2*Real.sqrt (1-(5-x 0))) :
    (∑ i ∈ range 25, x i ^ 2) ≤ 89 ∧
      ((∑ i ∈ range 25, x i ^ 2) = 89 →
        ∀ i < 25, x i = paddedSpectrum [5, 4, 4, 4, 2, 2, 2, 2] i) := by
  let t := max 1 (min 2 (x 6))
  have ht₁ : 1 ≤ t := le_max_left _ _
  have ht₂ : t ≤ 2 := by dsimp [t]; rw [max_le_iff]; norm_num
  by_cases hfirst' : (17/4 : ℝ) ≤ x 0
  · have hδ : (1/2 : ℝ) ≤ Real.sqrt (1-(5-x 0)) :=
      Real.le_sqrt_of_sq_le (by linarith only [hfirst'])
    have hcap : x 4 ≤ 3 := by
      have h := hfifth (by linarith only [hfirst'])
      linarith only [h,hδ]
    have h := (square_sum_le_majorizer x 5 3 hdec hx hsum hfirst hsecond hcap h6 h7
      le_rfl (by norm_num) t rfl).trans (near_energy t ht₁ ht₂)
    have hdist : 0 ≤ ∑ i ∈ range 25, (paddedSpectrum (majorizer 5 3 t) i - x i) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨by linarith only [h, hdist], ?_⟩
    intro heq
    have hz : (∑ i ∈ range 25, (paddedSpectrum (majorizer 5 3 t) i - x i) ^ 2) = 0 := by
      linarith only [h, hdist, heq]
    have hp (i : ℕ) (hi : i < 25) : x i = paddedSpectrum (majorizer 5 3 t) i := by
      have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        sq_nonneg (paddedSpectrum (majorizer 5 3 t) i - x i))).mp hz i (mem_range.mpr hi)
      exact (sub_eq_zero.mp ((sq_eq_zero_iff).mp hs)).symm
    have hx₀ : x 0 = 5 := by simpa [paddedSpectrum, majorizer] using hp 0 (by decide)
    have hx₄ := hfifth (by rw [hx₀]; norm_num)
    rw [hx₀] at hx₄
    norm_num at hx₄
    have ht : t = 2 := by
      rw [hp 4 (by decide)] at hx₄
      norm_num [paddedSpectrum, majorizer] at hx₄
      linarith only [hx₄, ht₂]
    intro i hi
    rw [hp i hi, ht]
    by_cases hsmall : i < 9
    · interval_cases i <;> norm_num [paddedSpectrum, majorizer, min_def]
    · have hge : 9 ≤ i := by omega
      rw [padded_zero _ (by simp [majorizer]) i hge, padded_zero _ (by decide) i hge]
  · have hcap : x 4 ≤ 4 :=
      (hdec 3 (by decide)).trans ((hdec 2 (by decide)).trans ((hdec 1 (by decide)).trans hsecond))
    have h := (square_sum_le_majorizer x (17/4) 4 hdec hx hsum (le_of_lt (lt_of_not_ge hfirst'))
      hsecond hcap h6 h7 (by norm_num) le_rfl t rfl).trans
        (far_energy t ht₁ ht₂)
    have hdist : 0 ≤ ∑ i ∈ range 25, (paddedSpectrum (majorizer (17/4) 4 t) i - x i) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    exact ⟨by linarith only [h, hdist], fun heq => by linarith only [h, hdist, heq]⟩

open D5.S3.Quantum.Foundation.FlatRealCompositionGram
  (productVector normalized_gram_density_iff)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
  (top_eigenvalue_le_five second_eigenvalue_le_four fifth_eigenvalue_bound)

private abbrev Joint := Fin 5 × Fin 5

private theorem card_joint : Fintype.card Joint = 25 := by
  simp [Joint]

private theorem analytic_covariance_bounds (G : Matrix Joint Joint ℝ)
    (C : Matrix Joint Joint ℝ) (hC : C.IsHermitian) (hrow : G * Gᵀ = C)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    hC.eigenvalues₀ ⟨0, by decide⟩ ≤ 5 ∧ hC.eigenvalues₀ ⟨1, by decide⟩ ≤ 4 ∧
    (∑ j : Fin 6, hC.eigenvalues₀ (Fin.castLE (by decide) j)) ≤ 22 ∧
    (∑ j : Fin 7, hC.eigenvalues₀ (Fin.castLE (by decide) j)) ≤ 23 ∧
    (4 ≤ hC.eigenvalues₀ ⟨0, by decide⟩ →
      hC.eigenvalues₀ ⟨4, by decide⟩ ≤ 4 - 2 * Real.sqrt (hC.eigenvalues₀ ⟨0, by decide⟩ - 4)) := by
  subst C
  obtain ⟨h6, h7⟩ := five_by_five_tail_prefix_bounds G hC hflat (by decide)
  exact ⟨top_eigenvalue_le_five G hC hflat (by decide),
    second_eigenvalue_le_four G hflat hC (by decide), h6, h7,
    fifth_eigenvalue_bound G hC (by decide) hflat⟩

private theorem sum_ordered_eigenvalues (C : Matrix Joint Joint ℝ) (hC : C.IsHermitian)
    (f : ℝ → ℝ) :
    (∑ i : Fin 25, f (hC.eigenvalues₀ (Fin.cast card_joint.symm i))) =
      ∑ i, f (hC.eigenvalues i) := by
  let e : Fin (Fintype.card Joint) ≃ Joint := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e25 : Fin 25 ≃ Joint := (finCongr card_joint.symm).trans e
  simpa only [e25, Equiv.trans_apply, Matrix.IsHermitian.eigenvalues, e,
    Equiv.symm_apply_apply, finCongr_apply] using e25.sum_comp (fun i => f (hC.eigenvalues i))

private theorem scaled_purity_eq_sum_raw_eigenvalue_sq
    (B : Matrix Joint Joint ℝ) (hB : B.PosSemidef) :
    625 * (B ^ 2).trace = ∑ i : Fin 25,
      ((hB.smul (show (0 : ℝ) ≤ 25 by norm_num)).isHermitian.eigenvalues₀
        (Fin.cast card_joint.symm i)) ^ 2 := by
  let C := (25 : ℝ) • B
  have hC : C.IsHermitian := (hB.smul (show (0 : ℝ) ≤ 25 by norm_num)).isHermitian
  rw [sum_ordered_eigenvalues C hC (fun u => u ^ 2),
    ← D5.S3.QuantumBounds.SpectralTracePrefix.trace_sq_eq_sum_eigenvalue_sq hC]
  change 625 * (B ^ 2).trace = (((25 : ℝ) • B) ^ 2).trace
  simp only [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  norm_num

/-- A positive semidefinite five-by-five flat product Gram has normalized
purity at most 89/625, with a fixed descending spectrum at equality. -/
private theorem normalized_flat_five_by_five_purity_bound_and_equality
    (B : Matrix Joint Joint ℝ) (hB : B.PosSemidef)
    (hflat : ∀ x y, productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
      (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y))) :
    (B ^ 2).trace ≤ (89 : ℝ) / 625 ∧
      ((B ^ 2).trace = (89 : ℝ) / 625 →
        ∀ i : Fin 25,
          (hB.smul (show (0 : ℝ) ≤ 25 by norm_num)).isHermitian.eigenvalues₀
            (Fin.cast card_joint.symm i) = paddedSpectrum [5, 4, 4, 4, 2, 2, 2, 2] i) := by
  let C := (25 : ℝ) • B
  have hCpos : C.PosSemidef := hB.smul (by norm_num)
  let hC := hCpos.isHermitian
  let G := CFC.sqrt C
  have hG : G.PosSemidef := (CFC.sqrt_nonneg C).posSemidef
  have hSym : Gᵀ = G := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hSq : G * G = C := by
    rw [← sq]
    exact CFC.sq_sqrt C hCpos.nonneg
  have hcol : Gᵀ * G = C := by rw [hSym, hSq]
  have hrow : G * Gᵀ = C := by rw [hSym, hSq]
  have hn (x y : Fin 5 → ℝ) :
      (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hcol]
    simp only [C, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hflat]
    ring
  have htrace : C.trace = 25 := by
    have h := ((normalized_gram_density_iff G).mpr hn).2.1
    change (((Fintype.card Joint : ℕ) : ℝ)⁻¹ • (Gᵀ * G)).trace = 1 at h
    rw [hcol, Matrix.trace_smul, smul_eq_mul, card_joint] at h
    norm_num at h
    linarith
  obtain ⟨hfirst, hsecond, h6, h7, hfifth⟩ :=
    analytic_covariance_bounds G C hC hrow hn
  let x (i : ℕ) : ℝ :=
    if hi : i < 25 then hC.eigenvalues₀ (Fin.cast card_joint.symm ⟨i, hi⟩) else 0
  have hx (i : ℕ) (hi : i < 25) :
      x i = hC.eigenvalues₀ (Fin.cast card_joint.symm ⟨i, hi⟩) := dite_eq_left hi
  have hdec (i : ℕ) (hi : i < 24) : x (i+1) ≤ x i := by
    rw [hx (i+1) (by omega), hx i (by omega)]
    apply hC.eigenvalues₀_antitone
    change i ≤ i + 1
    omega
  let e : Fin (Fintype.card Joint) ≃ Joint := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e25 : Fin 25 ≃ Joint := (finCongr card_joint.symm).trans e
  have hxe (i : Fin 25) : x i = hC.eigenvalues (e25 i) := by
    rw [hx i i.isLt]
    simp [Matrix.IsHermitian.eigenvalues, e25, e]
  have hnon (i : ℕ) (hi : i < 25) : 0 ≤ x i := by
    have he := hxe (⟨i, hi⟩ : Fin 25)
    rw [he]
    exact hCpos.eigenvalues_nonneg _
  have hsum : (∑ i ∈ range 25, x i) = 25 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [hx _ (Fin.isLt _)]
    rw [show (∑ i : Fin 25, hC.eigenvalues₀ (Fin.cast card_joint.symm i)) =
        ∑ i, hC.eigenvalues i from sum_ordered_eigenvalues C hC id]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hC.trace_eq_sum_eigenvalues.symm.trans htrace
  have hprefix {k : ℕ} (hk : k ≤ 25) :
      (∑ i ∈ range k, x i) =
        ∑ j : Fin k, hC.eigenvalues₀ (Fin.castLE (hk.trans_eq card_joint.symm) j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    exact hx j (j.isLt.trans_le hk)
  have hf (ha : 4 ≤ x 0) : x 4 ≤ 4 - 2 * Real.sqrt (1 - (5 - x 0)) := by
    rw [show 1 - (5 - x 0) = x 0 - 4 by ring]
    rw [hx 4 (by decide), hx 0 (by decide)]
    apply hfifth
    rwa [hx 0 (by decide)] at ha
  have henergy := five_by_five_square_sum_and_equality x hdec hnon hsum
    ((hx 0 (by decide)).trans_le hfirst) ((hx 1 (by decide)).trans_le hsecond)
    ((hprefix (by decide)).trans_le h6) ((hprefix (by decide)).trans_le h7) hf
  have hraw := scaled_purity_eq_sum_raw_eigenvalue_sq B hB
  have henergy_eq : 625 * (B ^ 2).trace = ∑ i ∈ range 25, x i ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [hx _ (Fin.isLt _)]
    exact hraw
  refine ⟨by linarith only [henergy_eq, henergy.1], ?_⟩
  intro he i
  have hsum89 : (∑ j ∈ range 25, x j ^ 2) = 89 := by
    linarith only [he, henergy_eq]
  exact (hx i i.isLt).symm.trans (henergy.2 hsum89 _ i.isLt)

/-- At equality, the descending eigenvalues of the raw matrix 25 B are fixed. -/
theorem raw_spectrum_of_maximal_flat_purity
    (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (hflat : ∀ x y, productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
      (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)))
    (he : (B ^ 2).trace = (89 : ℝ) / 625) (i : Fin 25) :
    (hB.smul (show (0 : ℝ) ≤ 25 by norm_num)).isHermitian.eigenvalues₀
      (Fin.cast (by decide : 25 = Fintype.card (Fin 5 × Fin 5)) i) =
      (([5, 4, 4, 4, 2, 2, 2, 2] : List ℝ)[(i : ℕ)]?).getD 0 :=
  (normalized_flat_five_by_five_purity_bound_and_equality B hB hflat).2 he i

/-- The prescribed descending spectrum of `25 • B` gives purity `89/625`. -/
theorem maximal_flat_purity_of_raw_spectrum
    (B : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hB : B.PosSemidef)
    (hspec : ∀ i : Fin 25,
      (hB.smul (show (0 : ℝ) ≤ 25 by norm_num)).isHermitian.eigenvalues₀
        (Fin.cast (by decide : 25 = Fintype.card (Fin 5 × Fin 5)) i) =
        (([5, 4, 4, 4, 2, 2, 2, 2] : List ℝ)[(i : ℕ)]?).getD 0) :
    (B ^ 2).trace = (89 : ℝ) / 625 := by
  have h := scaled_purity_eq_sum_raw_eigenvalue_sq B hB
  simp only [hspec] at h
  norm_num [Fin.sum_univ_succ] at h
  linarith only [h]

open D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression
  (Factor NormComposing compression sharp_compression_purity)

private theorem compression_is_flat_density (G : Factor) (hG : NormComposing G) :
    (compression G).PosSemidef ∧ (compression G).trace = 1 ∧
    ∀ x y, productVector x y ⬝ᵥ (compression G *ᵥ productVector x y) =
      (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
  let M : Matrix (Fin 8) Joint ℝ := G.submatrix id (Prod.map Sum.inl Sum.inl)
  have hnorm (x y : Fin 5 → ℝ) :
      (M *ᵥ productVector x y) ⬝ᵥ (M *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    let u : Fin 5 ⊕ Fin 3 → ℝ := Sum.elim x 0
    let v : Fin 5 ⊕ Fin 3 → ℝ := Sum.elim y 0
    have hmul : G *ᵥ productVector u v = M *ᵥ productVector x y := by
      funext i
      simp only [Matrix.mulVec, dotProduct, productVector, Fintype.sum_prod_type,
        Fintype.sum_sum_type, u, v, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero, M,
        Matrix.submatrix_apply, id_eq, Prod.map_apply]
    have hu : u ⬝ᵥ u = x ⬝ᵥ x := by simp [u, dotProduct, Fintype.sum_sum_type]
    have hv : v ⬝ᵥ v = y ⬝ᵥ y := by simp [v, dotProduct, Fintype.sum_sum_type]
    simpa only [hmul, hu, hv] using hG u v
  obtain ⟨hpos, htrace, _, hflat⟩ := (normalized_gram_density_iff M).mpr hnorm
  have hM : compression G = (25 : ℝ)⁻¹ • (Mᵀ * M) := rfl
  rw [hM]
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.reduceMul, Nat.cast_ofNat] using
    And.intro hpos (And.intro htrace hflat)

/-- The greatest purity of a real density matrix with flat five-by-five
product expectations is 89/625, attained by octonion compression. -/
theorem sharp_normalized_flat_five_by_five_purity :
    IsGreatest {q : ℝ | ∃ B : Matrix Joint Joint ℝ, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ x y, productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
        (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y))) ∧
      (B ^ 2).trace = q} ((89 : ℝ) / 625) := by
  constructor
  · obtain ⟨G, hG, hpurity⟩ := sharp_compression_purity.1
    obtain ⟨hpos, htrace, hflat⟩ := compression_is_flat_density G hG
    exact ⟨compression G, hpos, htrace, hflat, by simpa only [pow_two] using hpurity⟩
  · rintro q ⟨B, hB, _, hflat, rfl⟩
    exact (normalized_flat_five_by_five_purity_bound_and_equality B hB hflat).1

end D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
