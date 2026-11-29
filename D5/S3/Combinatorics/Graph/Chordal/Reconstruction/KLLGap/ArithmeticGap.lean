/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/ArithmeticGap
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Seidel band exclusion yields a quantitative spherical reconstruction gap. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.BandGap
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelBand
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelIntegrality
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelParameters

/-! # Arithmetic exclusion for correlation cliques -/

namespace KLLChordalGap

open Finset
open scoped BigOperators

private theorem centeredBand_clique_bound {I : Type*} [Finite I]
    {d n : ℕ} (hn : 0 < n) (u : I → Fin d → ℝ)
    (hu : ∀ i, dot (u i) (u i) = 1) (h : ℝ)
    (hexclude : ∀ v : Fin n → Fin d → ℝ,
      (∀ i, dot (v i) (v i) = 1) →
      (∀ i j, i ≠ j → abs (|dot (v i) (v j)| - kllS d) ≤ h) → False) :
    (centeredBand u h).cliqueNum ≤ n - 1 := by
  classical
  by_contra! hsize
  have hnsize : n ≤ (centeredBand u h).cliqueNum := by omega
  obtain ⟨s, hs⟩ := (centeredBand u h).exists_isNClique_cliqueNum
  obtain ⟨t, hts, hcard⟩ := exists_subset_card_eq (hs.card_eq ▸ hnsize)
  let e := (Finset.equivFinOfCardEq hcard).symm
  let v : Fin n → Fin d → ℝ := fun i => u (e i)
  apply hexclude v (fun i => hu (e i))
  intro i j hij
  have hvne : (e i : I) ≠ (e j : I) :=
    fun he => hij (e.injective (Subtype.ext he))
  exact (hs.isClique (hts (e i).property) (hts (e j).property) hvne).2

private theorem bandGap_centered_lower {d m : ℕ} (hm : 0 < m) (h : ℝ)
    (hh : 0 ≤ h) :
    ((d : ℝ) * ((d : ℝ) + 1) - 2 * (m : ℝ)) / ((m : ℝ) * ((d : ℝ) + 2)) -
      2 * (d : ℝ) * kllS d * h ≤
    (d : ℝ) * (1 - (1 - 1/(m : ℝ)) * (1 - (kllS d - h) ^ 2)) - 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs0 := kllS_pos d
  have hrecip : 0 ≤ 1 - 1 / (m : ℝ) := sub_nonneg.mpr
    ((div_le_iff₀ hm0).mpr (by simpa using hm1))
  have hrecip1 : 1 - 1 / (m : ℝ) ≤ 1 := by linarith [one_div_pos.mpr hm0]
  have hs2 : (kllS d) ^ 2 = 1 / ((d : ℝ) + 2) := by
    simp [kllS, inv_pow, Real.sq_sqrt (show 0 ≤ (d : ℝ) + 2 by positivity), one_div]
  have hcalc :
      (d : ℝ) * (1 - (1 - 1/(m : ℝ)) * (1 - (kllS d) ^ 2)) - 1 =
      ((d : ℝ) * ((d : ℝ) + 1) - 2 * (m : ℝ)) / ((m : ℝ) * ((d : ℝ) + 2)) := by
    rw [hs2]
    field_simp [hm0.ne', show (d : ℝ) + 2 ≠ 0 by positivity]
    ring
  have hdiff : (kllS d) ^ 2 - (kllS d - h) ^ 2 ≤ 2 * kllS d * h := by
    nlinarith [sq_nonneg h]
  have hbig : 0 ≤ 2 * kllS d * h := by positivity
  have hproduct : (1 - 1/(m : ℝ)) * ((kllS d) ^ 2 - (kllS d - h) ^ 2) ≤
      2 * kllS d * h :=
    (mul_le_mul_of_nonneg_left hdiff hrecip).trans
      ((mul_le_mul_of_nonneg_right hrecip1 hbig).trans_eq (one_mul _))
  rw [← hcalc]
  nlinarith [mul_le_mul_of_nonneg_left hproduct (Nat.cast_nonneg d)]


private theorem small_centered_margin {d : ℕ} (hd : 4 ≤ d) (hsmall : d < 64)
    (b : Bool) :
    0 < ((d : ℝ) - 3) / (2 * ((d : ℝ) + 2)) -
      2 * (d : ℝ) * kllS d * seidelWidth d b := by
  let D : ℝ := (d : ℝ) + 2
  let n : ℝ := (seidelN d : ℝ)
  let s := kllS d
  let h := seidelWidth d b
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : (2 : ℝ) * d + 1 ≤ n := by
    have hn := seidelN_ge d
    dsimp [n]
    exact_mod_cast hn
  have hD : 0 < D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := by dsimp [D]; linarith
  have hn : 1 ≤ n := by linarith
  have hs₁ : s < 1 := by
    have hdiag := seidelWidth_lt_one_sub hd b
    have hh := seidelWidth_pos d b
    change s < 1
    linarith
  have hrepr : h = 1 / (100 * n * D * (n ^ 2 + D)) := by
    simp [h, seidelWidth, hsmall, D, n]
  have hwidth : h ≤ 1 / (100 * n * D) := by
    rw [hrepr]
    apply one_div_le_one_div_of_le (by positivity)
    have hnD : 1 ≤ n^2 + D := by
      linarith [sq_nonneg n]
    nlinarith [mul_le_mul_of_nonneg_left hnD (show 0 ≤ 100 * n * D by positivity)]
  have hscaled := mul_le_mul_of_nonneg_left hwidth
    (show 0 ≤ 2 * (d : ℝ) by positivity)
  have hpart : 2 * (d : ℝ) * (1 / (100 * n * D)) ≤ 1 / (100 * D) := by
    apply (le_div_iff₀ (show 0 < 100 * D by positivity)).2
    have hn0 : n ≠ 0 := by linarith
    rw [show 2 * (d : ℝ) * (1 / (100 * n * D)) * (100 * D) = 2 * (d : ℝ) / n by
      field_simp [hn0, hD.ne']]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hleft : 2 * (d : ℝ) * s * h ≤ 1 / (100 * D) := by
    have hsd := mul_le_mul_of_nonneg_left hs₁.le
      (show 0 ≤ 2 * (d : ℝ) by positivity)
    have hm := mul_le_mul_of_nonneg_right hsd (seidelWidth_pos d b).le
    linarith only [hm, hscaled, hpart]
  have hright : 1 / (100 * D) < ((d : ℝ) - 3) / (2 * D) := by
    rw [div_lt_div_iff₀ (show 0 < 100 * D by positivity)
      (show 0 < 2 * D by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (d : ℝ) - 3 by linarith) hD.le]
  change 0 < ((d : ℝ) - 3) / (2 * D) - 2 * (d : ℝ) * s * h
  linarith only [hleft, hright]

private theorem small_bandGap_le {d : ℕ} (hd : 4 ≤ d) (hs : d < 64) (b : Bool) :
    seidelGap d b ≤ bandGap d (seidelN d - 1) (seidelWidth d b) := by
  have hn : seidelN d - 1 = 2 * d := by simp [seidelN, hs]
  rw [hn]
  have hm : 0 < 2*d := by omega
  have hl := bandGap_centered_lower (d := d) hm (seidelWidth d b) (seidelWidth_pos d b).le
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Nat.cast_mul, Nat.cast_ofNat] at hl
  have hc :
      ((d : ℝ) * ((d : ℝ) + 1) - 2 * (2 * (d : ℝ))) /
        ((2 * (d : ℝ)) * ((d : ℝ) + 2)) = ((d : ℝ) - 3) / (2 * ((d : ℝ) + 2)) := by
    field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) + 2 ≠ 0 by positivity]
    ring
  rw [hc] at hl
  rw [seidelGap, ite_eq_left hs, bandGap, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left hl (mul_nonneg (kllC_pos d).le (sq_nonneg _))


private theorem large_bandGap_le {d : ℕ} (hd : 64 ≤ d) (b : Bool) :
    seidelGap d b ≤ bandGap d (seidelN d - 1) (seidelWidth d b) := by
  let L : ℝ := (seidelL d : ℝ) + 2
  let s := kllS d
  let h := seidelWidth d b
  have hL : 0 < L := by dsimp [L]; positivity
  have hdR : (64 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 4 * L ≤ (d : ℝ) + 1 := by
    dsimp [L]
    exact_mod_cast (seidel_large_log_bounds hd).1
  have hn : seidelN d - 1 = (seidelL d + 2) * d := by
    simp [seidelN, not_lt.mpr hd]
  have hm : 0 < seidelN d - 1 := by
    have := seidelN_ge d
    omega
  have hl := bandGap_centered_lower (d := d) hm h (seidelWidth_pos d b).le
  have hmR : ((seidelN d - 1 : ℕ) : ℝ) = L * d := by
    rw [hn, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  rw [hmR] at hl
  have hrewrite : ((d : ℝ) * ((d : ℝ) + 1) - 2 * (L * (d : ℝ))) /
        (L * (d : ℝ) * ((d : ℝ) + 2)) =
      (((d : ℝ) + 1) - 2 * L) / (L * ((d : ℝ) + 2)) := by
    field_simp [show (d : ℝ) ≠ 0 by linarith, hL.ne',
      show (d : ℝ) + 2 ≠ 0 by positivity]
  rw [hrewrite] at hl
  have hcenter : 1 / (4 * L) ≤ (((d : ℝ) + 1) - 2 * L) /
      (L * ((d : ℝ) + 2)) := by
    rw [div_le_div_iff₀ (show 0 < 4 * L by positivity)
      (show 0 < L * ((d : ℝ) + 2) by positivity)]
    apply le_of_sub_nonneg
    calc
      _ = L * (3 * (d : ℝ) + 2 - 8 * L) := by ring
      _ ≥ 0 := mul_nonneg hL.le (by linarith)
  have hwidth : 2 * (d : ℝ) * s * h ≤ 1 / (50 * L) := by
    let q := Real.sqrt ((d : ℝ) + 2)
    let a : ℝ := seidelRootCeil (seidelN d)
    have hq2 : q^2 = (d : ℝ) + 2 := Real.sq_sqrt (by positivity)
    have hq : 1 ≤ q := by
      have hp : 0 ≤ q := Real.sqrt_nonneg _
      nlinarith
    have ha : L ≤ a := by
      dsimp only [L, a]
      exact_mod_cast (seidel_large_dimension_bounds hd).2.2
    have ha0 : 0 < a := hL.trans_le ha
    have hq0 : 0 < q := by linarith
    change 2 * (d : ℝ) * q⁻¹ * seidelWidth d b ≤ 1 / (50 * L)
    rw [seidelWidth, ite_eq_right (not_lt.mpr hd)]
    change 2 * (d : ℝ) * q⁻¹ * (if b then 1/(100*q*a) else
      1/(100*((d : ℝ)+2)*a)) ≤ 1/(50*L)
    have he : 2 * (d : ℝ) * q⁻¹ * (1/(100*q*a)) ≤ 1/(50*L) := by
      field_simp [hq0.ne', ha0.ne', hL.ne']
      nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ (d : ℝ) by positivity),
        hq2, mul_nonneg (show 0 ≤ a by positivity) (show 0 ≤ 2 * a by positivity)]
    by_cases hb : b = true
    · rw [ite_eq_left hb]
      exact he
    · have hns : 1 / (100 * ((d : ℝ) + 2) * a) ≤ 1 / (100 * q * a) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hqq : q ≤ (d : ℝ) + 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hq) hq0.le]
        gcongr
      rw [ite_eq_right hb]
      exact (mul_le_mul_of_nonneg_left hns (by positivity)).trans he
  have hcoef : 1 / (5 * L) ≤ (d : ℝ) *
      (1 - (1 - 1 / (↑(seidelN d - 1) : ℝ)) * (1 - (s - h) ^ 2)) - 1 := by
    have hinv : 1 / (5 * L) ≤ 1 / (4 * L) - 1 / (50 * L) := by
      field_simp [hL.ne']
      norm_num
    rw [hmR]
    exact hinv.trans ((sub_le_sub hcenter hwidth).trans hl)
  rw [seidelGap, ite_eq_right (not_lt.mpr hd), bandGap]
  exact mul_le_mul_of_nonneg_left hcoef (mul_nonneg (kllC_pos d).le (sq_nonneg _))


/-- Arithmetic exclusion of large correlation cliques gives a strict improvement
of the KLL moment bound in nonsquare and even-square dimensions. -/
theorem spherical_gap_nonsquare_or_even_square {I : Type*} [Fintype I] {d : ℕ}
    (hd : 4 ≤ d) (b : Bool)
    (hnonsq : b = false → ¬ IsSquare (d + 2))
    (heven : b = true → ∃ q : ℕ, Even q ∧ q ^ 2 = d + 2)
    (u : I → Fin d → ℝ) (ν : I → ℝ)
    (hν : ∀ i, 0 ≤ ν i) (hu : ∀ i, dot (u i) (u i) = 1)
    (h0 : (∑ i, ν i) ^ 2 ≤ (d : ℝ))
    (h2 : (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j)) ^ 2) ≤ 1) :
    (∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|) ≤
      kllBound d - seidelGap d b := by
  classical
  let n := seidelN d
  let h := seidelWidth d b
  let q := Real.sqrt ((d : ℝ) + 2)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q ^ 2 = (d : ℝ) + 2 := Real.sq_sqrt (by positivity)
  have hn : 2 * d + 1 ≤ n := seidelN_ge d
  have hexc (v : Fin n → Fin d → ℝ) (hv : ∀ i, dot (v i) (v i) = 1)
      (hvband : ∀ i j, i ≠ j → abs (|dot (v i) (v j)| - kllS d) ≤ h) : False := by
    obtain ⟨S, hS, t, hdiag, hoff, ht, hmax, hsum⟩ :=
      seidel_near_of_vectors v q h hq hv hvband
    have he : (∑ i ∈ t, (hS.eigenvalues i + q) ^ 2) ≤
        ((d : ℝ) + 2) * (n : ℝ) * ((n : ℝ) - 1) * h^2 := by
      convert hsum using 1
      rw [mul_pow, ← hq2]
      ring
    apply seidel_spectrum_contradiction hd b hS.eigenvalues t ht hmax he
    · intro hb
      refine ⟨?_, ?_⟩
      · simpa [q] using seidel_nonsquare_multiplicities_eq S hS (hnonsq hb)
      · rw [show (Real.sqrt ((d : ℝ) + 2)) ^ 2 = (d : ℝ) + 2 from hq2]
        simpa only [Nat.cast_add, Nat.cast_ofNat] using
          (seidel_nonsquare_nonzero_prod_ge_one (D := d + 2) S hS)
    · intro hb
      obtain ⟨r, hr, hr2⟩ := heven hb
      have hrsq : (r : ℝ) ^ 2 = (d : ℝ) + 2 := by exact_mod_cast hr2
      have hqr : Real.sqrt ((d : ℝ) + 2) = ((r : ℤ) : ℝ) := by
        rw [← hrsq, Real.sqrt_sq (Nat.cast_nonneg r)]
        norm_cast
      have hrEven : Even (r : ℤ) := by exact_mod_cast hr
      rw [hqr]
      exact ⟨seidel_even_multiplicity_le_one S r hrEven hdiag hoff hS,
        seidel_even_nonzero_prod_ge_one S r hS⟩
  have hcl := centeredBand_clique_bound (by omega : 0 < n) u hu h hexc
  have hfit := spherical_gap_of_clique_bound (by omega : 2 ≤ d)
    (by omega : 0 < n - 1) u ν h hν hu (seidelWidth_pos d b).le
    (seidelWidth_le_inv_sqrt hd b) (seidelWidth_lt_one_sub hd b) h0 h2 hcl
  have hcomparison : seidelGap d b ≤ bandGap d (n - 1) h := by
    by_cases hs : d < 64
    · exact small_bandGap_le hd hs b
    · exact large_bandGap_le (Nat.le_of_not_gt hs) b
  linarith

end KLLChordalGap
