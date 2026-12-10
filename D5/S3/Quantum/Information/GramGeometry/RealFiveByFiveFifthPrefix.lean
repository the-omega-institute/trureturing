/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveFifthPrefix
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveFifthPrefix
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Rational bounds for the raw fifth spectral prefix of a flat real five-by-five product Gram. -/

import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthBorder

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators RealInnerProductSpace Kronecker

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
  (top_eigenvalue_le_five second_eigenvalue_le_four fifth_eigenvalue_squared_trace_bound)
open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthBorder
  (exists_fifth_eigenvalue_cell_deficits)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem factor_majorant (a D r k c : ℝ)
    (ha : 0 ≤ a) (hD : D ≤ r ^ 2) (hkr : 0 ≤ k * r)
    (hak : a ≤ (k * r) ^ 2) (hc : 0 < c)
    (hden : (2 / c - 1) ^ 2 ≤ 1 - a) :
    Real.sqrt a + 2 * D / (1 + Real.sqrt (1 - a)) ≤ k * r + c * r ^ 2 := by
  have hk : Real.sqrt a ≤ k * r :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) hkr).mp (by rwa [Real.sq_sqrt ha])
  have hd := Real.le_sqrt_of_sq_le hden
  have hmul : 2 ≤ c * (1 + Real.sqrt (1 - a)) := by
    have h : 2 / c ≤ 1 + Real.sqrt (1 - a) := by linarith only [hd]
    simpa only [mul_comm] using (div_le_iff₀ hc).mp h
  have hpos : 0 < 1 + Real.sqrt (1 - a) := by positivity
  refine add_le_add hk ((div_le_iff₀ hpos).mpr ?_)
  have ht := mul_le_mul_of_nonneg_right hmul (sq_nonneg r)
  nlinarith only [ht, hD]

private theorem tangent_bound (s e : ℝ) (hfifth : e ≤ 7 - (4 + s)^2 / 5) :
    e ≤ 3 + 10441/12500 - (221/125)*s := by
  nlinarith only [hfifth, sq_nonneg (s - 21/50)]

private theorem crossing_bound (s H e : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 9/20) (hH : 0 ≤ H) (hH' : H ≤ 10441/12500)
    (hborder : e ≤ 3 + H) (htangent : e ≤ 3 + 10441/12500 - (221/125)*s) :
    s^2 + e ≤ 3 + H + ((10441/12500 - H)/(221/125))^2 := by
  let z := (10441/12500 - H)/(221/125)
  change s^2 + e ≤ 3 + H + z^2
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hH') (by norm_num)
  have hz' : z ≤ (221/125)/2 := by
    dsimp [z]
    linarith only [hH]
  have hsz : s ≤ (221/125)/2 := hs'.trans (by norm_num)
  have heq : 10441/12500 - (221/125)*z = H := by
    dsimp [z]
    ring
  by_cases h : s ≤ z
  · linarith only [(sq_le_sq₀ hs hz).mpr h, hborder]
  · have hprod := mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))
      (show 0 ≤ 221/125 - s - z by linarith only [hsz, hz'])
    nlinarith only [htangent, heq, hprod]

private theorem central_quadratic (r s a D e u k c Q : ℝ)
    (hr : 0 ≤ r) (hru : r ≤ u)
    (hs : 0 ≤ s) (hs' : s ≤ 9/20)
    (ha : 0 ≤ a) (haD : a ≤ D) (hD : D ≤ r^2)
    (hcoup : (4 + s^2)*a ≤ (3 + s^2 + r^2)*r^2)
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hc : 0 < c)
    (hk2 : (1 - k^2)*(4 + (9/20)^2) ≤ 1 - u^2)
    (hden : (2/c - 1)^2 ≤ 1 - u^2)
    (hcap : k*u + c*u^2 ≤ 10441/12500)
    (hQ : Q = 3 - (45477/97682)*c - ((k + c*u)/(221/125))^2)
    (hborder : e ≤ 3 + Real.sqrt a + 2*D/(1 + Real.sqrt (1-a)))
    (hfifth : e ≤ 7 - (4 + s)^2 / 5) :
    4 + s^2 + 3*(4 - r^2) + e ≤
      19 + ((10441/12500)/(221/125))^2 + (45477/97682)*k*r - Q*r^2 := by
  have hu : 0 ≤ u := hr.trans hru
  have hrsq := (sq_le_sq₀ hr hu).mpr hru
  have hssq := (sq_le_sq₀ hs (by norm_num : (0 : ℝ) ≤ 9/20)).mpr hs'
  have hak : a ≤ (k*r)^2 := by
    -- Clear the positive denominator in the row bound for the coupling ratio.
    have hk_sq : k^2 ≤ 1 := by simpa using (sq_le_sq₀ hk zero_le_one).mpr hk'
    have hs_add : 4 + s^2 ≤ 4 + (9/20)^2 := by linarith only [hssq]
    have hmono := mul_le_mul_of_nonneg_left hs_add (sub_nonneg.mpr hk_sq)
    have hratio : (1 - k^2)*(4 + s^2) ≤ 1 - r^2 :=
      (hmono.trans hk2).trans (sub_le_sub_left hrsq 1)
    have hweighted := mul_le_mul_of_nonneg_right hratio (sq_nonneg r)
    have hmul : (4 + s^2)*a ≤ (4 + s^2)*((k*r)^2) := by
      nlinarith only [hweighted, hcoup]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hden' : (2/c - 1)^2 ≤ 1 - a := by
    linarith only [hden, hrsq, haD, hD]
  have hmaj := factor_majorant a D r k c ha hD (mul_nonneg hk hr) hak hc hden'
  let H := k*r + c*r^2
  have hH : 0 ≤ H := add_nonneg (mul_nonneg hk hr) (mul_nonneg hc.le (sq_nonneg r))
  have hH' : H ≤ 10441/12500 :=
    (add_le_add (mul_le_mul_of_nonneg_left hru hk)
      (mul_le_mul_of_nonneg_left hrsq hc.le)).trans hcap
  have hcross := crossing_bound s H e hs hs' hH hH'
    (by dsimp [H]; linarith only [hborder, hmaj]) (tangent_bound s e hfifth)
  have hHsq : H^2 ≤ (k + c*u)^2 * r^2 := by
    rw [← mul_pow]
    apply (sq_le_sq₀ hH (by positivity)).mpr
    have hmono := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hru hc.le) hr
    dsimp [H]
    nlinarith only [hmono]
  have hpoly :
      H + ((10441/12500 - H)/(221/125))^2 - 3*r^2 ≤
        ((10441/12500)/(221/125))^2 + (45477/97682)*k*r - Q*r^2 := by
    rw [hQ]
    dsimp [H] at hHsq ⊢
    nlinarith only [hHsq]
  linarith only [hcross, hpoly]

private theorem first_interval_bound (r : ℝ) :
    19 + ((10441/12500)/(221/125))^2 + (45477/97682)*(22/25)*r -
      (2758046519/1250329600)*r^2 ≤ 1524728518555351367/79238676490870000 := by
  nlinarith only [sq_nonneg (r - 256126464/2758046519)]

private theorem second_interval_bound (r : ℝ) (hr : 1/8 ≤ r) :
    19 + ((10441/12500)/(221/125))^2 + (45477/97682)*(53/60)*r -
      (132080947/62516480)*r^2 ≤ 9623335334169/500131840000 := by
  have hprod := mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ (132080947/62516480)*(r + 1/8) - (45477/97682)*(53/60) by
      linarith only [hr])
  nlinarith only [hprod]

private theorem third_interval_bound (r : ℝ) (hr : 1/4 ≤ r) :
    19 + ((10441/12500)/(221/125))^2 + (45477/97682)*(91/100)*r -
      (241341455/132066064)*r^2 ≤ 25376367063849/1320660640000 := by
  have hprod := mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ (241341455/132066064)*(r + 1/4) - (45477/97682)*(91/100) by
      linarith only [hr])
  nlinarith only [hprod]

private theorem central_bound (r s a D e : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hs : 0 ≤ s) (hs' : s ≤ 9/20)
    (ha : 0 ≤ a) (haD : a ≤ D) (hD : D ≤ r^2)
    (hcoup : (4 + s^2)*a ≤ (3 + s^2 + r^2)*r^2)
    (hborder : e ≤ 3 + Real.sqrt a + 2*D/(1 + Real.sqrt (1-a)))
    (hfifth : e ≤ 7 - (4 + s)^2 / 5) :
    4 + s^2 + 3*(4 - r^2) + e ≤ 1524728518555351367/79238676490870000 := by
  by_cases hr8 : r ≤ 1/8
  · have h := central_quadratic r s a D e (1/8) (22/25) (101/100) (2758046519/1250329600)
      hr hr8 hs hs' ha haD hD hcoup (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hborder hfifth
    exact h.trans (first_interval_bound r)
  · by_cases hr4 : r ≤ 1/4
    · have h := central_quadratic r s a D e (1/4) (53/60) (61/60) (132080947/62516480)
        hr hr4 hs hs' ha haD hD hcoup (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hborder hfifth
      exact h.trans ((second_interval_bound r (le_of_lt (lt_of_not_ge hr8))).trans (by norm_num))
    · have h := central_quadratic r s a D e (1/2) (91/100) (14/13) (241341455/132066064)
        hr hr' hs hs' ha haD hD hcoup (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hborder hfifth
      exact h.trans ((third_interval_bound r (le_of_lt (lt_of_not_ge hr4))).trans (by norm_num))

/-- Exact upper bound from the coupled border and squared-trace fifth estimates.
The prefix uses three middle eigenvalues bounded by the second eigenvalue. -/
private theorem fifth_prefix_le_rational (l₁ l₂ l₅ p a D : ℝ)
    (h15 : l₁ ≤ 5) (h24 : l₂ ≤ 4) (h52 : l₅ ≤ l₂)
    (hp : p ≤ l₁ + 3*l₂ + l₅)
    (ha : 0 ≤ a) (haD : a ≤ D) (hD : D ≤ 4-l₂)
    (hcoup : l₁*a ≤ (3+l₁-l₂)*(4-l₂))
    (hborder : l₅ ≤ 3 + Real.sqrt a + 2*D/(1 + Real.sqrt (1-a)))
    (hsquared : 4 ≤ l₁ → l₅ ≤ 7 - (4 + Real.sqrt (l₁-4))^2 / 5) :
    p ≤ 1524728518555351367/79238676490870000 := by
  let r := Real.sqrt (4-l₂)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 4-l₂ := Real.sq_sqrt (sub_nonneg.mpr h24)
  have hDr : D ≤ r^2 := by rwa [hr2]
  have half_nonneg : (0 : ℝ) ≤ 1/2 := by norm_num
  by_cases h14 : l₁ ≤ 4
  · by_cases hrh : r ≤ 1/2
    · have hrsq := (sq_le_sq₀ hr half_nonneg).mpr hrh
      have hmaj := factor_majorant a D r 1 (14/13) ha hDr (by simpa using hr)
        (by rw [one_mul]; exact haD.trans hDr) (by norm_num)
        (by nlinarith only [hrsq, haD, hDr])
      have hlow : p ≤ 1913/100 := by
        nlinarith only [sq_nonneg (r - 13/50), hmaj, hborder, hp, h14, hr2]
      exact hlow.trans (by norm_num)
    · have hrsq := (sq_le_sq₀ half_nonneg hr).mpr (le_of_lt (lt_of_not_ge hrh))
      have hlow : p ≤ 19 := by linarith only [hrsq, hr2, hp, h14, h52]
      exact hlow.trans (by norm_num)
  · have h14' : 4 ≤ l₁ := le_of_lt (lt_of_not_ge h14)
    let s := Real.sqrt (l₁-4)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s^2 = l₁-4 := Real.sq_sqrt (sub_nonneg.mpr h14')
    have hs1 : s ≤ 1 := (sq_le_sq₀ hs zero_le_one).mp (by rw [hs2]; linarith only [h15])
    have hfifth : l₅ ≤ 7 - (4 + s)^2 / 5 := hsquared h14'
    by_cases hsh : s ≤ 9/20
    · by_cases hrh : r ≤ 1/2
      · have hstep : (4 + s^2)*a ≤ (3 + s^2 + r^2)*r^2 := by
          rw [hs2, hr2]
          convert hcoup using 1 <;> ring
        have h := central_bound r s a D l₅ hr hrh hs hsh ha haD hDr hstep hborder hfifth
        linarith only [hp, h, hs2, hr2]
      · have hss := (sq_le_sq₀ hs (by norm_num : (0 : ℝ) ≤ 9/20)).mpr hsh
        have hrsq := (sq_le_sq₀ half_nonneg hr).mpr (le_of_lt (lt_of_not_ge hrh))
        have hlarge : p ≤ 7681/400 := by linarith only [hrsq, hss, hp, hs2, hr2, h52]
        exact hlarge.trans (by norm_num)
    · have hprod := mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hsh)))
        (show 0 ≤ 2 - 9/20 - s by linarith only [hs1])
      have hhigh : p ≤ 9621/500 := by
        nlinarith only [hprod, hp, hs2, h24, hfifth]
      exact hhigh.trans (by norm_num)

/-- The strict scalar fifth-prefix certificate. -/
private theorem fifth_prefix_lt_19243_div_1000 (l₁ l₂ l₅ p a D : ℝ)
    (h15 : l₁ ≤ 5) (h24 : l₂ ≤ 4) (h52 : l₅ ≤ l₂)
    (hp : p ≤ l₁ + 3*l₂ + l₅)
    (ha : 0 ≤ a) (haD : a ≤ D) (hD : D ≤ 4-l₂)
    (hcoup : l₁*a ≤ (3+l₁-l₂)*(4-l₂))
    (hborder : l₅ ≤ 3 + Real.sqrt a + 2*D/(1 + Real.sqrt (1-a)))
    (hsquared : 4 ≤ l₁ → l₅ ≤ 7 - (4 + Real.sqrt (l₁-4))^2 / 5) :
    p < 19243/1000 :=
  (fifth_prefix_le_rational l₁ l₂ l₅ p a D h15 h24 h52 hp ha haD hD hcoup hborder
    hsquared).trans_lt (by norm_num)


private theorem leading_tie_bound (l₂ l₅ p a D : ℝ)
    (h24 : l₂ ≤ 4) (h52 : l₅ ≤ l₂) (hp : p ≤ 4*l₂ + l₅)
    (ha : 0 ≤ a) (hD : D ≤ 4-l₂)
    (hcoup : l₂*a ≤ 3*(4-l₂))
    (hborder : l₅ ≤ 3 + Real.sqrt a + 2*D/(1+Real.sqrt (1-a))) :
    p ≤ 95681/5019 := by
  let r := Real.sqrt (4-l₂)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 4-l₂ := Real.sq_sqrt (sub_nonneg.mpr h24)
  have hDr : D ≤ r^2 := by rwa [hr2]
  by_cases hsmall : r^2 ≤ 1/5
  · by_cases hr4 : r ≤ 1/4
    · let k := Real.sqrt (16/21)
      have hk : 0 ≤ k := Real.sqrt_nonneg _
      have hk2 : k^2 = 16/21 := Real.sq_sqrt (by norm_num)
      have hrsq := (sq_le_sq₀ hr (by norm_num : (0:ℝ) ≤ 1/4)).mpr hr4
      have ha' : a ≤ (16/21)*r^2 := by
        have hmul := mul_nonneg ha (show 0 ≤ l₂ - 63/16 by nlinarith only [hrsq, hr2])
        nlinarith only [hmul, hcoup, hr2]
      have hak : a ≤ (k*r)^2 := by rwa [mul_pow, hk2]
      have hmaj := factor_majorant a D r k (81/80) ha hDr (mul_nonneg hk hr) hak
        (by norm_num) (by nlinarith only [ha', hrsq])
      have hsq := sq_nonneg (r - (40/239)*k)
      nlinarith only [hsq, hk2, hmaj, hborder, hp, hr2]
    · have ha' : a ≤ (15/19)*r^2 := by
        have hmul := mul_nonneg ha (show 0 ≤ l₂ - 19/5 by linarith only [hsmall, hr2])
        nlinarith only [hmul, hcoup, hr2]
      have hak : a ≤ ((8/9)*r)^2 := by nlinarith only [ha', sq_nonneg r]
      have hmaj := factor_majorant a D r (8/9) (21/20) ha hDr
        (mul_nonneg (by norm_num) hr) hak (by norm_num)
        (by nlinarith only [ha', hsmall])
      have hprod := mul_nonneg (show 0 ≤ r-1/4 by linarith only [lt_of_not_ge hr4])
        (show 0 ≤ (59/20 : ℝ)*(r+1/4)-8/9 by linarith only [lt_of_not_ge hr4])
      nlinarith only [hprod, hmaj, hborder, hp, hr2]
  · linarith only [lt_of_not_ge hsmall, hr2, hp, h52]

/-- The inherited rational fifth-prefix cap, with the leading-tie refinement. -/
private theorem fifth_prefix_certificate (l₁ l₂ l₅ p a D : ℝ)
    (h15 : l₁ ≤ 5) (h24 : l₂ ≤ 4) (h52 : l₅ ≤ l₂)
    (hp : p ≤ l₁ + 3*l₂ + l₅)
    (ha : 0 ≤ a) (haD : a ≤ D) (hD : D ≤ 4-l₂)
    (hcoup : l₁*a ≤ (3+l₁-l₂)*(4-l₂))
    (hborder : l₅ ≤ 3 + Real.sqrt a + 2*D/(1+Real.sqrt (1-a)))
    (hinherited : 4 ≤ l₁ → l₅ ≤ 7 - (4 + Real.sqrt (l₁-4))^2 / 5) :
    p < 19243/1000 ∧ (l₁ = l₂ → p ≤ 95681/5019) := by
  refine ⟨fifth_prefix_lt_19243_div_1000 l₁ l₂ l₅ p a D h15 h24 h52 hp ha haD hD hcoup hborder hinherited, ?_⟩
  intro htie
  apply leading_tie_bound l₂ l₅ p a D h24 h52 _ ha hD _ hborder
  · linarith only [hp, htie]
  · rw [htie] at hcoup
    nlinarith only [hcoup]

/-- Combine the same-spectrum leading, squared-trace and coupled deficit bounds. -/
private theorem fifth_prefix_of_gram (G : Matrix κ (Fin 5 × Fin 5) ℝ)
    (hC : (G * Gᵀ).IsHermitian) (hk : 5 ≤ Fintype.card κ)
    (hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let p := ∑ i : Fin 5, hC.eigenvalues₀ (Fin.castLE hk i)
    p < 19243 / 1000 ∧
      (hC.eigenvalues₀ ⟨0, by omega⟩ = hC.eigenvalues₀ ⟨1, by omega⟩ →
        p ≤ 95681 / 5019) := by
  let l (i : Fin 5) := hC.eigenvalues₀ (Fin.castLE hk i)
  have hl (i j : Fin 5) (hij : i ≤ j) : l j ≤ l i := hC.eigenvalues₀_antitone hij
  have hp : (∑ j : Fin 5, l j) ≤ l 0 + 3 * l 1 + l 4 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have h2 := hl 1 2 (by decide)
    have h3 := hl 1 3 (by decide)
    change l 0 + (l 1 + (l 2 + (l 3 + l 4))) ≤ _
    linarith only [h2, h3]
  obtain ⟨a, D, ha, haD, hD, hcoup, hfifth⟩ := exists_fifth_eigenvalue_cell_deficits G hC hk hflat
  exact fifth_prefix_certificate (l 0) (l 1) (l 4) _ a D
    (top_eigenvalue_le_five G hC hflat (by omega))
    (second_eigenvalue_le_four G hflat hC (by omega))
    (hl 1 4 (by decide)) hp ha haD hD hcoup hfifth
    (fifth_eigenvalue_squared_trace_bound G hC hk hflat)

open scoped MatrixOrder in
/-- Raw PSD specialization via the symmetric PSD square root. -/
private theorem raw_flat_five_by_five_prefix_five_pair
    (C : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hC : C.PosSemidef)
    (hflat : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    let p := ∑ i : Fin 5, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)
    p < 19243 / 1000 ∧
      (hC.isHermitian.eigenvalues₀ ⟨0, by decide⟩ = hC.isHermitian.eigenvalues₀ ⟨1, by decide⟩ →
        p ≤ 95681 / 5019) := by
  let G := CFC.sqrt C
  have hG : G.PosSemidef := (CFC.sqrt_nonneg C).posSemidef
  have ht : Gᵀ = G := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hs : G * G = C := by simpa only [G, pow_two] using CFC.sq_sqrt C hC.nonneg
  have hrow : G * Gᵀ = C := by rw [ht, hs]
  have hcol : Gᵀ * G = C := by rw [ht, hs]
  have hGflat (x y : Fin 5 → ℝ) :
      (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hcol, hflat]
  have hHerm : (G * Gᵀ).IsHermitian := hrow.symm ▸ hC.isHermitian
  have h := fifth_prefix_of_gram G hHerm (by decide) hGflat
  revert h
  generalize (G * Gᵀ) = A at hHerm hrow
  subst A
  exact id

theorem raw_flat_five_by_five_prefix_five
    (C : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hC : C.PosSemidef)
    (hflat : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) :
    (∑ i : Fin 5, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) < 19243 / 1000 :=
  (raw_flat_five_by_five_prefix_five_pair C hC hflat).1

theorem raw_flat_five_by_five_prefix_five_of_leading_tie
    (C : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℝ) (hC : C.PosSemidef)
    (hflat : ∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (htie : hC.isHermitian.eigenvalues₀ ⟨0, by decide⟩ =
      hC.isHermitian.eigenvalues₀ ⟨1, by decide⟩) :
    (∑ i : Fin 5, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i)) ≤ 95681 / 5019 :=
  (raw_flat_five_by_five_prefix_five_pair C hC hflat).2 htie

#print axioms raw_flat_five_by_five_prefix_five
#print axioms raw_flat_five_by_five_prefix_five_of_leading_tie

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthPrefix
