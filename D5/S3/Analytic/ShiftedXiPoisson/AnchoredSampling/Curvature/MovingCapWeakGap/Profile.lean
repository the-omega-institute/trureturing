/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/Profile
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform lower comparison for the scalar crossover profile. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Profile

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap

open Set Filter Topology

private noncomputable def crossoverProfile (A b D w y : ℝ) :=
  A*y^2+b/y^3+D*(max 0 (y-w))^2

private theorem crossoverProfile_bddBelow {A b D w : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hD : 0 ≤ D) :
    BddBelow (crossoverProfile A b D w '' Ioi 0) := by
  refine ⟨0,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have hy' : 0 < y := hy
  unfold crossoverProfile
  positivity

private theorem positive_part_shift_square {k y u w : ℝ} (hk : 0 < k) (hk1 : k < 1) :
    k*(max 0 (y-w))^2 ≤ (max 0 (y-u))^2 + (k/(1-k))*|u-w|^2 := by
  let x := max 0 (y-u)
  let e := |u-w|
  have hx : 0 ≤ x := le_max_left _ _
  have he : 0 ≤ e := abs_nonneg _
  have hP : max 0 (y-w) ≤ x+e := by
    apply max_le (add_nonneg hx he)
    exact (show y-w = (y-u)+(u-w) by ring) ▸
      add_le_add (le_max_right 0 (y-u)) (le_abs_self (u-w))
  have hQ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_left 0 (y-w)) hP 2) hk.le
  refine hQ.trans ?_
  have hD : 0 < 1-k := sub_pos.mpr hk1
  apply le_of_mul_le_mul_right _ hD
  change (k*(x+e)^2)*(1-k) ≤ (x^2 + (k/(1-k))*e^2)*(1-k)
  rw [add_mul, mul_assoc (k/(1-k)), mul_comm (e^2) (1-k),
    ← mul_assoc (k/(1-k)), div_mul_cancel₀ _ hD.ne']
  nlinarith only [sq_nonneg ((1-k)*x-k*e)]

private theorem crossover_lower {ι : Type*} {l : Filter ι} {A b D w : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hD : 0 < D)
    {A' b' D' w' : ι → ℝ} (hA' : Tendsto A' l (𝓝 A))
    (hb' : Tendsto b' l (𝓝 b)) (hD' : Tendsto D' l (𝓝 D)) (hw' : Tendsto w' l (𝓝 w))
    {a : ℝ} (ha : a < sInf (crossoverProfile A b D w '' Ioi 0)) :
    ∀ᶠ i in l, ∀ y > 0, ∀ r ≥ y,
      a < A' i*y^2+b' i/y^3+D' i*(r-w' i)^2 := by
  let L := sInf (crossoverProfile A b D w '' Ioi 0)
  have hCont : ContinuousAt (fun k : ℝ => k^2 * L) 1 := by fun_prop
  have hLim : Tendsto (fun k : ℝ => k^2*L) (𝓝[<] 1) (𝓝 L) := by
    simpa using hCont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hPos : ∀ᶠ k : ℝ in 𝓝[<] 1, 0 < k :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one : Ioi (0 : ℝ) ∈ 𝓝 1)
  obtain ⟨k,⟨hk,hk1⟩,hkL⟩ := ((hPos.and
    (self_mem_nhdsWithin (s := Iio (1 : ℝ)))).and
      (hLim.eventually (Ioi_mem_nhds ha))).exists
  have hk1' : k < 1 := hk1
  let error (i : ι) := k*D*(k/(1-k))*|w' i-w|^2
  have hError : Tendsto error l (𝓝 0) := by
    have ht := ((hw'.sub (tendsto_const_nhds (x := w))).abs.pow 2).const_mul (k*D*(k/(1-k)))
    simpa [error] using ht
  have hMulLt {x : ℝ} (hx : 0 < x) : k*x < x := by simpa using mul_lt_mul_of_pos_right hk1' hx
  filter_upwards [hA'.eventually (Ioi_mem_nhds (hMulLt hA)), hb'.eventually
    (Ioi_mem_nhds (hMulLt hb)), hD'.eventually (Ioi_mem_nhds (hMulLt hD)),
    hError.eventually (Iio_mem_nhds (sub_pos.mpr hkL))] with i hAi hbi hDi hei y hy r hr
  have hRadial : (max 0 (y-w' i))^2 ≤ (r-w' i)^2 := by
    by_cases h : y ≤ w' i
    · simpa [max_eq_left (sub_nonpos.mpr h)] using sq_nonneg (r-w' i)
    · have hyw := sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))
      rw [max_eq_right hyw]
      exact pow_le_pow_left₀ hyw (sub_le_sub_right hr _) _
  have hShift := (positive_part_shift_square (y := y) (u := w' i) (w := w) hk hk1')
  have hRad := mul_le_mul_of_nonneg_left
    (hShift.trans (add_le_add hRadial le_rfl)) (show 0 ≤ k*D by positivity)
  have hAA : k^2*A ≤ A' i := by
    have hM := mul_le_mul_of_nonneg_right hk1'.le (mul_nonneg hk.le hA.le)
    nlinarith only [hM,hAi]
  have hBB : k^2*b ≤ b' i := by
    have hM := mul_le_mul_of_nonneg_right hk1'.le (mul_nonneg hk.le hb.le)
    nlinarith only [hM,hbi]
  have hAS := mul_le_mul_of_nonneg_right hAA (sq_nonneg y)
  have hBS := div_le_div_of_nonneg_right hBB (pow_nonneg hy.le 3)
  have hDS := mul_le_mul_of_nonneg_right hDi.le (sq_nonneg (r-w' i))
  have hBound : k^2*L ≤ k^2*crossoverProfile A b D w y :=
    mul_le_mul_of_nonneg_left
      (csInf_le (crossoverProfile_bddBelow hA.le hb.le hD.le) ⟨y,hy,rfl⟩) (sq_nonneg k)
  dsimp [crossoverProfile] at hBound
  have hB : k^2 * (b/y^3) ≤ b' i/y^3 := by simpa only [mul_div_assoc] using hBS
  change error i < k^2*L-a at hei
  have hRad' : k^2*(D*(max 0 (y-w))^2) ≤
      k*D*(r-w' i)^2 + error i := by
    dsimp [error]
    convert hRad using 1 <;> ring
  calc
    a < k^2*L-error i := by linarith only [hei]
    _ ≤ A' i*y^2+b' i/y^3+D' i*(r-w' i)^2 := by
      nlinarith only [hBound,hAS,hB,hDS,hRad']

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
