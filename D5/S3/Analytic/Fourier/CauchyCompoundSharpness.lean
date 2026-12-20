/- GID: D5/S3/Analytic/Fourier/CauchyCompoundSharpness
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompoundSharpness
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: The exact curvature infimum and minimizing sequences for the Cauchy determinant. -/

import D5.S3.Analytic.Fourier.CauchyCompoundCurvature

/-! # Sharp log curvature of the continued Cauchy compound -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompoundSharpness

open MeasureTheory Set Filter
open CauchyCompoundMoment CauchyCompoundCurvature
open D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant
open scoped BigOperators Topology

noncomputable section

variable {k : ℕ} {N m : ℝ}

/-- The evaluated curvature floor for the continued Cauchy compound. -/
def curvatureFloor (k : ℕ) (N m : ℝ) : ℝ :=
  (k : ℝ) ^ 2 * (3 * (k : ℝ) ^ 2 - 1) / ((4 * (k : ℝ) ^ 2 - 1) * (N + m) ^ 2)

private abbrev logKernel (N : ℝ) (U X : Fin k → ℝ) (b : ℝ) : ℝ :=
  Real.log (continuedCauchyCompound N b U X)

private abbrev curvature (N : ℝ) (U X : Fin k → ℝ) (b : ℝ) : ℝ :=
  deriv (deriv (logKernel N U X)) b

private abbrev offset (N m b : ℝ) (U : Fin k → ℝ) (i : Fin k) : ℝ :=
  (m + b - U i) / (N + m)

private abbrev rightOffset (N m b : ℝ) (X : Fin k → ℝ) (i : Fin k) : ℝ :=
  (m - b - X i) / (N + m)

local notation "μ" => volume.restrict (orderedChamber (k := k) 1)
local notation "B" => (Icc (0 : Fin k → ℝ) 1)

/-- The base fourth power sum has positive expectation on the open ordered chamber. -/
theorem compactMean_base_fourth_pos (hk : 0 < k) :
    0 < compactMean (0 : Fin k → ℝ) 0 (fun y => ∑ j, y j ^ 4) := by
  let f (y : Fin k → ℝ) := orderedDifferences y ^ 2 * ∑ j, y j ^ 4
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hpos (y : Fin k → ℝ) (hy : y ∈ orderedChamber 1) : 0 < f y :=
    mul_pos (pow_pos (differences_pos hy.1) _)
      (Finset.sum_pos (fun j _ => pow_pos (hy.2 j).1 _) Finset.univ_nonempty)
  have hcont : Continuous f :=
    (differences_continuous.pow 2).mul
      (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 4)
  have hopen := orderedChamber_open (k := k) 1
  have hint : 0 < ∫ y, f y ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hopen.measurableSet).mpr (ae_of_all _ fun y hy => (hpos y hy).le))
      ((hcont.continuousOn.integrableOn_compact (K := B) isCompact_Icc).mono_set
        chamber_subset_cube)).mpr
    rw [Measure.restrict_apply' hopen.measurableSet]
    exact (hopen.measure_pos volume orderedChamber_nonempty).trans_le
      (measure_mono fun y hy => ⟨(hpos y hy).ne', hy⟩)
  apply div_pos _ (compactNormalizer_pos _ _ (by simp) (by simp))
  simpa [f, compactTilt, reciprocalFactor] using hint

private theorem gap (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    {b : ℝ} (hb : b ∈ Icc (-N) N) {U X : Fin k → ℝ}
    (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m) :
    curvatureFloor k N m +
      (compactMean (0 : Fin k → ℝ) 0 (fun y => ∑ j, y j ^ 4) / (N + m) ^ 2) *
        (∑ i, (offset N m b U i ^ 2 + rightOffset N m b X i ^ 2)) <
      curvature N U X b := by
  exact continuedCauchyCompound_logCurvature_gap N m U X hk hN hm hb hU hX

private theorem floor_lt (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    {b : ℝ} (hb : b ∈ Icc (-N) N) {U X : Fin k → ℝ}
    (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m) :
    curvatureFloor k N m < curvature N U X b := by
  apply lt_of_le_of_lt _ (gap hk hN hm hb hU hX)
  exact le_add_of_nonneg_right (mul_nonneg
    (div_nonneg (compactMean_base_fourth_pos hk).le (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))

private theorem minimizing_necessary (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    {b : ℕ → ℝ} {U X : ℕ → Fin k → ℝ}
    (hb : ∀ n, b n ∈ Icc (-N) N)
    (hU : ∀ n, U n ∈ orderedChamber m) (hX : ∀ n, X n ∈ orderedChamber m)
    (hlim : Tendsto (fun n => curvature N (U n) (X n) (b n)) atTop
      (𝓝 (curvatureFloor k N m))) :
    Tendsto b atTop (𝓝 0) ∧
      Tendsto U atTop (𝓝 fun _ => m) ∧ Tendsto X atTop (𝓝 fun _ => m) := by
  let M := N + m
  let w := compactMean (0 : Fin k → ℝ) 0 (fun y => ∑ j, y j ^ 4) / M ^ 2
  let a n := offset N m (b n) (U n)
  let c n := rightOffset N m (b n) (X n)
  let d n := ∑ i, ((a n i) ^ 2 + (c n i) ^ 2)
  have hM : 0 < M := add_pos hN hm
  have hw : 0 < w := div_pos (compactMean_base_fourth_pos hk) (sq_pos_of_pos hM)
  have hgap (n : ℕ) : d n ≤ (curvature N (U n) (X n) (b n) - curvatureFloor k N m) / w := by
    apply (le_div_iff₀ hw).mpr
    linarith only [show curvatureFloor k N m + w * d n <
      curvature N (U n) (X n) (b n) from gap hk hN hm (hb n) (hU n) (hX n)]
  have hd₀ (n : ℕ) : 0 ≤ d n :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd : Tendsto d atTop (𝓝 0) := squeeze_zero hd₀
    hgap (by simpa using (hlim.sub_const (curvatureFloor k N m)).div_const w)
  have hcoord (i : Fin k) (n : ℕ) : (a n i) ^ 2 + (c n i) ^ 2 ≤ d n :=
    Finset.single_le_sum (fun j _ => add_nonneg (sq_nonneg (a n j)) (sq_nonneg (c n j)))
      (Finset.mem_univ i)
  have hsqrt : Tendsto (fun n => √(d n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using! Real.continuous_sqrt.continuousAt.tendsto.comp hd
  have ha (i : Fin k) : Tendsto (fun n => a n i) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hsqrt
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) (hd₀ n)]
    rw [sq_abs]
    linarith [hcoord i n, sq_nonneg (c n i)]
  have hc (i : Fin k) : Tendsto (fun n => c n i) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hsqrt
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) (hd₀ n)]
    rw [sq_abs]
    linarith [hcoord i n, sq_nonneg (a n i)]
  have hsum (i : Fin k) (n : ℕ) : M * (a n i + c n i) =
      (m - U n i) + (m - X n i) := by
    dsimp [a, c, offset, rightOffset, M]
    field_simp [hM.ne']
    ring
  have hsumlim (i : Fin k) : Tendsto (fun n => M * (a n i + c n i)) atTop (𝓝 0) := by
    simpa using ((ha i).add (hc i)).const_mul M
  have hud (i : Fin k) : Tendsto (fun n => m - U n i) atTop (𝓝 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr ((hU n).2 i).2.le)
      (fun n => by rw [hsum]; linarith [((hX n).2 i).2]) (hsumlim i)
  have hxd (i : Fin k) : Tendsto (fun n => m - X n i) atTop (𝓝 0) :=
    squeeze_zero (fun n => sub_nonneg.mpr ((hX n).2 i).2.le)
      (fun n => by rw [hsum]; linarith [((hU n).2 i).2]) (hsumlim i)
  let i : Fin k := ⟨0, hk⟩
  have hbl (n : ℕ) : M * a n i - (m - U n i) = b n := by
    dsimp [a, offset, M]
    field_simp [hM.ne']
    ring
  exact ⟨(by simpa [hbl] using ((ha i).const_mul M).sub (hud i)),
    tendsto_pi_nhds.mpr fun j => by simpa using (hud j).const_sub m,
    tendsto_pi_nhds.mpr fun j => by simpa using (hxd j).const_sub m⟩

section Coalescence

private abbrev Offsets (k : ℕ) := (Fin k → ℝ) × (Fin k → ℝ)

private abbrev offsetBox (k : ℕ) : Set (Offsets k) :=
  Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2) ×ˢ
    Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2)

local notation "D" => offsetBox k

private theorem offsetBox_mem_nhds : offsetBox k ∈ 𝓝 0 := by
  have h : ∀ᶠ a : Fin k → ℝ in 𝓝 0,
      a ∈ Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2) := by
    have hc (i : Fin k) : ∀ᶠ a : Fin k → ℝ in 𝓝 0,
        -(1 / 2 : ℝ) ≤ a i ∧ a i ≤ 1 / 2 := by
      have h0 : Icc (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 ((0 : Fin k → ℝ) i) := by
        simp only [Pi.zero_apply]
        exact Icc_mem_nhds (by norm_num) (by norm_num)
      exact (continuous_apply i).continuousAt.preimage_mem_nhds h0
    exact (eventually_all.mpr hc).mono fun a ha => ⟨fun i => (ha i).1, fun i => (ha i).2⟩
  exact (prod_mem_nhds_iff.mpr ⟨h, h⟩)

private theorem box_lt_one {p : Offsets k} (hp : p ∈ D) (i : Fin k) :
    p.1 i < 1 ∧ p.2 i < 1 :=
  ⟨(hp.1.2 i).trans_lt (by norm_num), (hp.2.2 i).trans_lt (by norm_num)⟩

private theorem reciprocal_continuousOn_box (i j : Fin k) :
    ContinuousOn (fun z : Offsets k × (Fin k → ℝ) => reciprocalFactor (z.1.1 i) (z.2 j))
      (D ×ˢ B) ∧
    ContinuousOn (fun z : Offsets k × (Fin k → ℝ) => reciprocalFactor (z.1.2 i) (z.2 j))
      (D ×ˢ B) := by
  constructor <;> unfold reciprocalFactor
  · exact (show Continuous (fun z : Offsets k × (Fin k → ℝ) => 1 - z.1.1 i * z.2 j) by
      fun_prop).continuousOn.inv₀ fun z hz =>
        (compactDenominator_pos (box_lt_one hz.1 i).1 ⟨hz.2.1 j, hz.2.2 j⟩).ne'
  · exact (show Continuous (fun z : Offsets k × (Fin k → ℝ) => 1 - z.1.2 i * z.2 j) by
      fun_prop).continuousOn.inv₀ fun z hz =>
        (compactDenominator_pos (box_lt_one hz.1 i).2 ⟨hz.2.1 j, hz.2.2 j⟩).ne'

private theorem integral_continuousOn_box {f : Offsets k → (Fin k → ℝ) → ℝ}
    (hf : ContinuousOn (fun z => f z.1 z.2) (D ×ˢ B)) :
    ContinuousOn (fun p => ∫ y, f p y ∂μ) D := by
  have hc : IsCompact (D ×ˢ B) := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨bound, hbound⟩ := (hc.image_of_continuousOn hf.norm).bddAbove
  have hs := (orderedChamber_open (k := k) 1).measurableSet
  have hcube : ∀ᵐ y ∂μ, y ∈ B :=
    (ae_restrict_iff' hs).mpr (ae_of_all _ fun _ hy => chamber_subset_cube hy)
  apply continuousOn_of_dominated (bound := fun _ => bound)
  · intro p hp
    have hslice : ContinuousOn (f p) B :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hp, hy⟩)
    exact ((hslice.integrableOn_compact isCompact_Icc).mono_set
      chamber_subset_cube).aestronglyMeasurable
  · exact fun p hp => hcube.mono fun y hy => hbound ⟨(p, y), ⟨hp, hy⟩, rfl⟩
  · exact ((continuousOn_const (c := bound)).integrableOn_compact (K := B)
      isCompact_Icc).mono_set chamber_subset_cube
  · exact hcube.mono fun y hy =>
      hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hp => ⟨hp, hy⟩)

private theorem compactMean_continuousOn_box {f : Offsets k → (Fin k → ℝ) → ℝ}
    (hf : ContinuousOn (fun z => f z.1 z.2) (D ×ˢ B)) :
    ContinuousOn (fun p => compactMean p.1 p.2 (f p)) D := by
  have hd : ContinuousOn (fun z : Offsets k × (Fin k → ℝ) =>
      orderedDifferences z.2 ^ 2 * compactTilt z.1.1 z.1.2 z.2) (D ×ˢ B) :=
    ((differences_continuous.comp continuous_snd).pow 2).continuousOn.mul
      (continuousOn_finsetProd _ fun i _ => continuousOn_finsetProd _ fun j _ =>
        (reciprocal_continuousOn_box i j).1.mul (reciprocal_continuousOn_box i j).2)
  exact (integral_continuousOn_box (hd.mul hf)).div (integral_continuousOn_box hd)
    (fun p hp => (compactNormalizer_pos _ _ (fun i => (box_lt_one hp i).1)
      (fun i => (box_lt_one hp i).2)).ne')

private def offsetCurvature (M : ℝ) (p : Offsets k) : ℝ :=
  let mean := compactMean p.1 p.2
  let score := compactScore M p.1 p.2
  mean (compactHessian M p.1 p.2) + mean (fun y => (score y - mean score) ^ 2)

private theorem coalescing_mean_limit (hk : 0 < k) {M : ℝ} (hM : 0 < M) :
    ContinuousAt (offsetCurvature (k := k) M) 0 ∧
      offsetCurvature (k := k) M 0 =
        (k : ℝ) ^ 2 * (3 * (k : ℝ) ^ 2 - 1) / ((4 * (k : ℝ) ^ 2 - 1) * M ^ 2) := by
  constructor
  · have hcoord (j : Fin k) :
        ContinuousOn (fun z : Offsets k × (Fin k → ℝ) => z.2 j / M) (D ×ˢ B) :=
      (show Continuous (fun z : Offsets k × (Fin k → ℝ) => z.2 j / M) by fun_prop).continuousOn
    have hs : ContinuousOn (fun z : Offsets k × (Fin k → ℝ) =>
        compactScore M z.1.1 z.1.2 z.2) (D ×ˢ B) :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((hcoord j).mul (reciprocal_continuousOn_box i j).1).sub
          ((hcoord j).mul (reciprocal_continuousOn_box i j).2)
    have hq : ContinuousOn (fun z : Offsets k × (Fin k → ℝ) =>
        compactHessian M z.1.1 z.1.2 z.2) (D ×ˢ B) :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (((hcoord j).mul (reciprocal_continuousOn_box i j).1).pow 2).add
          (((hcoord j).mul (reciprocal_continuousOn_box i j).2).pow 2)
    let score (p : Offsets k) := compactScore M p.1 p.2
    let meanScore (p : Offsets k) := compactMean p.1 p.2 (score p)
    have hsmean : ContinuousOn (fun z : Offsets k × (Fin k → ℝ) => meanScore z.1)
        (D ×ˢ B) :=
      (compactMean_continuousOn_box (f := score) hs).comp continuous_fst.continuousOn
        (fun _ hz => hz.1)
    have hv := compactMean_continuousOn_box (f := fun p y => (score p y - meanScore p) ^ 2)
      ((hs.sub hsmean).pow 2)
    exact ((compactMean_continuousOn_box (f := fun p => compactHessian M p.1 p.2) hq).add
      hv).continuousAt offsetBox_mem_nhds
  · have hs (y : Fin k → ℝ) : compactScore M 0 0 y = 0 := by simp [compactScore]
    have hq (y : Fin k → ℝ) :
        compactHessian M 0 0 y = (2 * (k : ℝ) / M ^ 2) * ∑ j, y j ^ 2 := by
      simp only [compactHessian, reciprocalFactor, Pi.zero_apply, zero_mul, sub_zero, inv_one,
        mul_one]
      have hrow : (∑ j : Fin k, ((y j / M) ^ 2 + (y j / M) ^ 2)) =
          (2 / M ^ 2) * ∑ j, y j ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [div_pow]
        ring
      rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp only [offsetCurvature, Prod.fst_zero, Prod.snd_zero, hs, hq, compactMean, mul_zero,
      integral_zero, zero_div, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    have hbase := ordered_sqVandermonde_secondMoment hk
    simp only [compactTilt, reciprocalFactor, Pi.zero_apply, zero_mul, sub_zero, inv_one, mul_one,
      Finset.prod_const_one]
    simp_rw [show ∀ y : Fin k → ℝ,
      orderedDifferences y ^ 2 * (2 * (k : ℝ) / M ^ 2 * ∑ j, y j ^ 2) =
        (2 * (k : ℝ) / M ^ 2) * ((∑ j, y j ^ 2) * orderedDifferences y ^ 2) from
      fun y => by ring]
    rw [integral_const_mul, mul_div_assoc, hbase]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hden : 4 * (k : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hM.ne', hden]

private theorem minimizing_sufficient (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    {b : ℕ → ℝ} {U X : ℕ → Fin k → ℝ}
    (hb : ∀ n, b n ∈ Icc (-N) N)
    (hU : ∀ n, U n ∈ orderedChamber m) (hX : ∀ n, X n ∈ orderedChamber m)
    (hb₀ : Tendsto b atTop (𝓝 0))
    (hU₀ : Tendsto U atTop (𝓝 fun _ => m)) (hX₀ : Tendsto X atTop (𝓝 fun _ => m)) :
    Tendsto (fun n => curvature N (U n) (X n) (b n)) atTop (𝓝 (curvatureFloor k N m)) := by
  let a n := offset N m (b n) (U n)
  let c n := rightOffset N m (b n) (X n)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_pi_nhds.mpr fun i => by
    simpa [a, offset] using ((hb₀.const_add m).sub (tendsto_pi_nhds.mp hU₀ i)).div_const (N + m)
  have hc : Tendsto c atTop (𝓝 0) := tendsto_pi_nhds.mpr fun i => by
    simpa [c, rightOffset, sub_eq_add_neg] using
      ((hb₀.neg.const_add m).sub (tendsto_pi_nhds.mp hX₀ i)).div_const (N + m)
  obtain ⟨hcont, hzero⟩ := coalescing_mean_limit (k := k) hk (add_pos hN hm)
  have hlim := hcont.tendsto.comp (ha.prodMk_nhds hc)
  rw [hzero] at hlim
  refine hlim.congr fun n => ?_
  simpa only [Function.comp_apply, offsetCurvature] using
    ((continuedCauchyCompound_logCurvature N m (U n) (X n) hk hN hm
      (hb n) (hU n) (hX n)).2.1.deriv).symm

end Coalescence

/-- An admissible sequence minimizes the curvature exactly when its parameter tends
to zero and both ordered tuples converge coordinatewise to the upper endpoint. -/
theorem continuedCauchyCompound_minimizing_iff (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    {b : ℕ → ℝ} {U X : ℕ → Fin k → ℝ}
    (hb : ∀ n, b n ∈ Icc (-N) N)
    (hU : ∀ n, U n ∈ orderedChamber m) (hX : ∀ n, X n ∈ orderedChamber m) :
    Tendsto (fun n => deriv (deriv (fun t => Real.log (continuedCauchyCompound N t (U n) (X n))))
      (b n)) atTop (𝓝 (curvatureFloor k N m)) ↔
    Tendsto b atTop (𝓝 0) ∧ Tendsto U atTop (𝓝 fun _ => m) ∧
      Tendsto X atTop (𝓝 fun _ => m) :=
  ⟨minimizing_necessary hk hN hm hb hU hX,
    fun ⟨hb₀, hU₀, hX₀⟩ => minimizing_sufficient hk hN hm hb hU hX hb₀ hU₀ hX₀⟩

/-- A strictly ordered recovery sequence at the interior parameter zero. -/
theorem continuedCauchyCompound_recovery (hk : 0 < k) (hN : 0 < N) (hm : 0 < m) :
    ∃ U : ℕ → Fin k → ℝ, (∀ n, U n ∈ orderedChamber m) ∧
      Tendsto U atTop (𝓝 fun _ => m) ∧
      Tendsto (fun n => deriv (deriv (fun t => Real.log
        (continuedCauchyCompound N t (U n) (U n)))) 0) atTop (𝓝 (curvatureFloor k N m)) := by
  let ε (n : ℕ) := (m / ((k : ℝ) + 1)) * (1 / ((n : ℝ) + 1))
  let U (n : ℕ) (i : Fin k) := m - ((k : ℝ) - i.val) * ε n
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεle (n : ℕ) : ε n ≤ m / ((k : ℝ) + 1) := by
    apply mul_le_of_le_one_right (by positivity)
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hU (n : ℕ) : U n ∈ orderedChamber m := by
    constructor
    · intro i j hij
      have hij' : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hij
      exact sub_lt_sub_left (mul_lt_mul_of_pos_right (sub_lt_sub_left hij' _) (hε n)) _
    · intro i
      have hi : (i.val : ℝ) < k := Nat.cast_lt.mpr i.isLt
      have hgap := sub_pos.mpr hi
      have hlt : (k : ℝ) * (m / ((k : ℝ) + 1)) < m := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith
      refine ⟨sub_pos.mpr (?_ : ((k : ℝ) - i.val) * ε n < m), sub_lt_self _ (mul_pos hgap (hε n))⟩
      exact (mul_le_mul (sub_le_self _ (Nat.cast_nonneg _)) (hεle n) (hε n).le
        (Nat.cast_nonneg _)).trans_lt hlt
  have hε₀ : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (m / ((k : ℝ) + 1))
  have hU₀ : Tendsto U atTop (𝓝 fun _ => m) := tendsto_pi_nhds.mpr fun i => by
    simpa [U] using ((hε₀.const_mul ((k : ℝ) - i.val)).const_sub m)
  have hzero : (0 : ℝ) ∈ Icc (-N) N := ⟨by linarith, hN.le⟩
  exact ⟨U, hU, hU₀, (continuedCauchyCompound_minimizing_iff hk hN hm (fun _ => hzero) hU hU).2
    ⟨tendsto_const_nhds, hU₀, hU₀⟩⟩

/-- The exact infimum over the closed parameter interval and both open ordered chambers. -/
theorem continuedCauchyCompound_curvature_sInf (hk : 0 < k) (hN : 0 < N) (hm : 0 < m) :
    sInf {r : ℝ | ∃ b ∈ Icc (-N) N, ∃ U ∈ orderedChamber (k := k) m,
      ∃ X ∈ orderedChamber m, r =
        deriv (deriv (fun t => Real.log (continuedCauchyCompound N t U X))) b} =
      curvatureFloor k N m := by
  let S := {r : ℝ | ∃ b ∈ Icc (-N) N, ∃ U ∈ orderedChamber (k := k) m,
    ∃ X ∈ orderedChamber m, r = curvature N U X b}
  obtain ⟨U, hU, _, hlim⟩ := continuedCauchyCompound_recovery hk hN hm
  have hzero : (0 : ℝ) ∈ Icc (-N) N := ⟨by linarith, hN.le⟩
  have hmem (n : ℕ) : curvature N (U n) (U n) 0 ∈ S := ⟨0, hzero, U n, hU n, U n, hU n, rfl⟩
  change sInf S = _
  apply IsGLB.csInf_eq _ ⟨_, hmem 0⟩
  constructor
  · rintro r ⟨b, hb, U', hU', X, hX, rfl⟩
    exact (floor_lt hk hN hm hb hU' hX).le
  · intro r hr
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => hr (hmem n))

section Chords

private abbrev shiftedLog (C N : ℝ) (U X : Fin k → ℝ) (t : ℝ) : ℝ :=
  logKernel N U X t - C / 2 * t ^ 2

private theorem shifted_derivative (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    {U X : Fin k → ℝ} (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m)
    (C : ℝ) {b : ℝ} (hb : b ∈ Icc (-N) N) :
    HasDerivAt (shiftedLog C N U X) (deriv (logKernel N U X) b - C * b) b := by
  have h := (continuedCauchyCompound_logCurvature N m U X hk hN hm hb hU hX).1
  have hq : HasDerivAt (fun t => C / 2 * t ^ 2) (C * b) b := by
    convert ((hasDerivAt_id b).pow 2).const_mul (C / 2) using 1
    · rfl
    · change C * b = C / 2 * ((2 : ℝ) * b ^ 1 * 1)
      ring
  change HasDerivAt _ (deriv (fun t => Real.log (continuedCauchyCompound N t U X)) b - C * b) b
  rw [h.deriv]
  exact h.sub hq

private theorem shifted_second_derivative (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    {U X : Fin k → ℝ} (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m)
    (C : ℝ) {b : ℝ} (hb : b ∈ Ioo (-N) N) :
    HasDerivAt (deriv (shiftedLog C N U X)) (curvature N U X b - C) b := by
  have hb' : b ∈ Icc (-N) N := Ioo_subset_Icc_self hb
  have h := (continuedCauchyCompound_logCurvature N m U X hk hN hm hb' hU hX).2.1
  have h₀ := h.sub ((hasDerivAt_id b).const_mul C)
  rw [← h.deriv] at h₀
  simp only [id_eq, mul_one] at h₀
  have hnb : ∀ᶠ t in 𝓝 b, t ∈ Icc (-N) N := Icc_mem_nhds hb.1 hb.2
  exact h₀.congr_of_eventuallyEq (hnb.mono fun _ ht =>
    (shifted_derivative hk hN hm hU hX C ht).deriv)

/-- Subtracting the sharp quadratic leaves a strictly convex log kernel on the
entire closed parameter interval. -/
theorem continuedCauchyCompound_strictConvexOn (hk : 0 < k) (hN : 0 < N) (hm : 0 < m)
    {U X : Fin k → ℝ} (hU : U ∈ orderedChamber m) (hX : X ∈ orderedChamber m) :
    StrictConvexOn ℝ (Icc (-N) N) (fun b => Real.log (continuedCauchyCompound N b U X) -
      curvatureFloor k N m / 2 * b ^ 2) := by
  let C := curvatureFloor k N m
  refine strictConvexOn_of_deriv2_pos (convex_Icc _ _) (fun b hb =>
    (shifted_derivative hk hN hm hU hX C hb).continuousAt.continuousWithinAt) ?_
  intro b hb
  rw [interior_Icc] at hb
  change 0 < deriv (deriv (shiftedLog C N U X)) b
  rw [(shifted_second_derivative hk hN hm hU hX C hb).deriv]
  exact sub_pos.mpr (floor_lt hk hN hm (Ioo_subset_Icc_self hb) hU hX)

/-- The curvature floor is the largest common closed-interval chord modulus,
even when the chord inequality is only weak. -/
theorem continuedCauchyCompound_chordModulus_isGreatest (hk : 0 < k) (hN : 0 < N) (hm : 0 < m) :
    IsGreatest {C : ℝ | ∀ U ∈ orderedChamber (k := k) m, ∀ X ∈ orderedChamber m,
      ConvexOn ℝ (Icc (-N) N) (fun b => Real.log (continuedCauchyCompound N b U X) -
        C / 2 * b ^ 2)} (curvatureFloor k N m) := by
  refine ⟨fun U hU X hX => (continuedCauchyCompound_strictConvexOn hk hN hm hU hX).convexOn, ?_⟩
  intro C hC
  obtain ⟨U, hU, _, hlim⟩ := continuedCauchyCompound_recovery hk hN hm
  have hneg : -N < 0 := neg_lt_zero.mpr hN
  have hzero : (0 : ℝ) ∈ Ioo (-N) N := ⟨hneg, hN⟩
  apply ge_of_tendsto hlim
  refine Eventually.of_forall fun n => ?_
  have hc : ConvexOn ℝ (Icc (-N) N) (shiftedLog C N (U n) (U n)) :=
    hC (U n) (hU n) (U n) (hU n)
  have hmono := hc.monotoneOn_deriv fun _ ht =>
    (shifted_derivative hk hN hm (hU n) (hU n) C ht).differentiableAt
  have hd := hmono.derivWithin_nonneg (x := (0 : ℝ))
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hneg hN),
    (shifted_second_derivative hk hN hm (hU n) (hU n) C hzero).deriv] at hd
  exact sub_nonneg.mp hd

end Chords

end
end D5.S3.Analytic.Fourier.CauchyCompoundSharpness
