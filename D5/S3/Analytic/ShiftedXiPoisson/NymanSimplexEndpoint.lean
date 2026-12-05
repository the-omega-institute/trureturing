/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpoint
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpoint
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.DominatedConvergence]
   utility: none
   digest: Match the exact endpoint coefficient of the tetrahedral exponential average. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteScaleTail

/-! # Endpoint limit of the uniform tetrahedral exponential average

The weighted coordinate identity is the exponential case of the divided-difference
recursion associated with the Genocchi–Hermite simplex formula (de Boor,
*Divided Differences*, equation (52), https://arxiv.org/abs/math/0502036).
The limit follows from the weighted identity and dominated convergence. Watson's
lemma gives another endpoint method (DLMF §2.3(ii), https://dlmf.nist.gov/2.3.ii).
-/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpoint

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal

open NymanFiniteScaleTail (tetrahedronAverage tetrahedronAverage_eq tetrahedronExp)
open NymanThreeGapSplitting (triangle simplexExp simplexExp_continuous)
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords simplexCoords_isClosed simplexCoords_isCompact simplex_sum_boundary_null
    simplex_volume)

private theorem triangle_eq_simplexCoords : triangle = simplexCoords 3 := by
  ext u
  change (0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1) ↔
    (∀ i : Fin 2, 0 ≤ u i) ∧ ∑ i : Fin 2, u i ≤ 1
  rw [Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]

private theorem triangle_isCompact : IsCompact triangle := by
  rw [triangle_eq_simplexCoords]
  exact simplexCoords_isCompact 3

-- Check the face's probability normalization using the same coordinate volume.
example : volume triangle = (2 : ℝ≥0∞)⁻¹ := by
  rw [triangle_eq_simplexCoords]
  simpa [Nat.factorial_succ] using simplex_volume 2

private theorem snoc_mem_simplexCoords (u : Fin 2 → ℝ) (t : ℝ) :
    Fin.snoc u t ∈ simplexCoords 4 ↔ u ∈ triangle ∧ t ∈ Icc 0 (1 - (u 0 + u 1)) := by
  change ((∀ i : Fin 3, 0 ≤ (Fin.snoc u t : Fin 3 → ℝ) i) ∧
    ∑ i : Fin 3, (Fin.snoc u t : Fin 3 → ℝ) i ≤ 1) ↔
    (0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1) ∧ (0 ≤ t ∧ t ≤ 1 - (u 0 + u 1))
  rw [(Fin.last 2).forall_iff_succAbove, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, Fin.succAbove_last, Fin.snoc_castSucc, Fin.forall_fin_two,
    Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨ht, h0, h1⟩, hsum⟩
    exact ⟨⟨h0, h1, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨h0, h1, _⟩, ht, hsum⟩
    exact ⟨⟨ht, h0, h1⟩, by linarith⟩

private theorem weighted_slice (α β γ δ : ℝ) (u : Fin 2 → ℝ) (hu : u ∈ triangle) :
    (γ - δ) * (∫ t in Icc 0 (1 - (u 0 + u 1)), tetrahedronExp α β γ δ (Fin.snoc u t)) =
      simplexExp α β γ u - simplexExp α β δ u := by
  let R : ℝ := 1 - (u 0 + u 1)
  let A : ℝ := u 0 * α + u 1 * β
  let F : ℝ → ℝ := fun t => Real.exp (A + δ * R + (γ - δ) * t)
  have hR : 0 ≤ R := sub_nonneg.mpr hu.2.2
  have hF (t : ℝ) : HasDerivAt F ((γ - δ) * F t) t := by
    have h := ((hasDerivAt_const t (A + δ * R)).add
      ((hasDerivAt_id t).const_mul (γ - δ))).exp
    simpa [F, mul_comm] using h
  have hcont : Continuous (fun t => (γ - δ) * F t) := by
    dsimp [F]
    fun_prop
  have htet (t : ℝ) : tetrahedronExp α β γ δ (Fin.snoc u t) = F t := by
    unfold tetrahedronExp F
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
      show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
      show (2 : Fin 3) = Fin.last 2 from rfl]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    congr 1
    dsimp [A, R]
    ring
  have htop : F R = simplexExp α β γ u := by
    unfold F simplexExp
    congr 1
    dsimp [A, R]
    ring
  have hbottom : F 0 = simplexExp α β δ u := by
    unfold F simplexExp
    congr 1
    dsimp [A, R]
    ring
  calc
    _ = ∫ t in (0 : ℝ)..R, (γ - δ) * F t := by
      rw [intervalIntegral.integral_of_le hR, ← integral_Icc_eq_integral_Ioc,
        integral_const_mul]
      simp only [htet, R]
    _ = F R - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
        (hcont.intervalIntegrable 0 R)
    _ = _ := by rw [htop, hbottom]

/-- The difference of the two normalized face integrals equals the weighted normalized
tetrahedral integral. The multiplicative identity includes coincident coefficients. -/
private theorem tetrahedronAverage_mul_sub (α β γ δ : ℝ) :
    (γ - δ) * tetrahedronAverage α β γ δ / 3 =
      2 * (∫ u in triangle, simplexExp α β γ u) -
        2 * (∫ u in triangle, simplexExp α β δ u) := by
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)
  have he : MeasurePreserving e.symm volume volume :=
    MeasurePreserving.symm e
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))
  have hsnoc (t : ℝ) (u : Fin 2 → ℝ) : e.symm (t, u) = Fin.snoc u t := by
    change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).symm
      (t, u) = _
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
    change Fin.insertNth (α := fun _ : Fin 3 => ℝ) (Fin.last 2) t u = _
    exact Fin.insertNth_last' t u
  let g : (Fin 3 → ℝ) → ℝ := (simplexCoords 4).indicator (tetrahedronExp α β γ δ)
  have htet : Continuous (tetrahedronExp α β γ δ) := by
    unfold tetrahedronExp
    fun_prop
  have hs : MeasurableSet (simplexCoords 4) := (simplexCoords_isClosed 4).measurableSet
  have hg : Integrable g volume :=
    (integrable_indicator_iff hs).2
      (htet.continuousOn.integrableOn_compact (simplexCoords_isCompact 4))
  have hprod : Integrable (g ∘ e.symm) (volume.prod volume) :=
    he.integrable_comp_of_integrable hg
  have hsplit :
      (∫ x in simplexCoords 4, tetrahedronExp α β γ δ x) =
        ∫ u : Fin 2 → ℝ, ∫ t : ℝ, g (Fin.snoc u t) := by
    rw [← integral_indicator hs]
    change (∫ x, g x) = _
    rw [← he.integral_comp' g]
    change (∫ p, (g ∘ e.symm) p ∂volume.prod volume) = _
    rw [integral_prod_symm _ hprod]
    simp only [Function.comp_apply, hsnoc]
  have hfaceInt (η : ℝ) : IntegrableOn (simplexExp α β η) triangle :=
    (simplexExp_continuous α β η).continuousOn.integrableOn_compact triangle_isCompact
  have hfibre (u : Fin 2 → ℝ) :
      (γ - δ) * (∫ t : ℝ, g (Fin.snoc u t)) =
        triangle.indicator (fun x => simplexExp α β γ x - simplexExp α β δ x) u := by
    by_cases hu : u ∈ triangle
    · rw [indicator_of_mem hu]
      have hg_eq (t : ℝ) :
          g (Fin.snoc u t) = (Icc 0 (1 - (u 0 + u 1))).indicator
            (fun s => tetrahedronExp α β γ δ (Fin.snoc u s)) t := by
        have hmem := (snoc_mem_simplexCoords u t).trans (and_iff_right hu)
        simp only [g, Set.indicator, hmem]
      simp_rw [hg_eq]
      rw [integral_indicator measurableSet_Icc]
      exact weighted_slice α β γ δ u hu
    · rw [indicator_of_notMem hu]
      have hg_zero (t : ℝ) : g (Fin.snoc u t) = 0 :=
        indicator_of_notMem (fun h => hu ((snoc_mem_simplexCoords u t).1 h).1) _
      simp [hg_zero]
  rw [tetrahedronAverage_eq]
  calc
    _ = 2 * ((γ - δ) * (∫ x in simplexCoords 4, tetrahedronExp α β γ δ x)) := by ring
    _ = 2 * (∫ u : Fin 2 → ℝ, (γ - δ) * (∫ t : ℝ, g (Fin.snoc u t))) := by
      rw [hsplit, integral_const_mul]
    _ = 2 * (∫ u in triangle, simplexExp α β γ u - simplexExp α β δ u) := by
      simp_rw [hfibre]
      rw [integral_indicator triangle_isCompact.isClosed.measurableSet]
    _ = _ := by
      rw [integral_sub (hfaceInt γ) (hfaceInt δ), mul_sub]

private theorem triangle_integral_tendsto_zero (α β : ℝ) :
    Tendsto (fun lam : ℝ => ∫ u in triangle, simplexExp α β (-lam) u) atTop (𝓝 0) := by
  have hmem : ∀ᵐ u ∂(volume.restrict triangle), u ∈ triangle :=
    ae_restrict_mem triangle_isCompact.isClosed.measurableSet
  have hboundary : ∀ᵐ u : Fin 2 → ℝ ∂volume, u 0 + u 1 ≠ 1 := by
    have hz := simplex_sum_boundary_null 2 1 (by norm_num)
    simp_rw [Fin.sum_univ_two] at hz
    exact ae_iff.mpr (by simpa only [not_not] using hz)
  have h :=
    tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict triangle) (l := atTop)
      (F := fun lam : ℝ => simplexExp α β (-lam)) (f := fun _ => (0 : ℝ))
      (fun _ => Real.exp (|α| + |β|))
      (Eventually.of_forall fun lam => (simplexExp_continuous α β (-lam)).aestronglyMeasurable)
      ?_ ?_ ?_
  · simpa using h
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    filter_upwards [hmem] with u hu
    rcases hu with ⟨h0, h1, hsum⟩
    have h0le : u 0 ≤ 1 := by linarith
    have h1le : u 1 ≤ 1 := by linarith
    have ha : u 0 * α ≤ |α| :=
      (mul_le_mul_of_nonneg_left (le_abs_self α) h0).trans
        (by simpa using mul_le_mul_of_nonneg_right h0le (abs_nonneg α))
    have hb : u 1 * β ≤ |β| :=
      (mul_le_mul_of_nonneg_left (le_abs_self β) h1).trans
        (by simpa using mul_le_mul_of_nonneg_right h1le (abs_nonneg β))
    have hlast := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsum) (neg_nonpos.mpr hlam)
    rw [simplexExp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    linarith
  · exact continuous_const.continuousOn.integrableOn_compact triangle_isCompact
  · filter_upwards [hmem, ae_restrict_of_ae (s := triangle) hboundary] with u hu hne
    have hR : 0 < 1 - (u 0 + u 1) := sub_pos.mpr (lt_of_le_of_ne hu.2.2 hne)
    have hlin : Tendsto (fun lam : ℝ => -(1 - (u 0 + u 1)) * lam) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hR)
    apply Real.tendsto_exp_atBot.comp
    simpa only [Function.comp_def, neg_mul, mul_neg] using
      tendsto_atBot_add_const_left _ (u 0 * α + u 1 * β) hlin

/-- The exact endpoint coefficient for fixed real face exponents and a real fourth
exponent tending to negative infinity. The triangle has coordinate volume 1 / 2. -/
theorem tetrahedronAverage_endpoint_limit (α β γ : ℝ) :
    Tendsto (fun lam : ℝ => lam * tetrahedronAverage α β γ (-lam) / 3) atTop
      (𝓝 (2 * (∫ u in triangle, simplexExp α β γ u))) := by
  have hdenom : Tendsto (fun lam : ℝ => lam + γ) atTop atTop :=
    tendsto_atTop_add_const_right _ γ tendsto_id
  have hinv : Tendsto (fun lam : ℝ => (lam + γ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdenom
  have hnonzero : ∀ᶠ lam : ℝ in atTop, lam + γ ≠ 0 := by
    filter_upwards [eventually_gt_atTop (-γ)] with lam hlam
    exact ne_of_gt (by linarith)
  have hratio : Tendsto (fun lam : ℝ => lam / (lam + γ)) atTop (𝓝 1) := by
    have h := (hinv.const_mul γ).const_sub (1 : ℝ)
    simp only [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hnonzero] with lam hlam
    field_simp
    ring
  have hface := (triangle_integral_tendsto_zero α β).const_mul (2 : ℝ)
  have hdiff := hface.const_sub (2 * (∫ u in triangle, simplexExp α β γ u))
  have hlim := hratio.mul hdiff
  simp only [mul_zero, sub_zero, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hnonzero] with lam hlam
  have hrec := tetrahedronAverage_mul_sub α β γ (-lam)
  rw [sub_neg_eq_add, add_comm γ lam] at hrec
  rw [← hrec]
  field_simp

end D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpoint
