/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpointRate
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpointRate
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Quantify the triangular endpoint discrepancy for the normalized tetrahedral average. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpoint

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpointRate

open MeasureTheory Set
open scoped ENNReal

open NymanFiniteScaleTail (tetrahedronAverage tetrahedronAverage_eq tetrahedronExp)
open NymanThreeGapSplitting (triangle simplexExp simplexExp_continuous)
open NymanSimplexEndpoint (triangle_eq_simplexCoords triangle_isCompact snoc_mem_simplexCoords
  tetrahedronAverage_mul_sub)
open D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexCoords simplexCoords_isClosed simplexCoords_isCompact simplex_volume)

private theorem slack_slice_le {R lam : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 1) (hlam : 0 ≤ lam) :
    (∫ y in Icc 0 R, Real.exp ((y - R) * lam)) ≤ 2 / (1 + lam) := by
  let f (y : ℝ) := Real.exp ((y - R) * lam)
  have hf : Continuous f := by dsimp [f]; fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR]
  change (∫ y in (0 : ℝ)..R, f y) ≤ 2 / (1 + lam)
  have h0 : (∫ y in (0 : ℝ)..R, f y) ≤ 1 := by
    calc
      _ ≤ ∫ _y in (0 : ℝ)..R, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_on hR (hf.intervalIntegrable ..)
          (continuous_const.intervalIntegrable ..)
        intro y hy
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) hlam)
      _ = R := by simp
      _ ≤ 1 := hR'
  by_cases hsmall : lam ≤ 1
  · refine h0.trans ((le_div_iff₀ (by positivity : 0 < 1 + lam)).2 ?_)
    linarith
  · have hl : 0 < lam := by linarith
    let F (y : ℝ) := f y / lam
    have hd (y : ℝ) : HasDerivAt F (f y) y := by
      have h := ((((hasDerivAt_id y).sub_const R).mul_const lam).exp).div_const lam
      have heq : Real.exp ((y - R) * lam) * (1 * lam) / lam = f y := by
        dsimp [f]
        field_simp
      simpa only [id_eq, heq] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      (hf.intervalIntegrable ..)]
    have hF : F R - F 0 ≤ 1 / lam := by
      dsimp [F, f]
      simp only [sub_self, zero_mul, Real.exp_zero]
      exact sub_le_self _ (by positivity)
    refine hF.trans ?_
    apply (div_le_div_iff₀ hl (by positivity : 0 < 1 + lam)).2
    linarith

private theorem triangle_weighted_bound (α β lam : ℝ) (hlam : 0 ≤ lam) :
    (∫ u in triangle, simplexExp α β (-lam) u) ≤
      Real.exp (|α| + |β|) * (2 / (1 + lam)) := by
  have htriangle : triangle = {u : Fin 2 → ℝ | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1} := rfl
  have hs : MeasurableSet triangle := by
    rw [htriangle]
    exact ((isClosed_le continuous_const (continuous_apply 0)).inter
        ((isClosed_le continuous_const (continuous_apply 1)).inter
          (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))).measurableSet
  have hcompact : IsCompact triangle := by
    have heq : triangle = D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound.simplexCoords 3 := by
      ext u
      change (0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1) ↔
        (∀ i : Fin 2, 0 ≤ u i) ∧ ∑ i : Fin 2, u i ≤ 1
      rw [Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]
    rw [heq]
    exact D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound.simplexCoords_isCompact 3
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have he : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinTwo (fun _ => ℝ)).symm e
  let f := simplexExp α β (-lam)
  let g := triangle.indicator f
  let G : ℝ × ℝ → ℝ := g ∘ e.symm
  have hf : Continuous f := simplexExp_continuous α β (-lam)
  have hg : Integrable g := (integrable_indicator_iff hs).2
    (hf.continuousOn.integrableOn_compact hcompact)
  have hG : Integrable G (volume.prod volume) := he.integrable_comp_of_integrable hg
  let F : ℝ → ℝ := fun x => ∫ y, G (x,y)
  have hF : Integrable F := hG.integral_prod_left
  have hcoord (x y : ℝ) : e.symm (x, y) 0 = x ∧ e.symm (x, y) 1 = y := ⟨rfl, rfl⟩
  have hmem (x y : ℝ) : e.symm (x, y) ∈ triangle ↔ 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 := by
    change (0 ≤ e.symm (x, y) 0 ∧ 0 ≤ e.symm (x, y) 1 ∧
        e.symm (x,y) 0 + e.symm (x,y) 1 ≤ 1) ↔ _
    rw [(hcoord x y).1, (hcoord x y).2]
  have hsupport : (Icc (0 : ℝ) 1).indicator F = F := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      dsimp only [F]
      have hz (y : ℝ) : G (x,y) = 0 := by
        apply indicator_of_notMem
        intro h
        obtain ⟨hx0, hy0, hxy⟩ := (hmem x y).1 h
        exact hx ⟨hx0, by linarith⟩
      simp only [hz, integral_zero]
  let C := Real.exp (|α| + |β|)
  have hbound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      F x ≤ C * (2 / (1 + lam)) := by
    let R := 1 - x
    have hR : 0 ≤ R := sub_nonneg.mpr hx.2
    have hR' : R ≤ 1 := sub_le_self _ hx.1
    have hslice (y : ℝ) : G (x,y) = (Icc 0 R).indicator (fun y => f (e.symm (x,y))) y := by
      have hiff : e.symm (x,y) ∈ triangle ↔ y ∈ Icc 0 R := by
        rw [hmem]
        simp only [hx.1, true_and, mem_Icc, R]
        constructor
        · intro h
          exact ⟨h.1, by linarith [h.2]⟩
        · intro h
          exact ⟨h.1, by linarith [h.2]⟩
      simp only [G, g, Function.comp_apply, Set.indicator, hiff]
    have hf_x : Continuous (fun y => f (e.symm (x,y))) := by
      simp only [f, simplexExp, (hcoord _ _).1, (hcoord _ _).2]
      fun_prop
    have hs_x : Continuous (fun y : ℝ => C * Real.exp ((y - R) * lam)) := by fun_prop
    dsimp only [F]
    simp_rw [hslice]
    rw [integral_indicator measurableSet_Icc]
    calc
      _ ≤ ∫ y in Icc 0 R, C * Real.exp ((y - R) * lam) := by
        apply setIntegral_mono_on (hf_x.continuousOn.integrableOn_compact isCompact_Icc)
          (hs_x.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
        intro y hy
        have hy1 : y ≤ 1 := hy.2.trans hR'
        have ha : x * α ≤ |α| :=
          (mul_le_mul_of_nonneg_left (le_abs_self α) hx.1).trans
            (by simpa using mul_le_mul_of_nonneg_right hx.2 (abs_nonneg α))
        have hb : y * β ≤ |β| :=
          (mul_le_mul_of_nonneg_left (le_abs_self β) hy.1).trans
            (by simpa using mul_le_mul_of_nonneg_right hy1 (abs_nonneg β))
        dsimp only [f, simplexExp, C]
        rw [(hcoord x y).1, (hcoord x y).2, ← Real.exp_add, Real.exp_le_exp]
        dsimp [R]
        linarith [show (1 - (x+y)) * (-lam) = (y - (1 - x)) * lam by ring]
      _ = C * (∫ y in Icc 0 R, Real.exp ((y - R) * lam)) := by rw [integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (slack_slice_le hR hR' hlam) (Real.exp_nonneg _)
  rw [← integral_indicator hs]
  change (∫ u, g u) ≤ _
  rw [← he.integral_comp' g]
  change (∫ z, G z ∂volume.prod volume) ≤ _
  rw [integral_prod _ hG]
  change (∫ x, F x) ≤ _
  nth_rewrite 1 [← hsupport]
  rw [integral_indicator measurableSet_Icc]
  calc
    _ ≤ ∫ _x in Icc (0 : ℝ) 1, C * (2 / (1 + lam)) := by
      exact setIntegral_mono_on hF.integrableOn
        (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
        measurableSet_Icc hbound
    _ = _ := by simp [C]

private theorem tetrahedron_weighted_bound (α β γ lam : ℝ) (hlam : 0 ≤ lam) :
    tetrahedronAverage α β γ (-lam) / 3 ≤
      Real.exp (|α| + |β| + |γ|) * (2 / (1 + lam)) := by
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)
  have he : MeasurePreserving e.symm volume volume :=
    MeasurePreserving.symm e
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))
  have hsnoc (t : ℝ) (u : Fin 2 → ℝ) : e.symm (t, u) = Fin.snoc u t := by
    change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).symm (t,u) = _
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
    change Fin.insertNth (α := fun _ : Fin 3 => ℝ) (Fin.last 2) t u = _
    exact Fin.insertNth_last' t u
  let f := tetrahedronExp α β γ (-lam)
  let g : (Fin 3 → ℝ) → ℝ := (simplexCoords 4).indicator f
  have hf : Continuous f := by
    change Continuous (fun x : Fin 3 → ℝ =>
      Real.exp (x 0 * α + x 1 * β + x 2 * γ + (1 - (x 0 + x 1 + x 2)) * (-lam)))
    fun_prop
  have hs : MeasurableSet (simplexCoords 4) := (simplexCoords_isClosed 4).measurableSet
  have hg : Integrable g volume := (integrable_indicator_iff hs).2
    (hf.continuousOn.integrableOn_compact (simplexCoords_isCompact 4))
  have hprod : Integrable (g ∘ e.symm) (volume.prod volume) :=
    he.integrable_comp_of_integrable hg
  let F (u : Fin 2 → ℝ) := ∫ t : ℝ, g (Fin.snoc u t)
  have hF : Integrable F := by
    simpa only [F, Function.comp_apply, hsnoc] using hprod.integral_prod_right
  have hsplit : (∫ x in simplexCoords 4, f x) = ∫ u, F u := by
    rw [← integral_indicator hs]
    change (∫ x, g x) = _
    rw [← he.integral_comp' g]
    change (∫ p, (g ∘ e.symm) p ∂volume.prod volume) = _
    rw [integral_prod_symm _ hprod]
    simp only [F, Function.comp_apply, hsnoc]
  have hsupport : triangle.indicator F = F := by
    funext u
    by_cases hu : u ∈ triangle
    · exact indicator_of_mem hu _
    · rw [indicator_of_notMem hu]
      dsimp only [F]
      have hz (t : ℝ) : g (Fin.snoc u t) = 0 :=
        indicator_of_notMem (fun h => hu ((snoc_mem_simplexCoords u t).1 h).1) _
      simp only [hz, integral_zero]
  let C := Real.exp (|α| + |β| + |γ|)
  have hpoint (u : Fin 2 → ℝ) (hu : u ∈ triangle) : F u ≤ C * (2 / (1 + lam)) := by
    let R := 1 - (u 0 + u 1)
    have hR : 0 ≤ R := sub_nonneg.mpr hu.2.2
    have hR' : R ≤ 1 := sub_le_self _ (add_nonneg hu.1 hu.2.1)
    have hslice (t : ℝ) : g (Fin.snoc u t) = (Icc 0 R).indicator (fun v => f (Fin.snoc u v)) t := by
      have hmem := (snoc_mem_simplexCoords u t).trans (and_iff_right hu)
      simp only [g, Set.indicator, hmem, R]
    have hv : Continuous (fun t => f (Fin.snoc u t)) := by
      simp only [f, tetrahedronExp]
      have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
      have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
      have h2 : (2 : Fin 3) = Fin.last 2 := rfl
      simp only [h0, h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
      fun_prop
    have hw : Continuous (fun t : ℝ => C * Real.exp ((t - R) * lam)) := by fun_prop
    dsimp only [F]
    simp_rw [hslice]
    rw [integral_indicator measurableSet_Icc]
    calc
      _ ≤ ∫ t in Icc 0 R, C * Real.exp ((t - R) * lam) := by
        apply setIntegral_mono_on (hv.continuousOn.integrableOn_compact isCompact_Icc)
          (hw.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
        intro t ht
        have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
        have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
        have h2 : (2 : Fin 3) = Fin.last 2 := rfl
        dsimp only [f, tetrahedronExp, C]
        simp only [h0, h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
        rw [← Real.exp_add, Real.exp_le_exp]
        have hmul {c z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) : z*c ≤ |c| :=
          (mul_le_mul_of_nonneg_left (le_abs_self c) hz).trans
            (by simpa using mul_le_mul_of_nonneg_right hz' (abs_nonneg c))
        have hx : u 0 ≤ 1 := by linarith [hu.2.1, hu.2.2]
        have hy : u 1 ≤ 1 := by linarith [hu.1, hu.2.2]
        have hslack : (1 - (u 0 + u 1 + t)) * (-lam) = (t - R) * lam := by
          dsimp [R]
          ring
        rw [hslack]
        linarith [hmul (c := α) hu.1 hx, hmul (c := β) hu.2.1 hy,
          hmul (c := γ) ht.1 (ht.2.trans hR')]
      _ = C * (∫ t in Icc 0 R, Real.exp ((t - R) * lam)) := by rw [integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (slack_slice_le hR hR' hlam) (Real.exp_nonneg _)
  have hvol : volume triangle = (2 : ℝ≥0∞)⁻¹ := by
    rw [triangle_eq_simplexCoords]
    simpa [Nat.factorial_succ] using simplex_volume 2
  rw [tetrahedronAverage_eq, hsplit, ← hsupport, integral_indicator
    triangle_isCompact.isClosed.measurableSet]
  have hmajor : (∫ u in triangle, F u) ≤ C * (2 / (1 + lam)) / 2 := by
    calc
      _ ≤ ∫ _ in triangle, C * (2 / (1 + lam)) := by
        exact setIntegral_mono_on hF.integrableOn
          (continuous_const.continuousOn.integrableOn_compact triangle_isCompact)
          triangle_isCompact.isClosed.measurableSet hpoint
      _ = _ := by rw [setIntegral_const, measureReal_def, hvol]; norm_num; ring
  change 6 * (∫ u in triangle, F u) / 3 ≤ C * (2 / (1 + lam))
  linarith

/-- The normalized tetrahedral average approaches its triangular endpoint with
error bounded uniformly over nonnegative values of the endpoint parameter. -/
theorem tetrahedronAverage_endpoint_rate (α β γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 ≤ lam →
      |lam * tetrahedronAverage α β γ (-lam) / 3 -
        2 * (∫ u in triangle, simplexExp α β γ u)| ≤ C / (1 + lam) := by
  let M := Real.exp (|α| + |β|)
  let N := Real.exp (|α| + |β| + |γ|)
  refine ⟨4 * M + 2 * |γ| * N, by positivity, ?_⟩
  intro lam hlam
  have hrec := tetrahedronAverage_mul_sub α β γ (-lam)
  let A := ∫ u in triangle, simplexExp α β (-lam) u
  let T := tetrahedronAverage α β γ (-lam)
  have hA : 0 ≤ A := integral_nonneg fun _ => Real.exp_nonneg _
  have hT : 0 ≤ T := by
    dsimp only [T]
    rw [tetrahedronAverage_eq]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => Real.exp_nonneg _)
  have heq : lam * T / 3 - 2 * (∫ u in triangle, simplexExp α β γ u) =
      -(2 * A) - γ * (T/3) := by
    change (γ - -lam) * T / 3 =
      2 * (∫ u in triangle, simplexExp α β γ u) - 2 * A at hrec
    linear_combination hrec
  rw [heq, sub_eq_add_neg]
  calc
    _ ≤ |-(2*A)| + |-(γ*(T/3))| := abs_add_le _ _
    _ = 2 * A + |γ| * (T/3) := by
      rw [abs_neg, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2*A), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ T/3)]
    _ ≤ 2 * (M * (2 / (1 + lam))) + |γ| * (N * (2 / (1 + lam))) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (triangle_weighted_bound α β lam hlam) (by norm_num))
        (mul_le_mul_of_nonneg_left (tetrahedron_weighted_bound α β γ lam hlam) (abs_nonneg _))
    _ = _ := by ring

end D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexEndpointRate
