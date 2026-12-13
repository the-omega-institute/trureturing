/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/Gap
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Joint regularization of the inner and outer gap Hessians. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Gap
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap
open private anchorCompactDirections anchorCompactDirections_compact from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
open private tendsto_readout_of_compact_level from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (outerResidue outer_split gapDomain residues_at_collision)
open private singular_line innerResidue inner_split halfGap_sq_of_anti from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Gap

private noncomputable def capRegularizedHessian
    (R : ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × (ℝ × ℝ)) (d : ℝ × ℝ) : ℝ :=
  (halfGap p.2)^2/2 * (iteratedFDeriv ℝ 2 R p (fun _ => (0, d))) -
    halfGap p.2 * halfGap d * (fderiv ℝ R p (0, d)) + (halfGap d)^2 * R p

private theorem capRegularizedHessian_continuous {R : ℝ × (ℝ × ℝ) → ℝ} {p : ℝ × (ℝ × ℝ)} {d : ℝ × ℝ}
    (hR : ContDiffAt ℝ 2 R p) :
    ContinuousAt (fun w : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
      capRegularizedHessian R w.1 w.2) (p,d) := by
  have hDeriv1 := (hR.continuousAt_fderiv (by norm_num)).comp_of_eq
    (continuous_fst.continuousAt (x := (p,d))) rfl
  have hDeriv2 := (hR.continuousAt_iteratedFDeriv (k := 2) le_rfl).comp_of_eq
    (continuous_fst.continuousAt (x := (p,d))) rfl
  have hAt1 := hDeriv1.clm_apply (show ContinuousAt
    (fun w : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => ((0 : ℝ), w.2)) (p,d) by fun_prop)
  have hAt2 := hDeriv2.eval
    (show ContinuousAt (fun w : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
      fun _ : Fin 2 => ((0 : ℝ), w.2)) (p,d) by fun_prop)
  unfold capRegularizedHessian halfGap
  fun_prop

private theorem cap_regularization_eq {R : ℝ × (ℝ × ℝ) → ℝ} {s : Set (ℝ × (ℝ × ℝ))}
    (hs : IsOpen s) (hR : ContDiffOn ℝ 2 R s) {c : ℝ} {z d : ℝ × ℝ}
    (hz : (c,z) ∈ s) (hg : halfGap z ≠ 0) :
    (halfGap z)^3 * lineHessian (fun w => R (c,w) / (w.2-w.1)) z d =
      capRegularizedHessian R (c,z) d := by
  let J := fun r : ℝ => R (r • ((0 : ℝ), d)+(c,z))
  have hAt := (hR (c,z) hz).contDiffAt (hs.mem_nhds hz)
  have hLine : HasDerivAt (fun r : ℝ => r • ((0 : ℝ), d)+(c,z)) ((0 : ℝ),d) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ((0 : ℝ),d)).add_const (c,z)
  have hJ : ContDiffAt ℝ 2 J 0 := by
    let affine := fun r : ℝ => r • ((0 : ℝ),d)+(c,z)
    have hAffine : ContDiffAt ℝ 2 affine 0 := by dsimp [affine]; fun_prop
    have hAt' : ContDiffAt ℝ 2 R (affine 0) := by simpa [affine] using hAt
    exact hAt'.comp 0 hAffine
  have hJ0 : J 0 = R (c,z) := by simp [J]
  have hJ1 : deriv J 0 = fderiv ℝ R (c,z) (0,d) := by
    have ht : HasFDerivAt R (fderiv ℝ R (c,z))
        ((fun r : ℝ => r • ((0 : ℝ),d)+(c,z)) 0) := by
      simpa using (hAt.differentiableAt (by norm_num)).hasFDerivAt
    exact (ht.comp_hasDerivAt 0 hLine).deriv
  have hJ2 : iteratedDeriv 2 J 0 = iteratedFDeriv ℝ 2 R (c,z) (fun _ => (0,d)) :=
    line_second_eq_second_frechet hs hR hz (0,d)
  have hLineCost : (fun r : ℝ =>
      R (c, r • d+z) / ((r • d+z).2-(r • d+z).1)) =
      fun r => J r/(2*(halfGap z+r*halfGap d)) := by
    funext r
    congr 1
    · simp [J, Prod.smul_mk, Prod.mk_add_mk]
    · simp [halfGap,smul_eq_mul]
      ring
  unfold lineHessian capRegularizedHessian
  rw [hLineCost, singular_line hg hJ, hJ0, hJ1, hJ2]

private theorem moving_cap_regularized_gap_limits {ι : Type*} {l : Filter ι} {rho : ℝ}
    (hRho : rho ∈ Ioo 0 1) {cap : ι → ℝ} (hCap : Tendsto cap l (𝓝 rho))
    {p : ι → (ℝ × ℝ) × (ℝ × ℝ)} (hp : ∀ᶠ i in l, p i ∈ cappedUnitDirections)
    (hLoc : Tendsto (fun i => ((p i).1,(p i).2.1+(p i).2.2)) l (𝓝 (((1 : ℝ),1),0))) :
    Tendsto (fun i => (halfGap (p i).1)^3*lineHessian (normalizeCost 0 1 0 (cap i)) (p i).1 (p i).2)
      l (𝓝 (leadingGap rho 1)) ∧
    Tendsto (fun i => (halfGap (p i).1)^3*lineHessian (normalizeCost 0 0 1 (cap i)) (p i).1 (p i).2)
      l (𝓝 (leadingGap rho 1)) := by
  let upper := (rho+1)/2
  have hUp : rho < upper := by dsimp [upper]; linarith [hRho.2]
  have hUpOne : upper < 1 := by dsimp [upper]; linarith [hRho.2]
  let K := Icc 0 upper ×ˢ anchorCompactDirections (1/2)
  let x (i : ι) := (cap i,p i)
  have hComp : IsCompact K := isCompact_Icc.prod (anchorCompactDirections_compact (by norm_num))
  have hX : ∀ᶠ i in l, x i ∈ K := by
    have hU := hLoc.fst_nhds.fst_nhds
    filter_upwards [hp,hCap.eventually (Ioo_mem_nhds hRho.1 hUp),
      hU.eventually (Ioi_mem_nhds (by norm_num : (1/2 : ℝ) < 1))] with i hi hc hu
    exact ⟨⟨hc.1.le,hc.2.le⟩, ⟨hu.le,hi.1.2.1.le,hi.1.2.2,hi.2⟩⟩
  let U : Set (ℝ × (ℝ × ℝ)) := {a | a.2 ∈ gapDomain a.1}
  have hU : IsOpen U := by
    change IsOpen (({a : ℝ × (ℝ × ℝ) | 0 < a.2.1}) ∩
      (({a | 0 < a.2.2}) ∩ (({a | 0 < 2-a.1*a.2.1}) ∩
        (({a | 0 < 2-a.1*a.2.2}) ∩ {a | 0 < 2-a.1*a.2.1-a.1*a.2.2}))))
    exact (isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter
        ((isOpen_lt continuous_const (by fun_prop)).inter
          ((isOpen_lt continuous_const (by fun_prop)).inter
            (isOpen_lt continuous_const (by fun_prop)))))
  have hKmem {a : ℝ × ((ℝ × ℝ) × (ℝ × ℝ))} (ha : a ∈ K) : (a.1,a.2.1) ∈ U := by
    obtain ⟨hc,hu,huv,hv,_hd⟩ := ha
    have hcu := mul_le_of_le_one_right hc.1 (huv.trans hv)
    have hcv := mul_le_of_le_one_right hc.1 hv
    have hc1 := hc.2.trans_lt hUpOne
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  let readout (a : ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ :=
    (a.1-rho)^2+(a.2.1.1-1)^2+(a.2.1.2-1)^2+(a.2.2.1+a.2.2.2)^2
  have hReadout : Continuous readout := by dsimp [readout]; fun_prop
  have hNear : Tendsto (fun i => readout (x i)) l (𝓝 0) := by
    let f (a : ℝ × ((ℝ × ℝ) × ℝ)) : ℝ :=
      (a.1-rho)^2+(a.2.1.1-1)^2+(a.2.1.2-1)^2+a.2.2^2
    have hf : Continuous f := by dsimp [f]; fun_prop
    simpa [readout,x,f,Function.comp_def] using hf.continuousAt.tendsto.comp (hCap.prodMk_nhds hLoc)
  have hc1 : rho * 1 < 1 := by simpa using hRho.2
  obtain ⟨hi,ho⟩ := residues_at_collision zero_lt_one hc1
  have hGeneric {R : ℝ × (ℝ × ℝ) → ℝ} (hR : ContDiffOn ℝ 2 R U)
      (hValue : R (rho,(1,1))/2 = leadingGap rho 1) :
      Tendsto (fun i => (halfGap (p i).1)^3 *
        lineHessian (fun z => R (cap i,z)/(z.2-z.1)) (p i).1 (p i).2)
        l (𝓝 (leadingGap rho 1)) := by
    let H (a : ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) := capRegularizedHessian R (a.1,a.2.1) a.2.2
    have hH : ContinuousOn H K := by
      intro a ha
      have hr := capRegularizedHessian_continuous (d := a.2.2)
        ((hR (a.1,a.2.1) (hKmem ha)).contDiffAt (hU.mem_nhds (hKmem ha)))
      exact (hr.comp_of_eq (show ContinuousAt
        (fun b : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => ((b.1,b.2.1),b.2.2)) a by fun_prop) rfl).continuousWithinAt
    have hReg : Tendsto (fun i => H (x i)) l (𝓝 (leadingGap rho 1)) := by
      apply tendsto_readout_of_compact_level hComp hX hReadout.continuousOn hH hNear
      rintro ⟨c,z,d⟩ ⟨_hc,_hu,_huv,_hv,hd⟩ he
      change (c-rho)^2+(z.1-1)^2+(z.2-1)^2+(d.1+d.2)^2 = 0 at he
      have hc : c = rho := by
        nlinarith only [he,sq_nonneg (z.1-1),sq_nonneg (z.2-1),sq_nonneg (d.1+d.2)]
      have hz1 : z.1 = 1 := by
        nlinarith only [he,sq_nonneg (c-rho),sq_nonneg (z.2-1),sq_nonneg (d.1+d.2)]
      have hz2 : z.2 = 1 := by
        nlinarith only [he,sq_nonneg (c-rho),sq_nonneg (z.1-1),sq_nonneg (d.1+d.2)]
      have hDir : d.1+d.2 = 0 := by
        nlinarith only [he,sq_nonneg (c-rho),sq_nonneg (z.1-1),sq_nonneg (z.2-1)]
      have hz : z = (1,1) := Prod.ext hz1 hz2
      simp [H,capRegularizedHessian,hc,hz,show halfGap (1,1) = 0 by norm_num [halfGap],
        halfGap_sq_of_anti hd hDir,← hValue]
      ring
    refine hReg.congr' ?_
    filter_upwards [hp,hX] with i hi' hk
    exact (cap_regularization_eq hU hR (hKmem hk)
      (div_ne_zero (sub_ne_zero.mpr hi'.1.2.1.ne') (by norm_num))).symm
  have hI : ContDiffOn ℝ 2 (fun a : ℝ × (ℝ × ℝ) => innerResidue a.1 a.2) U := by
    intro a ha
    apply ContDiffAt.contDiffWithinAt
    obtain ⟨h1,h2,h3,h4,h5⟩ : a.2 ∈ gapDomain a.1 := ha
    unfold innerResidue
    fun_prop (disch := positivity)
  have hO : ContDiffOn ℝ 2 (fun a : ℝ × (ℝ × ℝ) => outerResidue a.1 a.2) U := by
    intro a ha
    apply ContDiffAt.contDiffWithinAt
    obtain ⟨h1,h2,h3,h4,h5⟩ : a.2 ∈ gapDomain a.1 := ha
    unfold outerResidue
    fun_prop (disch := positivity)
  constructor
  · simpa only [show ∀ c, normalizeCost 0 1 0 c = fun z => innerResidue c z/(z.2-z.1) from
      fun c => funext (inner_split c)] using hGeneric hI hi
  · simpa only [show ∀ c, normalizeCost 0 0 1 c = fun z => outerResidue c z/(z.2-z.1) from
      fun c => funext (outer_split c)] using hGeneric hO ho

theorem moving_cap_regularized_gap_mixtures {ι : Type*} {l : Filter ι}
    {rho : ℝ} (hRho : rho ∈ Ioo 0 1) {cap : ι → ℝ} (hCap : Tendsto cap l (𝓝 rho))
    {p : ι → (ℝ × ℝ) × (ℝ × ℝ)} (hp : ∀ᶠ i in l, p i ∈ cappedUnitDirections)
    (hLoc : Tendsto (fun i => ((p i).1,(p i).2.1+(p i).2.2)) l (𝓝 (((1 : ℝ),1),0)))
    (share : ι → ℝ) (hShare : ∀ᶠ i in l, share i ∈ Icc 0 1) :
    Tendsto (fun i => (halfGap (p i).1)^3*
      (share i*lineHessian (normalizeCost 0 1 0 (cap i)) (p i).1 (p i).2 +
        (1-share i)*lineHessian (normalizeCost 0 0 1 (cap i)) (p i).1 (p i).2))
      l (𝓝 (leadingGap rho 1)) := by
  obtain ⟨hI,hO⟩ := moving_cap_regularized_gap_limits hRho hCap hp hLoc
  let I := fun i => (halfGap (p i).1)^3*lineHessian (normalizeCost 0 1 0 (cap i)) (p i).1 (p i).2
  let O := fun i => (halfGap (p i).1)^3*lineHessian (normalizeCost 0 0 1 (cap i)) (p i).1 (p i).2
  have hLower : Tendsto (fun i => min (I i) (O i)) l (𝓝 (leadingGap rho 1)) := by
    simpa using hI.min hO
  have hUpper : Tendsto (fun i => max (I i) (O i)) l (𝓝 (leadingGap rho 1)) := by
    simpa using hI.max hO
  have hId (i : ι) :
      (halfGap (p i).1)^3 *
        (share i*lineHessian (normalizeCost 0 1 0 (cap i)) (p i).1 (p i).2 +
          (1-share i)*lineHessian (normalizeCost 0 0 1 (cap i)) (p i).1 (p i).2) =
      share i*I i+(1-share i)*O i := by dsimp [I,O]; ring
  simp_rw [hId]
  refine hLower.squeeze' hUpper ?_ ?_
  · filter_upwards [hShare] with i hs
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (I i) (O i)) hs.1
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (I i) (O i)) (sub_nonneg.mpr hs.2)
    nlinarith only [h1,h2]
  · filter_upwards [hShare] with i hs
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (I i) (O i)) hs.1
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (I i) (O i)) (sub_nonneg.mpr hs.2)
    nlinarith only [h1,h2]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
