/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapWeakGap/Gap
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Regularized fixed-cap Hessians for the two gap terms. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial PureAnchorCurvatureLimit WeightedCappedLimit

open Filter

private theorem singular_line {J : ℝ → ℝ} {g b : ℝ} (hg : g ≠ 0) (hJ : ContDiffAt ℝ 2 J 0) :
    g^3 * iteratedDeriv 2 (fun r : ℝ => J r / (2*(g+r*b))) 0 =
      g^2/2 * iteratedDeriv 2 J 0 - g*b * deriv J 0 + b^2*J 0 := by
  let L : ℝ → ℝ := fun r => 2*(g+r*b)
  have hL : ContDiffAt ℝ 2 L 0 := by dsimp [L]; fun_prop
  have hL0 : L 0 ≠ 0 := by simpa [L] using mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hg
  let F : ℝ → ℝ := J/L
  have hF : ContDiffAt ℝ 2 F 0 := hJ.div hL hL0
  have hFact : (fun x => F x * L x) =ᶠ[nhds 0] J :=
    (hL.continuousAt.eventually_ne hL0).mono (fun x hx => div_mul_cancel₀ _ hx)
  have h1 (r : ℝ) : HasDerivAt L (2*b) r := by
    convert (((hasDerivAt_id r).mul_const b).const_add g).const_mul 2 using 1 <;> simp [L]
  have h2 : iteratedDeriv 2 L 0 = 0 := by
    rw [show (2 : ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    simp [show deriv L = fun _ => 2*b from funext fun x => (h1 x).deriv]
  have hEq := hFact.iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_mul hF hL] at hEq
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, h2, (h1 0).deriv] at hEq
  have hJ' : HasDerivAt J (deriv J 0) 0 := (hJ.differentiableAt (by norm_num : (2:WithTop ℕ∞) ≠ 0)).hasDerivAt
  have hF' : deriv F 0 = (deriv J 0 * L 0 - J 0 * (2*b))/(L 0)^2 :=
    (hJ'.div (h1 0) hL0).deriv
  rw [hF'] at hEq
  change g^3 * iteratedDeriv 2 F 0 = _
  simp only [L, zero_mul, add_zero] at hEq
  field_simp [hg] at hEq ⊢
  linear_combination hEq

open Set Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

private noncomputable def halfGap (z : ℝ × ℝ) := (z.2-z.1)/2

private noncomputable def regularizedHessian
    (R : (ℝ × ℝ) → ℝ) (z d : ℝ × ℝ) : ℝ :=
  (halfGap z)^2/2 * (iteratedFDeriv ℝ 2 R z (fun _ => d)) -
    halfGap z * halfGap d * (fderiv ℝ R z d) + (halfGap d)^2 * R z

private theorem regularizedHessian_continuous {R : (ℝ × ℝ) → ℝ} {z d : ℝ × ℝ}
    (hR : ContDiffAt ℝ 2 R z) :
    ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => regularizedHessian R p.1 p.2) (z,d) := by
  have hDeriv1 := (hR.continuousAt_fderiv (by norm_num)).comp_of_eq
    (continuous_fst.continuousAt (x := (z,d))) rfl
  have hDeriv2 := (hR.continuousAt_iteratedFDeriv (k := 2) le_rfl).comp_of_eq
    (continuous_fst.continuousAt (x := (z,d))) rfl
  have hAt1 := hDeriv1.clm_apply (continuous_snd.continuousAt (x := (z,d)))
  have hAt2 := hDeriv2.eval
    (show ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => fun _ : Fin 2 => p.2) (z,d) by fun_prop)
  unfold regularizedHessian halfGap
  fun_prop

private theorem gap_hessian_has_regularization {R : (ℝ × ℝ) → ℝ}
    {domain : Set (ℝ × ℝ)} (hOpen : IsOpen domain) (hR : ContDiffOn ℝ 2 R domain)
    {z d : ℝ × ℝ} (hz : z ∈ domain) (hg : halfGap z ≠ 0) :
    (halfGap z)^3*lineHessian (fun p => R p / (p.2-p.1)) z d =
      regularizedHessian R z d := by
  let J := fun r : ℝ => R (r • d+z)
  have hAt := (hR z hz).contDiffAt (hOpen.mem_nhds hz)
  have hLine : HasDerivAt (fun r : ℝ => r • d+z) d 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).add_const z
  have hJ : ContDiffAt ℝ 2 J 0 := by
    let affine := fun r : ℝ => r • d+z
    have hAffine : ContDiffAt ℝ 2 affine 0 := by dsimp [affine]; fun_prop
    have hAt' : ContDiffAt ℝ 2 R (affine 0) := by simpa [affine] using hAt
    exact hAt'.comp 0 hAffine
  have hJ0 : J 0 = R z := by simp [J]
  have hJ1 : deriv J 0 = fderiv ℝ R z d := by
    have ht : HasFDerivAt R (fderiv ℝ R z) ((fun r : ℝ => r • d+z) 0) := by
      simpa using (hAt.differentiableAt (by norm_num)).hasFDerivAt
    exact (ht.comp_hasDerivAt 0 hLine).deriv
  have hJ2 : iteratedDeriv 2 J 0 = iteratedFDeriv ℝ 2 R z (fun _ => d) :=
    line_second_eq_second_frechet hOpen hR hz d
  have hLineCost : (fun r : ℝ => R (r • d+z) / ((r • d+z).2-(r • d+z).1)) =
      fun r => J r/(2*(halfGap z+r*halfGap d)) := by
    funext r
    congr 1
    simp [halfGap,smul_eq_mul]
    ring
  unfold lineHessian regularizedHessian
  rw [hLineCost, singular_line hg hJ, hJ0, hJ1, hJ2]

private theorem regularized_at_repeated_depth {R : (ℝ × ℝ) → ℝ} (m : ℝ) (d : ℝ × ℝ) :
    regularizedHessian R (m,m) d = (halfGap d)^2 * R (m,m) := by
  simp [regularizedHessian,halfGap]


open private anchorCompactDirections_compact anchorCompactDirections
  from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
open private tendsto_readout_of_compact_level
  from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit

private noncomputable def innerResidue (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  ((1-c*z.2)^2+3)/(z.1^2*(2-c*z.1)*(2-c*z.1-c*z.2))

private noncomputable def outerResidue (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  ((1-c*z.1)^2+3)/(z.2^2*(2-c*z.2)*(2-c*z.1-c*z.2))

private theorem inner_split (c : ℝ) (z : ℝ × ℝ) :
    normalizeCost 0 1 0 c z = innerResidue c z / (z.2-z.1) := by
  simp [normalizeCost, innerResidue, div_div, mul_left_comm, mul_comm, mul_assoc]

private theorem outer_split (c : ℝ) (z : ℝ × ℝ) :
    normalizeCost 0 0 1 c z = outerResidue c z / (z.2-z.1) := by
  simp [normalizeCost, outerResidue, div_div, mul_left_comm, mul_comm, mul_assoc]

private def gapDomain (c : ℝ) : Set (ℝ × ℝ) := { z |
  0 < z.1 ∧ 0 < z.2 ∧ 0 < 2-c*z.1 ∧ 0 < 2-c*z.2 ∧ 0 < 2-c*z.1-c*z.2 }

private theorem gap_domain_open (c : ℝ) : IsOpen (gapDomain c) := by
  change IsOpen (({z : ℝ × ℝ | 0 < z.1}) ∩ (({z | 0 < z.2}) ∩
    (({z | 0 < 2-c*z.1}) ∩ (({z | 0 < 2-c*z.2}) ∩ ({z | 0 < 2-c*z.1-c*z.2})))))
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter
        ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop)))))

private theorem residues_smooth (c : ℝ) :
    ContDiffOn ℝ 2 (innerResidue c) (gapDomain c) ∧ ContDiffOn ℝ 2 (outerResidue c) (gapDomain c) := by
  constructor <;> intro z hz <;> apply ContDiffAt.contDiffWithinAt
  · obtain ⟨hU,hV,hCU,hCV,hS⟩ := hz
    unfold innerResidue
    fun_prop (disch := positivity)
  · obtain ⟨hU,hV,hCU,hCV,hS⟩ := hz
    unfold outerResidue
    fun_prop (disch := positivity)

private theorem capped_mem_gap_domain {z : ℝ × ℝ} {c : ℝ} (hc : c ∈ Ioo 0 1)
    (hu : 0 < z.1) (huv : z.1 ≤ z.2) (hv : z.2 ≤ 1) :
    z ∈ gapDomain c := by
  have hcu := mul_le_of_le_one_right hc.1.le (huv.trans hv)
  have hcv := mul_le_of_le_one_right hc.1.le hv
  exact ⟨hu,hu.trans_le huv,by linarith [hc.2],by linarith [hc.2],by linarith [hc.2]⟩

noncomputable def leadingGap (c m : ℝ) : ℝ :=
  ((c*m)^2-2*c*m+4)/(4*m^2*(2-c*m)*(1-c*m))

private theorem residues_at_collision {c m : ℝ} (hm : 0 < m) (hx : c*m < 1) :
    innerResidue c (m,m)/2 = leadingGap c m ∧ outerResidue c (m,m)/2 = leadingGap c m := by
  have hX : 2-c*m ≠ 0 := by linarith
  have hY : 2-c*m-c*m ≠ 0 := by linarith
  constructor <;> simp only [innerResidue, outerResidue, leadingGap] <;>
    field_simp [hm.ne', hX, hY, (sub_pos.mpr hx).ne'] <;> ring

private theorem halfGap_sq_of_anti {d : ℝ × ℝ} (hd : euclideanSquare d = 1) (h : d.1+d.2=0) :
    (halfGap d)^2 = 1/2 := by
  unfold halfGap euclideanSquare at *
  nlinarith only [hd, congrArg (fun x : ℝ => x^2) h]

private theorem fixed_cap_regularized_gap_limits {ι : Type*} {l : Filter ι}
    {c m δ : ℝ} (hc : c ∈ Ioo 0 1) (hm : m ∈ Ioc 0 1) (hδ : 0 < δ)
    {p : ι → (ℝ × ℝ) × (ℝ × ℝ)}
    (hK : ∀ᶠ i in l, p i ∈ anchorCompactDirections δ)
    (hSeparated : ∀ᶠ i in l, (p i).1.1 < (p i).1.2)
    (hLoc : Tendsto (fun i => ((p i).1,(p i).2.1+(p i).2.2)) l (𝓝 ((m,m),0))) :
    Tendsto (fun i => (halfGap (p i).1)^3*lineHessian (normalizeCost 0 1 0 c) (p i).1 (p i).2)
      l (𝓝 (leadingGap c m)) ∧
    Tendsto (fun i => (halfGap (p i).1)^3*lineHessian (normalizeCost 0 0 1 c) (p i).1 (p i).2)
      l (𝓝 (leadingGap c m)) := by
  let f := fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
    (w.1.1-m)^2+(w.1.2-m)^2+(w.2.1+w.2.2)^2
  have hContinuous : Continuous f := by dsimp [f]; fun_prop
  have hFilter : Tendsto (fun i => f (p i)) l (𝓝 0) := by
    let F := fun w : (ℝ × ℝ) × ℝ => (w.1.1-m)^2+(w.1.2-m)^2+w.2^2
    have hF : Continuous F := by dsimp [F]; fun_prop
    simpa [f,F,Function.comp_def] using hF.continuousAt.tendsto.comp hLoc
  have hcm : c*m < 1 := (mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2
  obtain ⟨hi,ho⟩ := residues_at_collision hm.1 hcm
  have hGeneric {R : (ℝ × ℝ) → ℝ} (hR : ContDiffOn ℝ 2 R (gapDomain c))
      (hValue : R (m,m)/2 = leadingGap c m) :
      Tendsto (fun i => regularizedHessian R (p i).1 (p i).2) l (𝓝 (leadingGap c m)) := by
    have hRegular : ContinuousOn
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) => regularizedHessian R w.1 w.2)
        (anchorCompactDirections δ) := by
      rintro ⟨z,d⟩ ⟨hu,huv,hv,hd⟩
      have hz := capped_mem_gap_domain hc (hδ.trans_le hu) huv hv
      exact (regularizedHessian_continuous ((hR z hz).contDiffAt ((gap_domain_open c).mem_nhds hz))).continuousWithinAt
    apply tendsto_readout_of_compact_level (g := fun w => regularizedHessian R w.1 w.2)
      (anchorCompactDirections_compact hδ) hK hContinuous.continuousOn hRegular hFilter
    rintro ⟨z,d⟩ ⟨hu,huv,hv,hd⟩ hZero
    dsimp [f] at hZero
    have hU : z.1=m := by nlinarith only [hZero, sq_nonneg (z.1-m), sq_nonneg (z.2-m), sq_nonneg (d.1+d.2)]
    have hV : z.2=m := by nlinarith only [hZero, sq_nonneg (z.1-m), sq_nonneg (z.2-m), sq_nonneg (d.1+d.2)]
    have hDir : d.1+d.2=0 := by nlinarith only [hZero, sq_nonneg (z.1-m), sq_nonneg (z.2-m), sq_nonneg (d.1+d.2)]
    rw [show z=(m,m) from Prod.ext hU hV, regularized_at_repeated_depth, halfGap_sq_of_anti hd hDir]
    rw [← hValue]
    ring
  have hLine {R : (ℝ × ℝ) → ℝ} (hR : ContDiffOn ℝ 2 R (gapDomain c)) :
      (fun i => (halfGap (p i).1)^3 * lineHessian (fun z => R z / (z.2-z.1)) (p i).1 (p i).2)
        =ᶠ[l] (fun i => regularizedHessian R (p i).1 (p i).2) := by
    filter_upwards [hK,hSeparated] with i hi hSep
    obtain ⟨hu,huv,hv,_⟩ := hi
    have hz := capped_mem_gap_domain hc (hδ.trans_le hu) huv hv
    exact gap_hessian_has_regularization (gap_domain_open c) hR hz
      (div_ne_zero (sub_ne_zero.mpr hSep.ne') (by norm_num))
  have hInner : normalizeCost 0 1 0 c = fun z => innerResidue c z/(z.2-z.1) :=
    funext (inner_split c)
  have hOuter : normalizeCost 0 0 1 c = fun z => outerResidue c z/(z.2-z.1) :=
    funext (outer_split c)
  rw [hInner,hOuter]
  exact ⟨(hGeneric (residues_smooth c).1 hi).congr' (hLine (residues_smooth c).1).symm,
    (hGeneric (residues_smooth c).2 ho).congr' (hLine (residues_smooth c).2).symm⟩


private theorem fixed_cap_regularized_gap_mixtures {ι : Type*} {l : Filter ι}
    {c m δ : ℝ} (hc : c ∈ Ioo 0 1) (hm : m ∈ Ioc 0 1) (hδ : 0 < δ)
    {p : ι → (ℝ × ℝ) × (ℝ × ℝ)}
    (hK : ∀ᶠ i in l, p i ∈ anchorCompactDirections δ)
    (hSeparated : ∀ᶠ i in l, (p i).1.1 < (p i).1.2)
    (hLoc : Tendsto (fun i => ((p i).1,(p i).2.1+(p i).2.2)) l (𝓝 ((m,m),0)))
    (share : ι → ℝ) (hShare : ∀ᶠ i in l, share i ∈ Icc 0 1) :
    Tendsto (fun i => (halfGap (p i).1)^3*
      (share i*lineHessian (normalizeCost 0 1 0 c) (p i).1 (p i).2 +
        (1-share i)*lineHessian (normalizeCost 0 0 1 c) (p i).1 (p i).2))
      l (𝓝 (leadingGap c m)) := by
  obtain ⟨hI,hO⟩ := fixed_cap_regularized_gap_limits hc hm hδ hK hSeparated hLoc
  let I := fun i => (halfGap (p i).1)^3*lineHessian (normalizeCost 0 1 0 c) (p i).1 (p i).2
  let O := fun i => (halfGap (p i).1)^3*lineHessian (normalizeCost 0 0 1 c) (p i).1 (p i).2
  have hLower : Tendsto (fun i => min (I i) (O i)) l (𝓝 (leadingGap c m)) := by
    simpa using hI.min hO
  have hUpper : Tendsto (fun i => max (I i) (O i)) l (𝓝 (leadingGap c m)) := by
    simpa using hI.max hO
  have hBlend (a b s : ℝ) : s*a+(1-s)*b = b+s*(a-b) := by ring
  have hId (i : ι) :
      (halfGap (p i).1)^3 *
        (share i*lineHessian (normalizeCost 0 1 0 c) (p i).1 (p i).2 +
          (1-share i)*lineHessian (normalizeCost 0 0 1 c) (p i).1 (p i).2) =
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

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
