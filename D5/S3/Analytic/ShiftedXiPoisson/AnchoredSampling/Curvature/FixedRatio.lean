/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedRatio
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedRatio
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The factored radical profile equals the fixed-ratio second derivative times the square of the ratio separation. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleAnalytic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison

open Set Filter
open scoped Topology ContDiff

private theorem ratio_gap_second_deriv {u v d p : ℝ → ℝ} {t w q : ℝ}
    (hu : ∀ᶠ x in 𝓝 t, HasDerivAt u (v x) x)
    (hd : ∀ᶠ x in 𝓝 t, HasDerivAt d (p x) x)
    (hv : HasDerivAt v w t) (hp : HasDerivAt p q t)
    (d0 : d t ≠ 0) :
    deriv (deriv (fun x => u x / d x ^ 2)) t =
      w / d t ^ 2 - 4 * v t * p t / d t ^ 3 +
        6 * u t * p t ^ 2 / d t ^ 4 - 2 * u t * q / d t ^ 3 := by
  have hu0 := hu.self_of_nhds
  have hd0 := hd.self_of_nhds
  have hdPos : ∀ᶠ x in 𝓝 t, d x ≠ 0 :=
    hd0.continuousAt (isOpen_ne.mem_nhds d0)
  have he : deriv (fun x => u x / d x ^ 2) =ᶠ[𝓝 t]
      fun x => v x / d x ^ 2 - 2 * u x * p x / d x ^ 3 := by
    filter_upwards [hu,hd,hdPos] with x hux hdx hx
    change deriv (u / d ^ 2) x = _
    rw [(hux.div (hdx.pow 2) (pow_ne_zero _ hx)).deriv]
    simp only [Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
    field_simp [hx]
  rw [he.deriv_eq]
  have h1 := hv.div (hd0.pow 2) (pow_ne_zero _ d0)
  have h2 := (((hu0.const_mul 2).mul hp).div (hd0.pow 3) (pow_ne_zero _ d0))
  have h12 := (h1.fun_sub h2).deriv
  change deriv (fun x => v x / d x ^ 2 - 2 * u x * p x / d x ^ 3) t = _ at h12
  rw [h12]
  simp only [Pi.pow_apply, Pi.mul_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  field_simp [d0]
  ring

open scoped ContDiff

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.StationaryCost

noncomputable section

private def scalePartial (C : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  fderiv ℝ C z (1, 0)

private def ratioPartial (C : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  fderiv ℝ C z (0, 1)

private theorem along {C : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {t v : ℝ}
    (hC : DifferentiableAt ℝ C (t, a t)) (ha : HasDerivAt a v t) :
    HasDerivAt (fun u => C (u, a u))
      (scalePartial C (t, a t) + ratioPartial C (t, a t) * v) t := by
  have hpair : (1,v) = ((1,0) : ℝ × ℝ) + v • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  have h := hC.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk ha)
  rw [hpair, map_add, map_smul] at h
  simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_comm v, scalePartial, ratioPartial] using h

private theorem fixed {C : ℝ × ℝ → ℝ} {t r : ℝ}
    (hC : DifferentiableAt ℝ C (t, r)) :
    HasDerivAt (fun u => C (u, r)) (scalePartial C (t, r)) t := by
  exact hC.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))

private theorem radial {C : ℝ × ℝ → ℝ} {t r : ℝ}
    (hC : DifferentiableAt ℝ C (t, r)) :
    HasDerivAt (fun u => C (t, u)) (ratioPartial C (t, r)) r := by
  exact hC.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r t).prodMk (hasDerivAt_id r))

private theorem curvature {C : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {t b : ℝ}
    (htb : ContDiffAt ℝ 2 C (t, b)) (hta : ContDiffAt ℝ 2 C (t, a t))
    (ha : ContDiffAt ℝ 2 a t)
    (hz : ∀ᶠ u in 𝓝 t, ratioPartial C (u, a u) = 0) (hne : a t ≠ b) :
    let d := a t - b
    let U := C (t, b) - C (t, a t)
    let P := scalePartial C (t, b) - scalePartial C (t, a t)
    let T := scalePartial (scalePartial C) (t, b) - scalePartial (scalePartial C) (t, a t)
    d^2 * deriv (deriv (fun u => (C (u,b) - C (u, a u)) / (a u-b)^2)) t =
      T - ratioPartial (scalePartial C) (t, a t) * deriv a t -
      4 * P * deriv a t / d + (6 * (deriv a t)^2 - 2*d*deriv (deriv a) t)*U / d^2 := by
  dsimp only
  have had := ha.differentiableAt (by norm_num)
  have hpathA : ContinuousAt (fun u => (u, a u)) t := continuousAt_id.prodMk had.continuousAt
  have hpathB : ContinuousAt (fun u => (u, b)) t := continuousAt_id.prodMk continuousAt_const
  have hu : ∀ᶠ u in 𝓝 t, HasDerivAt (fun v => C (v,b) - C (v, a v))
      (scalePartial C (u,b) - scalePartial C (u, a u)) u := by
    filter_upwards [hpathA.eventually (hta.eventually (by norm_num)),
      hpathB.eventually (htb.eventually (by norm_num)), ha.eventually (by norm_num), hz] with u hA hB hau hzu
    have hchain := along (hA.differentiableAt (by norm_num))
      (hau.differentiableAt (by norm_num)).hasDerivAt
    rw [hzu, zero_mul, add_zero] at hchain
    exact (fixed (hB.differentiableAt (by norm_num))).sub hchain
  have hd : ∀ᶠ u in 𝓝 t, HasDerivAt (fun v => a v-b) (deriv a u) u :=
    (ha.eventually (by norm_num)).mono fun _ h =>
      (h.differentiableAt (by norm_num)).hasDerivAt.sub_const b
  have hpa : ContDiffAt ℝ 1 (scalePartial C) (t, a t) :=
    (hta.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hpb : ContDiffAt ℝ 1 (scalePartial C) (t, b) :=
    (htb.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hv := (fixed (hpb.differentiableAt (by norm_num))).sub
    (along (hpa.differentiableAt (by norm_num)) had.hasDerivAt)
  have hp := ((ha.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  rw [ratio_gap_second_deriv hu hd hv hp (sub_ne_zero.mpr hne)]
  field_simp [sub_ne_zero.mpr hne]
  ring

private theorem curvature_partials {C : ℝ × ℝ → ℝ} {t r : ℝ}
    (hC : ContDiffAt ℝ 2 C (t, r)) :
    scalePartial C (t, r) = deriv (fun u => C (u,r)) t ∧
    scalePartial (scalePartial C) (t, r) = deriv (deriv (fun u => C (u,r))) t ∧
    ratioPartial (scalePartial C) (t, r) =
      deriv (fun u => deriv (fun v => C (u,v)) r) t := by
  have hf := hC.fderiv_right (m := 1) (by norm_num)
  have hs : ContDiffAt ℝ 1 (scalePartial C) (t, r) := hf.clm_apply contDiffAt_const
  have hr : ContDiffAt ℝ 1 (ratioPartial C) (t, r) := hf.clm_apply contDiffAt_const
  have hpath : ContinuousAt (fun u => (u,r)) t := continuousAt_id.prodMk continuousAt_const
  have he := hpath.eventually (hC.eventually (by norm_num))
  have hse : (fun u => scalePartial C (u,r)) =ᶠ[𝓝 t] deriv (fun u => C (u,r)) :=
    he.mono fun _ h => (fixed (h.differentiableAt (by norm_num))).deriv.symm
  have hre : (fun u => ratioPartial C (u,r)) =ᶠ[𝓝 t]
      (fun u => deriv (fun v => C (u,v)) r) :=
    he.mono fun _ h => (radial (h.differentiableAt (by norm_num))).deriv.symm
  have hsymm : ratioPartial (scalePartial C) (t, r) = scalePartial (ratioPartial C) (t, r) := by
    unfold ratioPartial scalePartial
    have H := hf.differentiableAt (by norm_num)
    rw [fderiv_clm_apply H (differentiableAt_const ((1, 0) : ℝ × ℝ)),
      fderiv_clm_apply H (differentiableAt_const ((0, 1) : ℝ × ℝ))]
    simpa using hC.isSymmSndFDerivAt (by norm_num) (0,1) (1,0)
  exact ⟨hse.self_of_nhds, (fixed (hs.differentiableAt (by norm_num))).deriv.symm.trans
      hse.deriv_eq, hsymm.trans ((fixed (hr.differentiableAt (by norm_num))).deriv.symm.trans
        hre.deriv_eq)⟩

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (normalizedCost normalizedCost_strictConvex)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleAnalytic
  (optimizer_analytic_at_positive)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleAnalytic
  (costPair_analytic costStationary)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths (costPair)

private theorem fixed_ratio_curvature_identity {a : ℝ → ℝ} {t b : ℝ}
    (ht : t ∈ Ioo 0 1)
    (ha : ∀ᶠ u in 𝓝 t, a u ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost u) (Ioo 0 1) (a u))
    (hb : b ∈ Ioo 0 (a t)) :
    let d := a t - b
    let U := normalizedCost t b - normalizedCost t (a t)
    let P := deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u (a t)) t
    let T := deriv (deriv (fun u => normalizedCost u b)) t -
      deriv (deriv (fun u => normalizedCost u (a t))) t
    d^2 * deriv (deriv (fun u =>
      (normalizedCost u b - normalizedCost u (a u)) / (a u-b)^2)) t =
      T - deriv (fun u => costStationary (u, a t)) t * deriv a t -
      4 * P * deriv a t / d +
      (6 * (deriv a t)^2 - 2*d*deriv (deriv a) t)*U / d^2 := by
  dsimp only
  obtain ⟨V,A,B,K,hV,htV,hA,_,_,hopt⟩ := optimizer_analytic_at_positive t (Ioo_subset_Ioc_self ht)
  have he : a =ᶠ[𝓝 t] A := by
    filter_upwards [ha, hV.mem_nhds htV, isOpen_Ioo.mem_nhds ht] with u hau hu htu
    have hx := (hopt u ⟨hu, Ioo_subset_Ioc_self htu⟩).1
    exact (normalizedCost_strictConvex (Ioo_subset_Ioc_self htu)).eq_of_isMinOn
      hau.2 hx.2.2.1 hau.1 hx.1
  have had : ContDiffAt ℝ 2 a t := ((hA t htV).contDiffAt (n := 2)).congr_of_eventuallyEq he
  have har := ha.self_of_nhds.1
  have hbr : b ∈ Ioo 0 1 := ⟨hb.1, hb.2.trans har.2⟩
  have hpos {u r : ℝ} (hu : u ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) : 0 < 1 - u*r :=
    sub_pos.mpr ((mul_le_of_le_one_left hr.1.le hu.2.le).trans_lt hr.2)
  have hCa := (costPair_analytic (p := (t, a t)) har (hpos ht har)).of_le
    (show (2 : ℕ∞ω) ≤ ω by simp)
  have hCb := (costPair_analytic (p := (t, b)) hbr (hpos ht hbr)).of_le
    (show (2 : ℕ∞ω) ≤ ω by simp)
  have hz : ∀ᶠ u in 𝓝 t, ratioPartial costPair (u, a u) = 0 := by
    filter_upwards [ha, isOpen_Ioo.mem_nhds ht] with u hau hu
    rw [← (radial ((costPair_analytic (p := (u, a u)) hau.1
      (hpos hu hau.1)).differentiableAt (by simp))).deriv]
    exact (hau.2.isLocalMin (isOpen_Ioo.mem_nhds hau.1)).deriv_eq_zero
  obtain ⟨hsa, hssa, hma⟩ := curvature_partials hCa
  obtain ⟨hsb, hssb, _⟩ := curvature_partials hCb
  simpa only [hsa, hssa, hma, hsb, hssb, costPair, costStationary] using
    curvature hCb hCa had hz (ne_of_gt hb.2)

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.StationaryCost

open Filter Set
open scoped Topology ContDiff

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AnchorDerivatives

noncomputable section

private abbrev Pair := ℝ × ℝ

private def dt (C : Pair → ℝ) (z : Pair) : ℝ := fderiv ℝ C z (1,0)
private def dr (C : Pair → ℝ) (z : Pair) : ℝ := fderiv ℝ C z (0,1)

private theorem direction (C : Pair → ℝ) (z : Pair) (v : ℝ) :
    fderiv ℝ C z (1,v) = dt C z + dr C z * v := by
  have hpair : (1,v) = ((1,0) : Pair) + v • ((0,1) : Pair) := by
    ext <;> simp
  rw [hpair, map_add, map_smul]
  simp [dt, dr, mul_comm]

private theorem along {C : Pair → ℝ} {a : ℝ → ℝ} {t v : ℝ}
    (hC : DifferentiableAt ℝ C (t, a t)) (ha : HasDerivAt a v t) :
    HasDerivAt (fun u => C (u, a u)) (dt C (t, a t) + dr C (t, a t) * v) t := by
  simpa only [direction, Function.comp_def, id_eq] using
    hC.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk ha)

private theorem stationary_first {C : Pair → ℝ} {a : ℝ → ℝ} {t : ℝ}
    (hC : DifferentiableAt ℝ C (t, a t))
    (ha : DifferentiableAt ℝ a t)
    (hz : ∀ᶠ u in 𝓝 t, C (u, a u) = 0) :
    dt C (t, a t) + dr C (t, a t) * deriv a t = 0 := by
  have hz' : (fun u => C (u, a u)) =ᶠ[𝓝 t] fun _ => 0 := hz
  rw [← (along hC ha.hasDerivAt).deriv, hz'.deriv_eq, deriv_const]

private theorem stationary_curvatures {C : Pair → ℝ} {a : ℝ → ℝ} {t : ℝ}
    (hC : ContDiffAt ℝ 2 C (t, a t)) (ha : ContDiffAt ℝ 2 a t)
    (hz : ∀ᶠ u in 𝓝 t, C (u, a u) = 0) (hR : dr C (t, a t) ≠ 0) :
    deriv a t = -dt C (t, a t) / dr C (t, a t) ∧
    deriv (deriv a) t = -(dt (dt C) (t, a t) +
      (dr (dt C) (t, a t) + dt (dr C) (t, a t)) * deriv a t +
      dr (dr C) (t, a t) * (deriv a t)^2) / dr C (t, a t) := by
  have hd := ha.differentiableAt (by norm_num)
  have hpath : ContinuousAt (fun u => (u, a u)) t := continuousAt_id.prodMk hd.continuousAt
  have hC' := hC.fderiv_right (m := 1) (by norm_num)
  have hdt : ContDiffAt ℝ 1 (dt C) (t, a t) := hC'.clm_apply contDiffAt_const
  have hdr : ContDiffAt ℝ 1 (dr C) (t, a t) := hC'.clm_apply contDiffAt_const
  have hP := along (hdt.differentiableAt (by norm_num)) hd.hasDerivAt
  have hQ := along (hdr.differentiableAt (by norm_num)) hd.hasDerivAt
  have hadd := hP.add (hQ.mul ((ha.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt)
  have he : (fun u => dt C (u, a u) + dr C (u, a u) * deriv a u) =ᶠ[𝓝 t] fun _ => 0 := by
    have hf := hpath.eventually (hC.eventually (by norm_num))
    have hg := ha.eventually (by norm_num)
    filter_upwards [hf, hg, hz.eventually_nhds] with u hu hv hz'
    exact stationary_first (hu.differentiableAt (by norm_num))
      (hv.differentiableAt (by norm_num)) hz'
  have hzero := hadd.deriv
  change deriv (fun u => dt C (u, a u) + dr C (u, a u) * deriv a u) t = _ at hzero
  rw [he.deriv_eq, deriv_const] at hzero
  have hz1 := he.self_of_nhds
  constructor
  · apply (eq_div_iff hR).2
    linarith only [show dt C (t, a t) + dr C (t, a t) * deriv a t = 0 from hz1,
      mul_comm (deriv a t) (dr C (t, a t))]
  · apply (eq_div_iff hR).2
    linear_combination -hzero

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (normalizedCost normalizedCost_strictConvex normalize_minimizer
    three_design_uniform_quadratic_gap samplingCost_normalize)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
  (quadraticGapQuotient scale_gap_quotient_unique scale_gap_quotient_minimizer_left)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.PositiveScaleAnalytic
  (optimizer_analytic_at_positive)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleAnalytic
  (costStationary costStationary_analytic)

private theorem scale_partial {C : Pair → ℝ} {t r : ℝ}
    (hC : DifferentiableAt ℝ C (t, r)) : dt C (t, r) = deriv (fun u => C (u,r)) t := by
  have h := hC.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))
  exact h.deriv.symm

private theorem ratio_partial {C : Pair → ℝ} {t r : ℝ}
    (hC : DifferentiableAt ℝ C (t, r)) : dr C (t, r) = deriv (fun v => C (t,v)) r := by
  have h := hC.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r t).prodMk (hasDerivAt_id r))
  exact h.deriv.symm

private theorem anchor_curvatures {a : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo 0 1)
    (ha : ∀ᶠ u in 𝓝 t, a u ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost u) (Ioo 0 1) (a u)) :
    let C := costStationary
    let p := (t, a t)
    deriv a t = -dt C p / dr C p ∧
    deriv (deriv a) t = -(dt (dt C) p + (dr (dt C) p + dt (dr C) p) * deriv a t +
      dr (dr C) p * (deriv a t)^2) / dr C p := by
  dsimp only
  have ht' : t ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self ht
  obtain ⟨U,A,B,K,hU,htU,hA,_,_,hopt⟩ := optimizer_analytic_at_positive t ht'
  have hpaths : ∀ᶠ u in 𝓝 t, u ∈ U ∩ Ioc (0 : ℝ) 1 :=
    by
      have hUe : ∀ᶠ u in 𝓝 t, u ∈ U := hU.mem_nhds htU
      have hIt : ∀ᶠ u in 𝓝 t, u ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ht
      exact hUe.and (hIt.mono fun _ h => Ioo_subset_Ioc_self h)
  have he : a =ᶠ[𝓝 t] A := by
    filter_upwards [ha,hpaths] with u hu hv
    have hx := (hopt u hv).1
    exact (normalizedCost_strictConvex hv.2).eq_of_isMinOn hu.2 hx.2.2.1 hu.1 hx.1
  have hdiff : ContDiffAt ℝ 2 a t := ((hA t htU).contDiffAt (n := 2)).congr_of_eventuallyEq he
  have har := ha.self_of_nhds.1
  have hrad : 0 < 1 - t * a t :=
    sub_pos.mpr ((mul_le_of_le_one_left har.1.le ht.2.le).trans_lt har.2)
  have hCw := costStationary_analytic (p := (t, a t)) har hrad
  have hC : ContDiffAt ℝ 2 costStationary (t, a t) := hCw.of_le (by simp)
  have hs : ∀ᶠ u in 𝓝 t, costStationary (u, a u) = 0 :=
    ha.mono fun _ hu => (hu.2.isLocalMin (isOpen_Ioo.mem_nhds hu.1)).deriv_eq_zero
  apply stationary_curvatures hC hdiff hs
  have hmin := (hopt t ⟨htU,ht'⟩).1
  have hB := hmin.2.1
  have hBmin := hmin.2.2.2
  have ha0 := he.self_of_nhds
  rw [← ha0] at hBmin
  have hne : B t ≠ a t := by
    obtain ⟨z, hz, hoptz, _, _, hleft⟩ := scale_gap_quotient_minimizer_left ht'
    have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 2/3).trans hz.1, hz.2⟩
    have hez : z = a t := (normalizedCost_strictConvex ht').eq_of_isMinOn
      (normalize_minimizer ht' hz' ((hoptz (z,1)).2 rfl).2) ha.self_of_nhds.2 hz' har
    subst z
    exact (hleft (B t) hB hBmin).ne
  obtain ⟨z, hz, hoptz, hbound⟩ := three_design_uniform_quadratic_gap ht'
  have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 2/3).trans hz.1, hz.2⟩
  have hez : z = a t := (normalizedCost_strictConvex ht').eq_of_isMinOn
    (normalize_minimizer ht' hz' ((hoptz (z,1)).2 rfl).2) ha.self_of_nhds.2 hz' har
  subst z
  have hgap := hbound (B t) 1 hB.1 hB.2 le_rfl
  simp only [div_one, one_pow, one_mul] at hgap
  rw [samplingCost_normalize ht' har, samplingCost_normalize ht' hB] at hgap
  have hp : 0 < 8 - 2 * t := by linarith [ht.2]
  have hob : 64 * (B t - a t) ^ 2 ≤ normalizedCost t (B t) - normalizedCost t (a t) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hgap]
  have hk : 64 ≤ quadraticGapQuotient (normalizedCost t) (a t) (B t) := by
    rw [quadraticGapQuotient, ite_eq_right hne]
    exact (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).2 hob
  have h := hk.trans (hBmin har)
  rw [quadraticGapQuotient, ite_eq_left rfl] at h
  rw [ratio_partial (hC.differentiableAt (by norm_num))]
  change deriv (deriv (normalizedCost t)) (a t) ≠ 0
  rw [← show iteratedDeriv 2 (normalizedCost t) (a t) =
    deriv (deriv (normalizedCost t)) (a t) by
    simp [iteratedDeriv_eq_iterate, Function.iterate_succ_apply']]
  exact (show 0 < iteratedDeriv 2 (normalizedCost t) (a t) by linarith only [h]).ne'

private theorem partial_fderiv {C : Pair → ℝ} {p e v : Pair}
    (hC : DifferentiableAt ℝ (fderiv ℝ C) p) :
    fderiv ℝ (fun q => fderiv ℝ C q e) p v =
      fderiv ℝ (fderiv ℝ C) p v e := by
  rw [fderiv_clm_apply hC (differentiableAt_const (c := e))]
  simp

private theorem stationary_mixed_partials {C : Pair → ℝ} {p : Pair}
    (hC : ContDiffAt ℝ 2 C p) : dt (dr C) p = dr (dt C) p := by
  have hf := (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold dt dr
  rw [partial_fderiv hf, partial_fderiv hf]
  exact hC.isSymmSndFDerivAt (by norm_num) (1,0) (0,1)

private theorem stationary_coordinate_partials {C : Pair → ℝ} {t r : ℝ}
    (hC : ContDiffAt ℝ 2 C (t, r)) :
    dt C (t, r) = deriv (fun u => C (u,r)) t ∧
    dr C (t, r) = deriv (fun v => C (t,v)) r ∧
    dt (dt C) (t, r) = deriv (fun u => deriv (fun v => C (v,r)) u) t ∧
    dt (dr C) (t, r) = deriv (fun u => deriv (fun v => C (u,v)) r) t ∧
    dr (dr C) (t, r) = deriv (fun v => deriv (fun x => C (t,x)) v) r := by
  have hd := hC.differentiableAt (by norm_num)
  have hC' := hC.fderiv_right (m := 1) (by norm_num)
  have hdt : ContDiffAt ℝ 1 (dt C) (t, r) := hC'.clm_apply contDiffAt_const
  have hdr : ContDiffAt ℝ 1 (dr C) (t, r) := hC'.clm_apply contDiffAt_const
  have hpath1 : ContinuousAt (fun u => (u,r)) t := continuousAt_id.prodMk continuousAt_const
  have hpath2 : ContinuousAt (fun v => (t,v)) r := continuousAt_const.prodMk continuousAt_id
  have h1 := hpath1.eventually (hC.eventually (by norm_num))
  have h2 := hpath2.eventually (hC.eventually (by norm_num))
  have hs : (fun u => dt C (u,r)) =ᶠ[𝓝 t] fun u => deriv (fun v => C (v,r)) u :=
    h1.mono fun _ h => scale_partial (h.differentiableAt (by norm_num))
  have hr : (fun u => dr C (u,r)) =ᶠ[𝓝 t] fun u => deriv (fun v => C (u,v)) r :=
    h1.mono fun _ h => ratio_partial (h.differentiableAt (by norm_num))
  have hv : (fun u => dr C (t,u)) =ᶠ[𝓝 r] fun u => deriv (fun v => C (t,v)) u :=
    h2.mono fun _ h => ratio_partial (h.differentiableAt (by norm_num))
  exact ⟨scale_partial hd, ratio_partial hd,
    (scale_partial (hdt.differentiableAt (by norm_num))).trans hs.deriv_eq,
    (scale_partial (hdr.differentiableAt (by norm_num))).trans hr.deriv_eq,
    (ratio_partial (hdr.differentiableAt (by norm_num))).trans hv.deriv_eq⟩

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AnchorDerivatives

open Set Filter
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.StationarityPartials

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate
  (R Rr Rrr H Ert Err F_radial_scale F_radial_radial)

private theorem root_scale {t r : ℝ} (h : 0 < 1 - t*r) :
    HasDerivAt (fun u : ℝ => Real.sqrt (1-u*r)) (-r/(2*Real.sqrt (1 - t * r))) t := by
  have hlin : HasDerivAt (fun u : ℝ => 1-u*r) (-r) t := by
    simpa using (hasDerivAt_const t (1:ℝ)).fun_sub ((hasDerivAt_id t).mul_const r)
  exact hlin.sqrt h.ne'

private theorem stationarity_scale_scale {t r : ℝ} (hr : r ∈ Ioo 0 1)
    (ht : 0 < 1 - t * r) :
    let s := Real.sqrt (1 - t * r)
    deriv (fun u => deriv (fun v => deriv (normalizedCost v) r) u) t =
      -1/(4*(1-r)^2*s^3)-3*t/(8*(1-r)*s^5) := by
  dsimp only
  have hs := root_scale ht
  have hs0 := (Real.sqrt_pos.2 ht).ne'
  have he : (fun u => deriv (fun v => deriv (normalizedCost v) r) u) =ᶠ[𝓝 t]
      fun u => Ert u r (Real.sqrt (1-u*r)) := by
    have hcont : ContinuousAt (fun u : ℝ => 1-u*r) t := by fun_prop
    filter_upwards [hcont (Ioi_mem_nhds ht)] with u hu
    exact (F_radial_scale hr hu).deriv
  rw [he.deriv_eq]
  have h1 := (hasDerivAt_const t (-(R r+r*Rr r))).fun_div (hs.const_mul 2)
    (mul_ne_zero (by norm_num) hs0)
  have h2 := (((hasDerivAt_id t).mul_const r).mul_const (R r)).fun_div ((hs.pow 3).const_mul 4)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hs0))
  have hd := ((h1.fun_sub h2).add_const (1/(4*r^2))).deriv
  change deriv (fun u => Ert u r (Real.sqrt (1-u*r))) t = _ at hd
  rw [hd]
  simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat, Pi.pow_apply, Rr, R, H]
  field_simp [hr.1.ne', (sub_pos.mpr hr.2).ne', hs0]
  ring

private theorem stationarity_radial_scale {t r : ℝ} (hr : r ∈ Ioo 0 1)
    (ht : 0 < 1 - t * r) :
    let s := Real.sqrt (1 - t * r)
    deriv (fun u => deriv (deriv (normalizedCost u)) r) t =
      -(r*Rrr r+2*Rr r)/(2*s)-t*(R r+r*Rr r)/(2*s^3)-
        3*t^2*r*R r/(8*s^5)-1/(2*r^3) := by
  dsimp only
  have hs := root_scale ht
  have hs0 := (Real.sqrt_pos.2 ht).ne'
  have he : (fun u => deriv (deriv (normalizedCost u)) r) =ᶠ[𝓝 t]
      fun u => Err u r (Real.sqrt (1-u*r)) := by
    have hcont : ContinuousAt (fun u : ℝ => 1-u*r) t := by fun_prop
    filter_upwards [hcont (Ioi_mem_nhds ht)] with u hu
    exact (F_radial_radial hr hu).deriv
  rw [he.deriv_eq]
  have h1 := (hs.const_add 1).mul_const (Rrr r)
  have h2 := ((hasDerivAt_id t).mul_const (Rr r)).fun_div hs hs0
  have h3 := (((hasDerivAt_id t).pow 2).mul_const (R r)).fun_div
    ((hs.pow 3).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ hs0))
  have h4 := (hasDerivAt_id t).div_const (2*r^3)
  have hd := (((h1.fun_sub h2).fun_sub h3).fun_sub h4).deriv
  change deriv (fun u => Err u r (Real.sqrt (1-u*r))) t = _ at hd
  rw [hd]
  simp only [id_eq, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  field_simp [hr.1.ne', hs0]
  ring

private theorem root_ratio {t r : ℝ} (h : 0 < 1 - t*r) :
    HasDerivAt (fun u : ℝ => Real.sqrt (1-t*u)) (-t/(2*Real.sqrt (1 - t * r))) r := by
  have hlin : HasDerivAt (fun u : ℝ => 1-t*u) (-t) r := by
    simpa using (hasDerivAt_const r (1:ℝ)).fun_sub ((hasDerivAt_id r).const_mul t)
  exact hlin.sqrt h.ne'

private theorem deriv_R {r : ℝ} (hr : r ∈ Ioo 0 1) : HasDerivAt R (Rr r) r := by
  have h₁ := (hasDerivAt_id r).pow 2
  have h₂ := (hasDerivAt_const r (1:ℝ)).fun_sub (hasDerivAt_id r)
  have hd := (hasDerivAt_const r (1:ℝ)).fun_div (h₁.fun_mul h₂)
    (mul_ne_zero (pow_ne_zero _ hr.1.ne') (sub_pos.mpr hr.2).ne')
  convert hd using 1
  · rfl
  · simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, Pi.pow_apply, Rr, R, H]
    field_simp [hr.1.ne', (sub_pos.mpr hr.2).ne']
    ring

private theorem deriv_H {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt H (1/(1-r)^2 + 2/r^2) r := by
  have h₁ := (hasDerivAt_const r (1:ℝ)).fun_sub (hasDerivAt_id r)
  have h₂ := (hasDerivAt_const r (1:ℝ)).fun_div h₁ (sub_pos.mpr hr.2).ne'
  have h₃ := (hasDerivAt_const r (2:ℝ)).fun_div (hasDerivAt_id r) hr.1.ne'
  convert h₂.fun_sub h₃ using 1
  · rfl
  · simp only [id_eq]
    ring

private theorem deriv_Rr {r : ℝ} (hr : r ∈ Ioo 0 1) : HasDerivAt Rr (Rrr r) r := by
  convert (deriv_R hr).fun_mul (deriv_H hr) using 1
  · rfl
  · unfold Rrr Rr
    ring

private noncomputable def Rrrr (r : ℝ) : ℝ := -6/r^4 - 24/r^5 + 6/(1-r)^4

private theorem deriv_Rrr {r : ℝ} (hr : r ∈ Ioo 0 1) : HasDerivAt Rrr (Rrrr r) r := by
  have hm (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      Rrr x = 2/x^3 + 6/x^4 + 2/(1-x)^3 := by
    unfold Rrr R H
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
    ring
  have hE : Rrr =ᶠ[𝓝 r] fun x => 2/x^3 + 6/x^4 + 2/(1-x)^3 :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) (fun x hx => hm x hx)
  have h₁ := (hasDerivAt_const r (2:ℝ)).fun_div ((hasDerivAt_id r).pow 3)
    (pow_ne_zero _ hr.1.ne')
  have h₂ := (hasDerivAt_const r (6:ℝ)).fun_div ((hasDerivAt_id r).pow 4)
    (pow_ne_zero _ hr.1.ne')
  have h₃ := (hasDerivAt_const r (2:ℝ)).fun_div
    (((hasDerivAt_const r (1:ℝ)).fun_sub (hasDerivAt_id r)).pow 3)
    (pow_ne_zero _ (sub_pos.mpr hr.2).ne')
  convert ((h₁.fun_add h₂).fun_add h₃).congr_of_eventuallyEq hE using 1
  simp only [Rrrr, id_eq, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat]
  field_simp [hr.1.ne', (sub_pos.mpr hr.2).ne']
  ring

private theorem stationarity_radial_radial {t r : ℝ} (hr : r ∈ Ioo 0 1)
    (ht : 0 < 1 - t * r) :
    let s := Real.sqrt (1 - t * r)
    deriv (deriv (deriv (normalizedCost t))) r =
      (1+s)*Rrrr r - 3*t*Rrr r/(2*s) - 3*t^2*Rr r/(4*s^3) -
        3*t^3*R r/(8*s^5) + 3*t/(2*r^4) := by
  dsimp only
  have hs := root_ratio ht
  have hs0 := (Real.sqrt_pos.2 ht).ne'
  have he : deriv (deriv (normalizedCost t)) =ᶠ[𝓝 r]
      fun u => Err t u (Real.sqrt (1-t*u)) := by
    have hcont : ContinuousAt (fun u : ℝ => 1-t*u) r := by fun_prop
    filter_upwards [isOpen_Ioo.mem_nhds hr, hcont (Ioi_mem_nhds ht)] with u hu hv
    exact (F_radial_radial hu hv).deriv
  rw [he.deriv_eq]
  have h₁ := (hs.const_add 1).fun_mul (deriv_Rrr hr)
  have h₂ := ((deriv_Rr hr).const_mul t).fun_div hs hs0
  have h₃ := ((deriv_R hr).const_mul (t^2)).fun_div ((hs.pow 3).const_mul 4)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hs0))
  have h₄ := (hasDerivAt_const r t).fun_div (((hasDerivAt_id r).pow 3).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hr.1.ne'))
  have hd := (((h₁.fun_sub h₂).fun_sub h₃).fun_sub h₄).deriv
  change deriv (fun u => Err t u (Real.sqrt (1-t*u))) r = _ at hd
  rw [hd]
  simp only [id_eq, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat]
  field_simp [hr.1.ne', hs0]
  ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.StationarityPartials

open Set Filter
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate (F_scale Et R)

private theorem scale_second_partial {t r : ℝ} (hr : r ∈ Ioo 0 1)
    (ht : 0 < 1 - t * r) :
    deriv (deriv (fun u => normalizedCost u r)) t =
      -1 / (4 * (1-r) * Real.sqrt (1 - t * r)^3) := by
  have hbase : HasDerivAt (fun u : ℝ => 1-u*r) (-r) t := by
    convert (hasDerivAt_const t (1:ℝ)).fun_sub ((hasDerivAt_id t).mul_const r) using 1 <;> simp
  have hroot := hbase.sqrt ht.ne'
  have hs0 := (Real.sqrt_pos.2 ht).ne'
  have hr0 := hr.1.ne'
  have hr1 := (sub_pos.mpr hr.2).ne'
  have hd := (((hasDerivAt_const t (-1:ℝ)).div
    (hroot.const_mul (2*r*(1-r))) (by positivity)).sub_const (1/(4*r)))
  have he : deriv (fun u => normalizedCost u r) =ᶠ[𝓝 t]
      fun u => -1/(2*r*(1-r)*Real.sqrt (1-u*r)) - 1/(4*r) := by
    have hp : ∀ᶠ u in 𝓝 t, 0 < 1-u*r :=
      hbase.continuousAt (isOpen_Ioi.mem_nhds ht)
    filter_upwards [hp] with u hu
    rw [(F_scale hr hu).deriv]
    unfold Et R
    field_simp [hr0, hr1, (Real.sqrt_pos.2 hu).ne']
  rw [he.deriv_eq]
  have hd' := hd.deriv
  change deriv (fun u => -1/(2*r*(1-r)*Real.sqrt (1-u*r)) - 1/(4*r)) t = _ at hd'
  rw [hd']
  field_simp [hr0,hr1,hs0]
  ring

private theorem scaleSecondPartial_difference {t a b sa sb : ℝ}
    (ha : sa ^ 2 = 1 - t * a) (hb : sb ^ 2 = 1 - t * b)
    (hsum : sa + sb ≠ 0) (has : sa ≠ 0) (hbs : sb ≠ 0)
    (ha1 : 1 - a ≠ 0) (hb1 : 1 - b ≠ 0) :
    -1 / (4 * (1 - b) * sb ^ 3) - (-1 / (4 * (1 - a) * sa ^ 3)) =
      (a - b) *
        (sa ^ 3 + (1 - b) * t * (sb ^ 2 + sa * sb + sa ^ 2) / (sa + sb)) /
          (4 * ((1 - a) * sa ^ 3) * ((1 - b) * sb ^ 3)) := by
  have hdiff : sb - sa = t * (a - b) / (sa + sb) := by
    apply (eq_div_iff hsum).2
    calc
      (sb - sa) * (sa + sb) = sb ^ 2 - sa ^ 2 := by ring
      _ = t * (a - b) := by rw [ha, hb]; ring
  have h₃ :
      sb ^ 3 - sa ^ 3 = t * (a - b) / (sa + sb) * (sb ^ 2 + sa * sb + sa ^ 2) := by
    rw [← hdiff]
    ring
  have hcombined :
      (1 - b) * sb ^ 3 - (1 - a) * sa ^ 3 =
        (a - b) * (sa ^ 3 + (1 - b) * t * (sb ^ 2 + sa * sb + sa ^ 2) / (sa + sb)) := by
    calc
      _ = (a-b)*sa^3 + (1-b)*(sb^3-sa^3) := by ring
      _ = _ := by rw [h₃]; ring
  rw [← hcombined]
  field_simp [hb1, ha1, hbs, has]
  ring

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FactoredDifferences

private theorem radical_difference {t a b sa sb : ℝ}
    (ha : sa ^ 2 = 1 - t * a) (hb : sb ^ 2 = 1 - t * b) (h : sa + sb ≠ 0) :
    sb - sa = t*(a-b)/(sa+sb) := by
  apply (eq_div_iff h).2
  linear_combination hb - ha

private theorem normalizedCost_difference {t a b sa sb : ℝ}
    (ha : sa ^ 2 = 1 - t * a) (hb : sb ^ 2 = 1 - t * b)
    (h : sa + sb ≠ 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha1 : 1 - a ≠ 0) (hb1 : 1 - b ≠ 0) :
    (1+sb)/(b^2*(1-b)) - t/(4*b) - ((1+sa)/(a^2*(1-a)) - t/(4*a)) =
      (a-b)*((1+sa)*((a+b)-(a^2+a*b+b^2))/((a^2*(1-a))*(b^2*(1-b))) +
        t/((sa+sb)*(b^2*(1-b))) - t/(4*a*b)) := by
  have hrad := radical_difference ha hb h
  calc
    _ = (1+sa)*(1/(b^2*(1-b)) - 1/(a^2*(1-a))) +
        (sb-sa)/(b^2*(1-b)) + t/(4*a) - t/(4*b) := by
      field_simp [ha0, hb0, ha1, hb1]
      ring
    _ = _ := by
      rw [hrad]
      field_simp [h, ha0, hb0, ha1, hb1]
      ring

private theorem scalePartial_difference {t a b sa sb : ℝ}
    (ha : sa ^ 2 = 1 - t * a) (hb : sb ^ 2 = 1 - t * b) (h : sa + sb ≠ 0)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha1 : 1 - a ≠ 0) (hb1 : 1 - b ≠ 0)
    (hsa : sa ≠ 0) (hsb : sb ≠ 0) :
    (-1/(2*b*(1-b)*sb) - 1/(4*b)) - (-1/(2*a*(1-a)*sa) - 1/(4*a)) =
      (a-b)*((t * b*(1-b)/(sa+sb) + (a+b-1)*sa) /
        (2*(a*(1-a)*sa)*(b*(1-b)*sb)) - 1/(4*a*b)) := by
  have hdiff : b*(1-b)*sb - a*(1-a)*sa =
      (a-b)*(t * b*(1-b)/(sa+sb)+(a+b-1)*sa) := by
    calc
      _ = b*(1-b)*(sb-sa) + (a-b)*(a+b-1)*sa := by ring
      _ = _ := by
        rw [radical_difference ha hb h]
        ring
  calc
    _ = (b*(1-b)*sb-a*(1-a)*sa) / (2*(a*(1-a)*sa)*(b*(1-b)*sb)) +
        (1/(4*a)-1/(4*b)) := by
      field_simp [ha0, hb0, ha1, hb1, hsa, hsb]
      ring
    _ = _ := by
      rw [hdiff]
      field_simp [h, ha0, hb0, ha1, hb1, hsa, hsb]
      ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FactoredDifferences
    
namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedRatio

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison
open scoped D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWideGapComparison
open ProfileExpr
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate
  (Et Ert R Rr Rrr H F_scale F_radial_scale)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.ZeroScaleAnalytic
  (costStationary costStationary_analytic)
open StationarityPartials
  (stationarity_scale_scale stationarity_radial_scale stationarity_radial_radial)

private def R₂ (r : ProfileExpr) : ProfileExpr :=
  2/r^3 + 6/r^4 + 2/(1-r)^3

private def R₃ (r : ProfileExpr) : ProfileExpr :=
  -(6/r^4) - 24/r^5 + 6/(1-r)^4

private def Ctt (r : ProfileExpr) : ProfileExpr :=
  -(1/(4*(1-r)^2*(radical r)^3)) - 3*scale/(8*(1-r)*(radical r)^5)

private def Crt (r : ProfileExpr) : ProfileExpr :=
  -((r*R₂ r+2*invDenDerivative r)/(2*radical r)) -
    scale*(invDen r+r*invDenDerivative r)/(2*(radical r)^3) -
    3*scale^2*r*invDen r/(8*(radical r)^5)-1/(2*r^3)

private def Crr (r : ProfileExpr) : ProfileExpr :=
  (1+radical r)*R₃ r - 3*scale*R₂ r/(2*radical r) -
    3*scale^2*invDenDerivative r/(4*(radical r)^3) -
    3*scale^3*invDen r/(8*(radical r)^5)+3*scale/(2*r^4)

private def aPrime : ProfileExpr := -mixed anchor / curvature anchor
private def aSecond : ProfileExpr :=
  -(Ctt anchor+2*Crt anchor*aPrime+Crr anchor*(aPrime*aPrime))/curvature anchor

private def separation := anchor - ratio

private def firstScaleDifference : ProfileExpr :=
  let sa := radical anchor
  let sb := radical ratio
  let va := anchor*(1-anchor)*sa
  let vb := ratio*(1-ratio)*sb
  (scale*ratio*(1-ratio)/(sa+sb)+(anchor+ratio-1)*sa)/(2*va*vb) - 1/(4*anchor*ratio)

private def secondScaleDifference : ProfileExpr :=
  let sa := radical anchor
  let sb := radical ratio
  let va := (1-anchor)*sa^3
  let vb := (1-ratio)*sb^3
  (sa^3+(1-ratio)*scale*(sb^2+sa*sb+sa^2)/(sa+sb))/(4*va*vb)

private def positiveGap : ProfileExpr :=
  let sa := radical anchor
  let sb := radical ratio
  let va := anchor^2*(1-anchor)
  let vb := ratio^2*(1-ratio)
  ((1+sa)*(anchor+ratio-(anchor^2+anchor*ratio+ratio^2))/(va*vb) +
    scale/((sa+sb)*vb) - scale/(4*anchor*ratio))/separation

def curvatureNumerator : ProfileExpr :=
  separation*secondScaleDifference - mixed anchor*aPrime -
    4*firstScaleDifference*aPrime + (6*(aPrime*aPrime)-2*separation*aSecond)*positiveGap

private theorem eval_sqrt (v : Nat → ℝ) (e : ProfileExpr) :
    eval v (.sqrt e) = Real.sqrt (eval v e) := rfl

private theorem eval_scale (t a b : ℝ) : eval (values t a b) scale = t := rfl
private theorem eval_anchor (t a b : ℝ) : eval (values t a b) anchor = a := rfl
private theorem eval_ratio (t a b : ℝ) : eval (values t a b) ratio = b := rfl

private theorem eval_one (v : Nat → ℝ) : eval v (1 : ProfileExpr) = 1 := by
  norm_num [ProfileExpr.eval]
private theorem eval_two (v : Nat → ℝ) : eval v (2 : ProfileExpr) = 2 := by
  norm_num [ProfileExpr.eval]
private theorem eval_three (v : Nat → ℝ) : eval v (3 : ProfileExpr) = 3 := by
  norm_num [ProfileExpr.eval]
private theorem eval_four (v : Nat → ℝ) : eval v (4 : ProfileExpr) = 4 := by
  norm_num [ProfileExpr.eval]
private theorem eval_six (v : Nat → ℝ) : eval v (6 : ProfileExpr) = 6 := by
  norm_num [ProfileExpr.eval]
private theorem eval_eight (v : Nat → ℝ) : eval v (8 : ProfileExpr) = 8 := by
  norm_num [ProfileExpr.eval]
private theorem eval_twentyFour (v : Nat → ℝ) : eval v (24 : ProfileExpr) = 24 := by
  norm_num [ProfileExpr.eval]

attribute [local simp] eval_add eval_sub eval_mul eval_div eval_pow eval_neg eval_sqrt
  eval_one eval_two eval_three eval_four eval_six eval_eight eval_twentyFour
  eval_scale eval_anchor eval_ratio

private theorem eval_first {t a b : ℝ} (ht : t ≤ 1) (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (hba : b < a) :
    eval (values t a b) firstScaleDifference =
      (deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t)/(a-b) := by
  have hA := positiveRad ht ha
  have hB := positiveRad ht hb
  have hsa := Real.sqrt_pos.2 hA
  have hsb := Real.sqrt_pos.2 hB
  have he := FactoredDifferences.scalePartial_difference (Real.sq_sqrt hA.le)
    (Real.sq_sqrt hB.le) (add_pos hsa hsb).ne' ha.1.ne' hb.1.ne'
    (sub_pos.mpr ha.2).ne' (sub_pos.mpr hb.2).ne' hsa.ne' hsb.ne'
  rw [(F_scale hb hB).deriv, (F_scale ha hA).deriv]
  have hform (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (h : 0 < 1-t*x) :
      Et x (Real.sqrt (1-t*x)) = -1/(2*x*(1-x)*Real.sqrt (1-t*x)) - 1/(4*x) := by
    unfold Et R
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne', (Real.sqrt_pos.2 h).ne']
  rw [hform b hb hB, hform a ha hA, he, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hba.ne')]
  simp [firstScaleDifference, radical]

private theorem eval_second {t a b : ℝ} (ht : t ≤ 1) (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    (a-b) * eval (values t a b) secondScaleDifference =
      deriv (deriv (fun u => normalizedCost u b)) t - deriv (deriv (fun u => normalizedCost u a)) t := by
  have hA := positiveRad ht ha
  have hB := positiveRad ht hb
  have hsa := Real.sqrt_pos.2 hA
  have hsb := Real.sqrt_pos.2 hB
  rw [scale_second_partial hb hB, scale_second_partial ha hA,
    scaleSecondPartial_difference (Real.sq_sqrt hA.le) (Real.sq_sqrt hB.le)
      (add_pos hsa hsb).ne' hsa.ne' hsb.ne' (sub_pos.mpr ha.2).ne' (sub_pos.mpr hb.2).ne']
  simp [secondScaleDifference, radical, mul_div_assoc]

private theorem eval_positiveGap {t a b : ℝ} (ht : t ≤ 1) (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1) (hba : b < a) :
    eval (values t a b) positiveGap = (normalizedCost t b - normalizedCost t a)/(a-b)^2 := by
  have hA := positiveRad ht ha
  have hB := positiveRad ht hb
  have he := FactoredDifferences.normalizedCost_difference (Real.sq_sqrt hA.le)
    (Real.sq_sqrt hB.le) (add_pos (Real.sqrt_pos.2 hA) (Real.sqrt_pos.2 hB)).ne'
    ha.1.ne' hb.1.ne' (sub_pos.mpr ha.2).ne' (sub_pos.mpr hb.2).ne'
  unfold normalizedCost
  rw [he]
  simp [positiveGap, separation, radical]
  field_simp [sub_ne_zero.mpr hba.ne']

private theorem eval_mixed_anchor {t a b : ℝ} (ht : t ≤ 1) (ha : a ∈ Ioo 0 1) :
    eval (values t a b) (mixed anchor) = deriv (fun u => costStationary (u, a)) t := by
  change _ = deriv (fun u => deriv (normalizedCost u) a) t
  rw [(F_radial_scale ha (positiveRad ht ha)).deriv]
  simp [mixed, radical, invDenDerivative, invDen, logDerivative, Ert, Rr, R, H]

private theorem eval_sep (t a b : ℝ) : eval (values t a b) separation = a-b := rfl

private theorem eval_Ctt {t a b : ℝ} (ht : t ≤ 1) (ha : a ∈ Ioo 0 1) :
    eval (values t a b) (Ctt anchor) =
      deriv (fun u => deriv (fun v => costStationary (v, a)) u) t := by
  change _ = deriv (fun u => deriv (fun v => deriv (normalizedCost v) a) u) t
  rw [stationarity_scale_scale ha (positiveRad ht ha)]
  simp [Ctt, radical, div_eq_mul_inv, mul_inv_rev]

private theorem Rrr_formula {a : ℝ} (ha : a ∈ Ioo 0 1) :
    Rrr a = 2/a^3 + 6/a^4 + 2/(1-a)^3 := by
  unfold Rrr R H
  field_simp [ha.1.ne', (sub_pos.mpr ha.2).ne']
  ring

private theorem eval_Crt {t a b : ℝ} (ht : t ≤ 1) (ha : a ∈ Ioo 0 1) :
    eval (values t a b) (Crt anchor) =
      deriv (fun u => deriv (fun v => costStationary (u, v)) a) t := by
  change _ = deriv (fun u => deriv (deriv (normalizedCost u)) a) t
  rw [stationarity_radial_scale ha (positiveRad ht ha), Rrr_formula ha]
  simp [Crt, R₂, radical, invDenDerivative, invDen, logDerivative, Rr, R, H]
  ring

private theorem eval_Crr {t a b : ℝ} (ht : t ≤ 1) (ha : a ∈ Ioo 0 1) :
    eval (values t a b) (Crr anchor) = deriv (fun v => deriv (fun x => costStationary (t, x)) v) a := by
  change _ = deriv (deriv (deriv (normalizedCost t))) a
  rw [stationarity_radial_radial ha (positiveRad ht ha), Rrr_formula ha]
  simp [Crr, R₂, R₃, radical, invDenDerivative, invDen, logDerivative,
    Rr, R, H, StationarityPartials.Rrrr, neg_div]

private theorem eval_anchor_derivs {t b : ℝ} {a : ℝ → ℝ} (ht : t ∈ Ioo 0 1)
    (ha : ∀ᶠ u in 𝓝 t, a u ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost u) (Ioo 0 1) (a u)) :
    eval (values t (a t) b) aPrime = deriv a t ∧
      eval (values t (a t) b) aSecond = deriv (deriv a) t := by
  have ham := ha.self_of_nhds.1
  have hs := (costStationary_analytic (p := (t, a t)) ham (positiveRad ht.2.le ham)).of_le
    (show (2 : ℕ∞ω) ≤ ω by simp)
  have ⟨hdt, hdr, hdtt, hdtr, hdrr⟩ :=
    AnchorDerivatives.stationary_coordinate_partials hs
  have hm := AnchorDerivatives.stationary_mixed_partials hs
  have ⟨hfirst, hsecond⟩ := AnchorDerivatives.anchor_curvatures ht ha
  rw [hdt, hdr] at hfirst
  rw [← hm, hdtt, hdtr, hdrr, hdr] at hsecond
  have hv : eval (values t (a t) b) aPrime = deriv a t := by
    rw [hfirst]
    simp only [aPrime, eval_div, eval_neg, eval_mixed_anchor ht.2.le ham,
      eval_curvature ht.2.le ham]
    rfl
  refine ⟨hv, ?_⟩
  simp only [aSecond, eval_div, eval_neg, eval_add, eval_mul, eval_two, hv,
    eval_Ctt ht.2.le ham, eval_Crt ht.2.le ham, eval_Crr ht.2.le ham,
    eval_curvature ht.2.le ham]
  rw [hsecond]
  simp only [costStationary, ← pow_two, ← two_mul]

theorem eval_curvatureNumerator {t b : ℝ} {a : ℝ → ℝ} (ht : t ∈ Ioo 0 1)
    (ha : ∀ᶠ u in 𝓝 t, a u ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost u) (Ioo 0 1) (a u))
    (hb : b ∈ Ioo 0 (a t)) :
    eval (values t (a t) b) curvatureNumerator =
      (a t-b)^2 * deriv (deriv (fun u =>
        (normalizedCost u b - normalizedCost u (a u)) / (a u-b)^2)) t := by
  have ham := ha.self_of_nhds.1
  have hbm : b ∈ Ioo 0 1 := ⟨hb.1, hb.2.trans ham.2⟩
  have ⟨hfirst, hsecond⟩ := eval_anchor_derivs (b := b) ht ha
  rw [D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.StationaryCost.fixed_ratio_curvature_identity ht ha hb]
  simp only [curvatureNumerator, eval_add, eval_sub, eval_mul, eval_two, eval_four, eval_six,
    eval_sep, eval_mixed_anchor ht.2.le ham, eval_first ht.2.le ham hbm hb.2,
    eval_second ht.2.le ham hbm, eval_positiveGap ht.2.le ham hbm hb.2,
    hfirst, hsecond]
  ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedRatio
