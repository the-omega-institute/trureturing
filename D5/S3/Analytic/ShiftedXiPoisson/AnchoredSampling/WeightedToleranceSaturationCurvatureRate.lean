/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSaturationCurvatureRate
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSaturationCurvatureRate
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.Slope]
   utility: none
   digest: The actual share curvature has a positive squared-defect rate at fixed scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceShareCurvature
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The squared phase defect normalizes the share curvature at the saturation tie. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped ContDiff Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturationCurvatureRate

open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedTransition (physicalDepth transformedCost)
open WeightedToleranceCrossover
  (allocationCost anchor critical criticalParameter critical_parameter discount discountDeriv
    endpointDeriv endpoint_deriv_sub outer sign_discount threshold)
open WeightedToleranceSaturation
  (allocation_attains_at_outer_endpoint anchorShareSaturationTolerance critical_derivative_formula
    critical_mem depth depth_le_one depth_mem phase_order physical_depth ratio_from_depth_legal
    transformed_derivative_strictMono transformed_slice_deriv transformedSlice
    weighted_anchor_share_saturation)
open WeightedToleranceShareCurvature
  (attained_stationary depthDiscount depthDiscount_smooth shareCost_smooth
    weighted_anchor_share_curvature)

noncomputable section

private theorem threshold_gt_one {t : ℝ} (ht : t ∈ Ioc 0 1) :
    1 < threshold (criticalParameter t) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hη : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨z, hz, hm⟩ := (allocation_attains_at_outer_endpoint zero_lt_one hη ht h₀).1
  obtain ⟨w, hw, hn⟩ := (allocation_attains_at_outer_endpoint zero_lt_one hη ht h₁).1
  obtain ⟨hcutoff, hs⟩ := weighted_anchor_share_saturation
  obtain ⟨T, _, _, hphase⟩ := hs 1 hη
  have hlt : z.1 < w.1 :=
    ((hphase zero_lt_one ht).2 h₀ h₁ zero_lt_one hz hw hm hn).2.2.2.mpr (Or.inr hcutoff.2)
  simpa only [one_pow, one_mul] using
    (phase_order zero_lt_one hη ht h₀ h₁ zero_lt_one hz hw hm hn).2.2.2.mp hlt

private theorem physical_critical {t : ℝ} (ht : t ∈ Ioc 0 1) :
    physicalDepth (depth t (critical t)) / t = critical t := by
  have hx := critical_mem ht
  rw [physical_depth ((mul_le_of_le_one_left hx.1.le ht.2).trans hx.2.le),
    mul_div_cancel_left₀ _ ht.1.ne']

private theorem critical_gradient {γ η t p : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η)
    (ht : t ∈ Ioc 0 1) (hp : p ∈ Icc 0 1) :
    let v := criticalParameter t
    let x := critical t
    let a := depth t x
    let C := (2 * (1 - a) / t) * ((8 - 2 * t) * γ * (1 - v ^ 2) / (1 - x) ^ 2)
    deriv (transformedSlice γ (γ * η ^ 3) t p) a =
      C * (1 - η ^ 3 * threshold v) := by
  dsimp only
  have hx := critical_mem ht
  have ha := depth_mem ht hx
  have hq : 0 ≤ γ * η ^ 3 := by positivity
  obtain ⟨hv, hv₂, he, _⟩ := critical_parameter ht
  have hv' : criticalParameter t ∈ Ioc 0 (5 / 7) :=
    ⟨hv, by nlinarith only [hv₂, sq_nonneg (criticalParameter t - 5 / 7)]⟩
  have hbase := critical_derivative_formula (γ := γ) (η := η) hv' hv₂
  dsimp only at hbase
  rw [← he] at hbase
  have hsub := endpoint_deriv_sub (γ := γ) (q := γ * η ^ 3) (t := t) (p₁ := 0) (p₂ := p) hx
  rw [(sign_discount ht hx).2.1.mpr rfl, mul_zero, sub_eq_zero] at hsub
  rw [(transformed_slice_deriv ht hp hq hγ.le ha).deriv, physical_critical ht, ← hsub, hbase]
  ring

private theorem ratio_derivative (t a : ℝ) :
    HasDerivAt (fun u => physicalDepth u / t) (2 * (1 - a) / t) a := by
  have h := hasDerivAt_id a
  convert (h.mul (h.const_sub 2)).div_const t using 1
  · rfl
  · simp only [id_eq]
    ring

private theorem discount_derivative {t x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (discount t) (discountDeriv t x) x := by
  have h := hasDerivAt_id x
  have hx0 : 4 * x ≠ 0 := mul_ne_zero (by norm_num) hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hcalc := ((hasDerivAt_const x t).div (h.const_mul 4) hx0).fun_add
    ((hasDerivAt_const x (outer t)).div (h.const_sub 1) hx1)
  convert (hcalc.const_mul (8 - 2 * t)).add_const (2 * t * anchor t) using 1
  · rfl
  · simp only [id_eq]
    unfold discountDeriv
    field_simp [hx.1.ne', hx1]
    ring

private theorem discount_derivative_increasing {t x : ℝ} (ht : t ∈ Ioc 0 1)
    (hx : x ∈ Ioo 0 1) :
    ∃ k > 0, HasDerivAt (discountDeriv t) k x := by
  have h := hasDerivAt_id x
  have hx0 : 4 * x ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hx.1.ne')
  have hx1 := pow_ne_zero 2 (sub_pos.mpr hx.2).ne'
  have hcalc := (((hasDerivAt_const x (outer t)).div ((h.const_sub 1).pow 2) hx1).fun_sub
    ((hasDerivAt_const x t).div ((h.pow 2).const_mul 4) hx0)).const_mul (8 - 2 * t)
  refine ⟨(8 - 2 * t) * (2 * outer t / (1 - x) ^ 3 + t / (2 * x ^ 3)), ?_, ?_⟩
  · have hA : 0 < 8 - 2 * t := by linarith [ht.2]
    have ho : 0 < outer t := by unfold outer; positivity
    have hg := sub_pos.mpr hx.2
    have hx0 := hx.1
    have ht0 := ht.1
    positivity
  · convert hcalc using 1
    · rfl
    · simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
      ring

private theorem critical_discount {t : ℝ} (ht : t ∈ Ioc 0 1) :
    let a := depth t (critical t)
    deriv (depthDiscount t) a = 0 ∧ 0 < deriv (deriv (depthDiscount t)) a := by
  dsimp only
  let a := depth t (critical t)
  let x := fun u => physicalDepth u / t
  let j := fun u => 2 * (1 - u) / t
  have ha := depth_mem ht (critical_mem ht)
  have he : deriv (depthDiscount t) =ᶠ[𝓝 a] fun u => discountDeriv t (x u) * j u := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with u hu
    exact ((discount_derivative (ratio_from_depth_legal ht hu)).comp u
      (ratio_derivative t u)).deriv
  have hx : x a = critical t := physical_critical ht
  have hz : discountDeriv t (x a) = 0 :=
    (sign_discount ht (ratio_from_depth_legal ht ha)).2.1.mpr hx
  obtain ⟨k, hk, hd⟩ := discount_derivative_increasing ht (ratio_from_depth_legal ht ha)
  have hj : DifferentiableAt ℝ j a := by dsimp [j]; fun_prop
  have hjpos : 0 < j a := div_pos (mul_pos (by norm_num)
    (sub_pos.mpr (ha.2.trans_le (depth_le_one _ _)))) ht.1
  refine ⟨by rw [he.eq_of_nhds, hz, zero_mul], ?_⟩
  have hxder : HasDerivAt x (j a) a := ratio_derivative t a
  have hdcomp : HasDerivAt (fun u => discountDeriv t (x u)) (k * j a) a :=
    (show HasDerivAt (discountDeriv t) k (x a) from hd).comp a hxder
  have hprod : HasDerivAt (fun u => discountDeriv t (x u) * j u)
      (k * j a * j a + discountDeriv t (x a) * deriv j a) a :=
    hdcomp.fun_mul hj.hasDerivAt
  rw [he.deriv_eq, hprod.deriv, hz, zero_mul, add_zero]
  exact mul_pos (mul_pos hk hjpos) hjpos

private theorem slice_affine (γ q t p u : ℝ) :
    transformedSlice γ (q * (1 - u)) t p =
      fun a => transformedSlice γ q t p a +
        u * (transformedSlice γ 0 t p a - transformedSlice γ q t p a) := by
  funext a
  dsimp [transformedSlice, transformedCost]
  ring

private theorem affine_gradient {γ q t p u a : ℝ} (ha : a ∈ Ioo 0 (depth t 1)) :
    deriv (transformedSlice γ (q * (1 - u)) t p) a =
      deriv (transformedSlice γ q t p) a +
        u * (deriv (transformedSlice γ 0 t p) a - deriv (transformedSlice γ q t p) a) := by
  rw [slice_affine]
  have hq := (shareCost_smooth (γ := γ) (q := q) (p := p) ha).differentiableAt (by simp)
  have h0 := (shareCost_smooth (γ := γ) (q := 0) (p := p) ha).differentiableAt (by simp)
  exact (hq.hasDerivAt.fun_add ((h0.hasDerivAt.fun_sub hq.hasDerivAt).const_mul u)).deriv

private theorem gradient_smooth {γ q t p a : ℝ} (ha : a ∈ Ioo 0 (depth t 1)) :
    ContDiffAt ℝ 1 (deriv (transformedSlice γ q t p)) a :=
  (shareCost_smooth ha).derivWithin (by simp)

private theorem affine_hessian {γ q t p u a : ℝ} (ha : a ∈ Ioo 0 (depth t 1)) :
    deriv (deriv (transformedSlice γ (q * (1 - u)) t p)) a =
      deriv (deriv (transformedSlice γ q t p)) a +
        u * (deriv (deriv (transformedSlice γ 0 t p)) a -
          deriv (deriv (transformedSlice γ q t p)) a) := by
  have he : deriv (transformedSlice γ (q * (1 - u)) t p) =ᶠ[𝓝 a]
      fun x => deriv (transformedSlice γ q t p) x +
        u * (deriv (transformedSlice γ 0 t p) x - deriv (transformedSlice γ q t p) x) := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with x hx
    exact affine_gradient hx
  have hq := (gradient_smooth (γ := γ) (q := q) (p := p) ha).differentiableAt_one
  have h0 := (gradient_smooth (γ := γ) (q := 0) (p := p) ha).differentiableAt_one
  rw [he.deriv_eq]
  exact (hq.hasDerivAt.fun_add ((h0.hasDerivAt.fun_sub hq.hasDerivAt).const_mul u)).deriv

private theorem hessian_continuous {γ q t p a : ℝ} (ha : a ∈ Ioo 0 (depth t 1)) :
    ContinuousAt (deriv (deriv (transformedSlice γ q t p))) a := by
  have h : ContDiffAt ℝ 1 (deriv (transformedSlice γ q t p)) a := gradient_smooth ha
  exact (h.derivWithin (m := 0) (by norm_num)).continuousAt

private theorem zero_depth_tendsto {ι : Type*} {l : Filter ι} {b c : ℝ}
    {G : ι → ℝ → ℝ} {g : ℝ → ℝ} {a : ι → ℝ}
    (hc : c ∈ Ioo 0 b) (hgc : g c = 0) (hg : StrictMonoOn g (Ioo 0 b))
    (hlim : ∀ x ∈ Ioo 0 b, Tendsto (fun i => G i x) l (𝓝 (g x)))
    (hzero : ∀ᶠ i in l, a i ∈ Ioo 0 b ∧ G i (a i) = 0 ∧ StrictMonoOn (G i) (Ioo 0 b)) :
    Tendsto a l (𝓝 c) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨y, hy, hyc⟩ := exists_between (max_lt hx hc.1)
    have hym : y ∈ Ioo 0 b := ⟨(le_max_right x 0).trans_lt hy, hyc.trans hc.2⟩
    have hgy := hg hym hc hyc
    rw [hgc] at hgy
    filter_upwards [hzero, (hlim y hym).eventually_lt_const hgy] with i hi hiy
    exact (le_max_left x 0).trans_lt (hy.trans
      ((hi.2.2.lt_iff_lt hym hi.1).mp (hi.2.1 ▸ hiy)))
  · intro x hx
    obtain ⟨y, hcy, hy⟩ := exists_between (lt_min hx hc.2)
    have hym : y ∈ Ioo 0 b := ⟨hc.1.trans hcy, hy.trans_le (min_le_right x b)⟩
    have hgy := hg hc hym hcy
    rw [hgc] at hgy
    filter_upwards [hzero, (hlim y hym).eventually_const_lt hgy] with i hi hiy
    exact ((hi.2.2.lt_iff_lt hi.1 hym).mp (hi.2.1 ▸ hiy)).trans
      (hy.trans_le (min_le_left x b))

/-- At each fixed scale the actual share curvature vanishes quadratically in the phase defect. -/
theorem weighted_anchor_share_saturation_curvature_rate {γ t : ℝ}
    (hγ : 0 < γ) (ht : t ∈ Ioc 0 1) :
    let readCost := fun input : ℝ × (ℝ × (ℝ × ℝ)) =>
      allocationCost γ input.1 t input.2.1 input.2.2
    let cost := fun η r z => readCost (η, r, z)
    ∀ (opt : ℝ → ℝ → ℝ × ℝ),
      (∀ η ∈ Ioc 0 1, ∀ r ∈ Ioo 0 1,
        opt η r ∈ legalRatios ∧ IsMinOn (cost η r) legalRatios (opt η r)) →
      ∀ p ∈ Ioo 0 1,
        let v := criticalParameter t
        let x := critical t
        let K := threshold v
        let η₀ := K⁻¹ ^ ((1 : ℝ) / 3)
        let q := fun η : ℝ => γ * η ^ 3
        let δ := fun η : ℝ => 1 - η ^ 3 * K
        let a := fun η => depth t (opt η p).1
        let a₀ := depth t x
        let F := fun η => transformedSlice γ (q η) t p
        let D := depthDiscount t
        let H₀ := deriv (deriv (F η₀)) a₀
        let C := (2 * (1 - a₀) / t) * ((8 - 2 * t) * γ * (1 - v ^ 2) / (1 - x) ^ 2)
        let m := fun η r => cost η r (opt η r)
        let L := 𝓝[Ioc 0 1 \ {η₀}] η₀
        let coefficient := (q η₀) ^ 2 * (C * deriv (deriv D) a₀) ^ 2 / H₀ ^ 3
        η₀ ∈ Ioo 0 1 ∧ δ η₀ = 0 ∧ a₀ ∈ Ioo 0 (depth t 1) ∧ a η₀ = a₀ ∧
          0 < H₀ ∧ 0 < coefficient ∧
          Tendsto (fun η => (a η - a₀) / δ η) L (𝓝 (-C / H₀)) ∧
          Tendsto (fun η => -deriv (deriv (m η)) p / (δ η) ^ 2) L (𝓝 coefficient) := by
  intro readCost cost opt hopt p hp v x K η₀ q δ a a₀ F D H₀ C m L coefficient
  change (∀ η ∈ Ioc 0 1, ∀ r ∈ Ioo 0 1,
    opt η r ∈ legalRatios ∧ IsMinOn (allocationCost γ η t r) legalRatios (opt η r)) at hopt
  have hp' := Ioo_subset_Icc_self hp
  have hK : 1 < K := threshold_gt_one ht
  have hK₀ := zero_lt_one.trans hK
  have hη₀ : η₀ ∈ Ioo 0 1 :=
    ⟨Real.rpow_pos_of_pos (inv_pos.mpr hK₀) _,
      Real.rpow_lt_one (inv_nonneg.mpr hK₀.le) (inv_lt_one_of_one_lt₀ hK) (by norm_num)⟩
  have hcube : η₀ ^ 3 = K⁻¹ := by
    simpa [η₀] using Real.rpow_inv_natCast_pow (inv_nonneg.mpr hK₀.le)
      (show (3 : ℕ) ≠ 0 by decide)
  have hδ₀ : δ η₀ = 0 := by simp [δ, hcube, hK₀.ne']
  have hq_affine (η : ℝ) : q η = q η₀ * (1 - δ η) := by
    dsimp [q, δ]
    rw [hcube]
    field_simp [hK₀.ne']
    ring
  have hq₀ : 0 < q η₀ := mul_pos hγ (pow_pos hη₀.1 3)
  have hlegal₀ : η₀ ∈ Ioc 0 1 := ⟨hη₀.1, hη₀.2.le⟩
  have ha₀ : a₀ ∈ Ioo 0 (depth t 1) := depth_mem ht (critical_mem ht)
  have hC : 0 < C := by
    have hj : 0 < 1 - a₀ := sub_pos.mpr (ha₀.2.trans_le (depth_le_one _ _))
    have hA : 0 < 8 - 2 * t := by linarith [ht.2]
    have hv : 0 < 1 - v ^ 2 := by linarith only [(critical_parameter ht).2.1]
    have hx : 0 < 1 - x := sub_pos.mpr (critical_mem ht).2
    have ht₀ := ht.1
    dsimp [C]
    positivity
  let G := fun η => deriv (F η)
  have hcritical (η : ℝ) (hη : 0 ≤ η) : G η a₀ = C * δ η :=
    critical_gradient hγ hη ht hp'
  have hG₀ : G η₀ a₀ = 0 := by rw [hcritical η₀ hη₀.1.le, hδ₀, mul_zero]
  have hstat (η : ℝ) (hη : η ∈ Ioc 0 1) : a η ∈ Ioo 0 (depth t 1) ∧ G η (a η) = 0 :=
    let h := attained_stationary hγ hη ht hp' (hopt η hη p hp).1 (hopt η hη p hp).2
    ⟨h.1, h.2.1⟩
  have hmono (η : ℝ) (hη : η ∈ Ioc 0 1) : StrictMonoOn (G η) (Ioo 0 (depth t 1)) :=
    transformed_derivative_strictMono ht hp' (mul_nonneg hγ.le (pow_nonneg hη.1.le 3)) hγ
  have hchosen : a η₀ = a₀ :=
    (hmono η₀ hlegal₀).injOn (hstat η₀ hlegal₀).1 ha₀ ((hstat η₀ hlegal₀).2.trans hG₀.symm)
  let H := fun η => deriv (G η)
  have hcurv (η : ℝ) (hη : η ∈ Ioc 0 1) :
      0 < H η (a η) ∧
        deriv (deriv (m η)) p = -((q η) ^ 2 * deriv D (a η) ^ 2) / H η (a η) := by
    have h := weighted_anchor_share_curvature hγ hη ht (opt η) (hopt η hη) p hp
    have hslice : F η = fun u => t ^ 3 *
        transformedCost (q η * p) (q η * (1 - p)) γ (u, 1 - Real.sqrt (1 - t)) := by
      funext u
      simp only [F, transformedSlice, depth, mul_one]
    have hdepth : a η = 1 - Real.sqrt (1 - t * (opt η p).1) := rfl
    change 0 < deriv (deriv (F η)) (a η) ∧
      deriv (deriv (m η)) p =
        -((q η) ^ 2 * deriv D (a η) ^ 2) / deriv (deriv (F η)) (a η)
    rw [hslice, hdepth]
    exact ⟨h.2.2.2.1, h.2.2.2.2.2.1.deriv⟩
  have hH₀ : 0 < H₀ := by
    have h := (hcurv η₀ hlegal₀).1
    rw [hchosen] at h
    exact h
  have hD : deriv D a₀ = 0 ∧ 0 < deriv (deriv D) a₀ := critical_discount ht
  let B := fun b => deriv (transformedSlice γ 0 t p) b - G η₀ b
  have hB₀ : B a₀ = C := by
    have he := hcritical 0 le_rfl
    change deriv (transformedSlice γ (γ * (0 : ℝ) ^ 3) t p) a₀ =
      C * (1 - (0 : ℝ) ^ 3 * K) at he
    norm_num at he
    simpa only [B, hG₀, sub_zero] using he
  have hBG (η u : ℝ) (hu : u ∈ Ioo 0 (depth t 1)) : G η u = G η₀ u + δ η * B u := by
    change deriv (transformedSlice γ (q η) t p) u = _
    rw [hq_affine]
    exact affine_gradient hu
  have hLlegal : ∀ᶠ η in L, η ∈ Ioc 0 1 \ {η₀} :=
    self_mem_nhdsWithin
  have hδ : Tendsto δ L (𝓝 0) := by
    have hd : ContinuousAt δ η₀ := by dsimp [δ]; fun_prop
    rw [← hδ₀]
    exact hd.continuousWithinAt
  have hδne (η : ℝ) (hη : η ∈ Ioc 0 1 \ {η₀}) : δ η ≠ 0 := by
    intro hz
    have he : η ^ 3 = η₀ ^ 3 := by
      rw [hcube, ← one_div, eq_div_iff hK₀.ne']
      change 1 - η ^ 3 * K = 0 at hz
      linarith only [hz]
    have hne : η ≠ η₀ := hη.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_pow_left₀ hlt hη.1.1.le (by decide : (3 : ℕ) ≠ 0)).ne he
    · exact (pow_lt_pow_left₀ hgt hη₀.1.le (by decide : (3 : ℕ) ≠ 0)).ne he.symm
  have ha : Tendsto a L (𝓝 a₀) := by
    refine zero_depth_tendsto (G := G) ha₀ hG₀ (hmono η₀ hlegal₀) ?_ ?_
    · intro b hb
      have hb' := (tendsto_const_nhds (x := G η₀ b)).add
        (hδ.mul (tendsto_const_nhds (x := B b)))
      simp only [zero_mul, add_zero] at hb'
      exact hb'.congr (fun η => (hBG η b hb).symm)
    · exact hLlegal.mono fun η hη => ⟨(hstat η hη.1).1, (hstat η hη.1).2, hmono η hη.1⟩
  have hap : Tendsto a L (𝓝[≠] a₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ha, hLlegal.mono fun η hη => ?_⟩
    intro he
    have hz := (hstat η hη.1).2
    rw [he, hcritical η hη.1.1.le] at hz
    exact (mul_ne_zero hC.ne' (hδne η hη)) hz
  have hH : Tendsto (fun η => H η (a η)) L (𝓝 H₀) := by
    have h₀ : ContinuousAt (H η₀) a₀ := hessian_continuous ha₀
    have hz : ContinuousAt (deriv (deriv (transformedSlice γ 0 t p))) a₀ :=
      hessian_continuous ha₀
    have hbase := h₀.tendsto.comp ha
    have htend := hbase.add (hδ.mul ((hz.tendsto.comp ha).sub hbase))
    change Tendsto _ L (𝓝 (H₀ + 0 * (_ - H₀))) at htend
    rw [zero_mul, add_zero] at htend
    apply htend.congr'
    filter_upwards [hLlegal] with η hη
    change _ = deriv (deriv (transformedSlice γ (q η) t p)) (a η)
    rw [hq_affine]
    exact (affine_hessian (hstat η hη.1).1).symm
  have hBs : Tendsto (fun η => B (a η)) L (𝓝 C) := by
    rw [← hB₀]
    have h0 : ContinuousAt (deriv (transformedSlice γ 0 t p)) a₀ :=
      (gradient_smooth ha₀).continuousAt
    have hq : ContinuousAt (G η₀) a₀ := (gradient_smooth ha₀).continuousAt
    exact (h0.sub hq).tendsto.comp ha
  have hGderiv : HasDerivAt (G η₀) H₀ a₀ :=
    (gradient_smooth ha₀).differentiableAt_one.hasDerivAt
  have hGs := hGderiv.tendsto_slope.comp hap
  have hmove : Tendsto (fun η => (a η - a₀) / δ η) L (𝓝 (-C / H₀)) := by
    apply (hBs.neg.div hGs hH₀.ne').congr'
    filter_upwards [hLlegal] with η hη
    have hz := (hstat η hη.1).2
    rw [hBG η (a η) (hstat η hη.1).1] at hz
    have ha_ne : a η ≠ a₀ := by
      intro he
      rw [he, hB₀, hG₀, zero_add] at hz
      exact (mul_ne_zero (hδne η hη) hC.ne') hz
    have hg_ne : G η₀ (a η) ≠ 0 := by
      intro he
      exact ha_ne ((hmono η₀ hlegal₀).injOn (hstat η hη.1).1 ha₀ (he.trans hG₀.symm))
    change -B (a η) / slope (G η₀) a₀ (a η) = _
    rw [slope_def_field, hG₀, sub_zero, div_div_eq_mul_div, div_eq_div_iff hg_ne (hδne η hη)]
    calc
      -B (a η) * (a η - a₀) * δ η = (a η - a₀) * -(δ η * B (a η)) := by ring
      _ = (a η - a₀) * G η₀ (a η) := by rw [show -(δ η * B (a η)) = G η₀ (a η) by linarith only [hz]]
  have hDs := ((depthDiscount_smooth ht ha₀).derivWithin
    (m := 1) (by simp)).differentiableAt_one.hasDerivAt.tendsto_slope.comp hap
  have hdiscount : Tendsto (fun η => deriv D (a η) / δ η) L
      (𝓝 (deriv (deriv D) a₀ * (-C / H₀))) := by
    apply (hDs.mul hmove).congr'
    filter_upwards [hap.eventually (self_mem_nhdsWithin (s := ({a₀} : Set ℝ)ᶜ))] with η hη
    have hn : a η - a₀ ≠ 0 := sub_ne_zero.mpr hη
    change slope (deriv D) a₀ (a η) * ((a η - a₀) / δ η) = _
    rw [slope_def_field, hD.1, sub_zero, div_mul_div_comm, mul_comm (a η - a₀) (δ η),
      mul_div_mul_right _ _ hn]
  have hq : Tendsto q L (𝓝 (q η₀)) := by
    have hc : ContinuousAt q η₀ := by dsimp [q]; fun_prop
    exact hc.continuousWithinAt
  have hcoefficient : 0 < coefficient := by
    dsimp only [coefficient]
    exact div_pos (mul_pos (pow_pos hq₀ _) (pow_pos (mul_pos hC hD.2) _)) (pow_pos hH₀ _)
  refine ⟨hη₀, hδ₀, ha₀, hchosen, hH₀, hcoefficient, hmove, ?_⟩
  have hlimit := ((hq.pow 2).mul (hdiscount.pow 2)).div hH hH₀.ne'
  have he : (q η₀) ^ 2 * (deriv (deriv D) a₀ * (-C / H₀)) ^ 2 / H₀ = coefficient := by
    dsimp only [coefficient]
    field_simp [hH₀.ne']
  rw [he] at hlimit
  apply hlimit.congr'
  filter_upwards [hLlegal] with η hη
  change (q η) ^ 2 * (deriv D (a η) / δ η) ^ 2 / H η (a η) = _
  simp only [(hcurv η hη.1).2, neg_div, neg_neg, div_pow]
  ring

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedToleranceSaturationCurvatureRate
