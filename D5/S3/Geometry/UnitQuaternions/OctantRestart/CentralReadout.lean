/- GID: D5/S3/Geometry/UnitQuaternions/OctantRestart/CentralReadout
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equality of central restart and fresh laws is equivalent to constant continuous illumination. -/

import D5.S3.Geometry.UnitQuaternions.OctantRestart.PlanarArea
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
Equality of central restart and fresh laws is equivalent to constant continuous illumination.

The author derives the area and restart laws in the research comment associated with
formalization request #1598.
-/

open Set MeasureTheory Filter
open scoped Pointwise Topology

namespace D5.S3.Geometry.UnitQuaternions.OctantRestart

theorem centeredScale_iterate (a : ℝ) (c z : ℝ × ℝ) (j : ℕ) :
    (centeredScale a c)^[j] z = centeredScale (a^j) c z := by
  induction j with
  | zero => simp [centeredScale]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [centeredScale, smul_smul, pow_succ']

private theorem central_restart_density_constant (a : ℝ)
    {S : Set (ℝ × ℝ)} {c : ℝ × ℝ} (w : (ℝ × ℝ) → ℝ) {k : ℝ}
    (hc : k ≠ 1 → c ∈ S)
    (ha : k = 1 → |a| < 1)
    (hw : k = 1 → a ≠ 0 → ContinuousWithinAt w S c)
    (hnonzero : k ≠ 1 → w c ≠ 0)
    (hmaps : k = 1 → a ≠ 0 → MapsTo (centeredScale a c) S S) :
    (∀ z ∈ S, w (centeredScale a c z) = k * w z) ↔
      k = 1 ∧ ∀ z ∈ S, w z = w c := by
  have hfixed : centeredScale a c c = c := by simp [centeredScale]
  by_cases hk : k = 1
  · refine ⟨?_, ?_⟩
    · intro h
      refine ⟨hk, ?_⟩
      intro z hz
      by_cases ha0 : a = 0
      · simpa [ha0, centeredScale, hk] using (h z hz).symm
      · have hmap := hmaps hk ha0
        have hmem (j : ℕ) : (centeredScale a c)^[j] z ∈ S := by
          induction j with
          | zero => exact hz
          | succ j ih => rw [Function.iterate_succ_apply']; exact hmap ih
        have heq (j : ℕ) : w ((centeredScale a c)^[j] z) = w z := by
          induction j with
          | zero => rfl
          | succ j ih => rw [Function.iterate_succ_apply', h _ (hmem j), hk, one_mul, ih]
        have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (ha hk)
        have hiter : Tendsto (fun j : ℕ => (centeredScale a c)^[j] z) atTop (𝓝 c) := by
          have hconst : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
          have h' := hconst.add (hp.smul_const (z-c))
          simpa only [centeredScale_iterate, centeredScale, zero_smul, add_zero] using h'
        have hwithin : Tendsto (fun j : ℕ => (centeredScale a c)^[j] z) atTop (𝓝[S] c) :=
          tendsto_nhdsWithin_iff.mpr ⟨hiter, Eventually.of_forall hmem⟩
        have hwc := (hw hk ha0).tendsto.comp hwithin
        have hwz : Tendsto (fun j : ℕ => w ((centeredScale a c)^[j] z)) atTop (𝓝 (w z)) := by
          simpa only [heq] using (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => w z) atTop (𝓝 (w z)))
        exact tendsto_nhds_unique hwz hwc
    · rintro ⟨rfl, h⟩ z hz
      by_cases ha0 : a = 0
      · simpa [ha0, centeredScale, one_mul] using (h z hz).symm
      · rw [h _ (hmaps rfl ha0 hz), h z hz, one_mul]
  · constructor
    · intro h
      have hh := h c (hc hk)
      rw [hfixed] at hh
      exact (hk (mul_right_cancel₀ (hnonzero hk) (hh.symm.trans (one_mul (w c)).symm))).elim
    · exact fun h => (hk h.1).elim

private theorem planarCap_denseInterior : planarCap 1 ⊆ closure (interior (planarCap 1)) := by
  have hv : Convex ℝ (planarCap 1) := by
    intro x hx y hy a b ha hb hab
    have hx₀ : 0 ≤ x.1 := hx.1
    have hx₁ : 0 ≤ x.2 := hx.2.1
    have hy₀ : 0 ≤ y.1 := hy.1
    have hy₁ : 0 ≤ y.2 := hy.2.1
    refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ a*x.1+b*y.1
      positivity
    · change 0 ≤ a*x.2+b*y.2
      positivity
    · change a*x.1+b*y.1+(a*x.2+b*y.2) ≤ 1
      nlinarith only [mul_le_mul_of_nonneg_left hx.2.2 ha,
        mul_le_mul_of_nonneg_left hy.2.2 hb, hab]
  have hs : (Ioo (0 : ℝ) (1/2) ×ˢ Ioo (0 : ℝ) (1/2)) ⊆ planarCap 1 := by
    intro z hz
    exact ⟨hz.1.1.le, hz.2.1.le, by linarith only [hz.1.2, hz.2.2]⟩
  have hne : (interior (planarCap 1)).Nonempty :=
    ⟨(1/4,1/4), interior_maximal hs (isOpen_Ioo.prod isOpen_Ioo) (by norm_num)⟩
  rw [hv.closure_interior_eq_closure_of_nonempty_interior hne]
  exact subset_closure

private theorem continuous_eq_of_integrals {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (planarCap 1)) (hg : ContinuousOn g (planarCap 1))
    (h : ∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ planarCap 1 →
      (∫ z in E, f z ∂planarArea) = ∫ z in E, g z ∂planarArea) :
    EqOn f g (planarCap 1) := by
  let μ := planarArea.restrict (planarCap 1)
  have hfi : Integrable f μ := hf.integrableOn_compact isCompact_planarCap_unit
  have hgi : Integrable g μ := hg.integrableOn_compact isCompact_planarCap_unit
  have hae : f =ᵐ[μ] g := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq f g hfi hgi
    intro E hE _
    change (∫ z, f z ∂μ.restrict E) = ∫ z, g z ∂μ.restrict E
    simp only [μ, Measure.restrict_restrict hE]
    exact h _ (hE.inter (isClosed_planarCap _).measurableSet) inter_subset_right
  exact Measure.eqOn_of_ae_eq hae hf hg planarCap_denseInterior

private theorem barycenter_mem : restartBarycenter ∈ planarCap 1 := by norm_num [restartBarycenter, planarCap]

private theorem central_step_maps : MapsTo (centeredScale (-1/2) restartBarycenter) (planarCap 1) (planarCap 1) := by
  intro z hz
  have h₁ := hz.1
  have h₂ := hz.2.1
  have hsum := hz.2.2
  refine ⟨?_, ?_, ?_⟩ <;>
    dsimp [centeredScale, restartBarycenter] <;>
    norm_num <;> linarith only [h₁, h₂, hsum]

private theorem central_iterate_maps (r : ℕ) :
    MapsTo (centeredScale ((-1/2)^r) restartBarycenter) (planarCap 1) (planarCap 1) := by
  intro z hz
  rw [← centeredScale_iterate]
  induction r with
  | zero => exact hz
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact central_step_maps ih

private theorem affine_image_integral (a : ℝ) (ha : a ≠ 0)
    (w : ℝ × ℝ → ℝ) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    (∫ z in centeredScale a restartBarycenter '' E, w z ∂planarArea) =
      a^2 * ∫ z in E, w (centeredScale a restartBarycenter z) ∂planarArea := by
  let L := a • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hd (x : ℝ × ℝ) :
      HasFDerivWithinAt (centeredScale a restartBarycenter) L E x := by
    have hi : HasFDerivAt (fun y : ℝ × ℝ => y) (ContinuousLinearMap.id ℝ _) x :=
      hasFDerivAt_id x
    have h := (((hi.sub_const restartBarycenter).const_smul a).const_add restartBarycenter)
    exact h.hasFDerivWithinAt
  have hinj : Function.Injective (centeredScale a restartBarycenter) := by
    intro u v h
    unfold centeredScale at h
    have huv := add_left_cancel h
    have hsame := congrArg (fun z : ℝ × ℝ => a⁻¹ • z) huv
    have hdiff : u - restartBarycenter = v - restartBarycenter := by
      simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using hsame
    simpa only [sub_add_cancel] using congrArg (· + restartBarycenter) hdiff
  have heq :=
    integral_image_eq_integral_abs_det_fderiv_smul planarArea hE (fun x _ => hd x) hinj.injOn w
  have hdet : L.det = a^2 := by
    change LinearMap.det (a • LinearMap.id (R := ℝ) (M := ℝ × ℝ)) = _
    simp [LinearMap.det_smul, Module.finrank_prod]
  simpa only [hdet, abs_of_nonneg (sq_nonneg a), smul_eq_mul, integral_const_mul] using heq

private theorem cap_integral_pos (w : ℝ × ℝ → ℝ) (hw : ContinuousOn w (planarCap 1))
    (hn : ∀ z ∈ planarCap 1, 0 ≤ w z) (hc : 0 < w restartBarycenter) :
    0 < ∫ z in planarCap 1, w z ∂planarArea := by
  have hm := (isClosed_planarCap 1).measurableSet
  have hnonnegative := setIntegral_nonneg (μ := planarArea) hm hn
  by_contra! h
  have h0 := le_antisymm h hnonnegative
  have he : EqOn w (fun _ => 0) (planarCap 1) := by
    apply continuous_eq_of_integrals hw continuousOn_const
    intro E hE hsub
    rw [integral_zero]
    apply le_antisymm
    · have hnonneg : 0 ≤ᵐ[planarArea.restrict (planarCap 1)] w :=
        (ae_restrict_mem hm).mono hn
      exact (setIntegral_mono_set (hw.integrableOn_compact isCompact_planarCap_unit)
        hnonneg (Eventually.of_forall hsub)).trans_eq h0
    · exact setIntegral_nonneg hE (fun z hz => hn z (hsub hz))
  exact hc.ne' (he barycenter_mem)

theorem central_restart_law_iff_constant (r : ℕ) (hr : 0 < r)
    (w : ℝ × ℝ → ℝ) (hw : ContinuousOn w (planarCap 1))
    (hn : ∀ z ∈ planarCap 1, 0 ≤ w z) (hc : 0 < w restartBarycenter) :
    let f := oppositeEdgeCentralProjective r
    (∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ planarCap 1 →
      (∫ z in f '' E, w z ∂planarArea) / (∫ z in f '' planarCap 1, w z ∂planarArea) =
      (∫ z in E, w z ∂planarArea) / (∫ z in planarCap 1, w z ∂planarArea)) ↔
      ∀ z ∈ planarCap 1, w z = w restartBarycenter := by
  simp only [central_projective_map]
  let a : ℝ := (-1/2)^r
  let f := centeredScale a restartBarycenter
  let S := planarCap 1
  let T := ∫ z in S, w z ∂planarArea
  let M := ∫ z in f '' S, w z ∂planarArea
  change (∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ S →
      (∫ z in f '' E, w z ∂planarArea) / M = (∫ z in E, w z ∂planarArea) / T) ↔
    ∀ z ∈ S, w z = w restartBarycenter
  have ha : a ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm := (isClosed_planarCap 1).measurableSet
  have hmaps : MapsTo f S S := central_iterate_maps r
  have hf : Continuous f := by unfold f centeredScale; fun_prop
  have hcomp : ContinuousOn (fun z => w (f z)) S := hw.comp hf.continuousOn hmaps
  have hcF : 0 < w (f restartBarycenter) := by simpa [f, centeredScale] using hc
  have hT := cap_integral_pos w hw hn hc
  have hM : 0 < M := by
    change 0 < ∫ z in centeredScale a restartBarycenter '' S, w z ∂planarArea
    rw [affine_image_integral a ha w hm]
    exact mul_pos (sq_pos_of_ne_zero ha)
      (cap_integral_pos _ hcomp (fun z hz => hn _ (hmaps hz)) hcF)
  constructor
  · intro h
    let k := M / (T*a^2)
    have hconst : ContinuousOn (fun z => k * w z) S := continuousOn_const.mul hw
    have he : EqOn (fun z => w (f z)) (fun z => k * w z) S := by
      refine continuous_eq_of_integrals hcomp hconst ?_
      intro E hE hsub
      have hread := h E hE hsub
      change (∫ z in centeredScale a restartBarycenter '' E, w z ∂planarArea) / M =
        (∫ z in E, w z ∂planarArea) / T at hread
      rw [affine_image_integral a ha w hE] at hread
      have hcross := (div_eq_div_iff hM.ne' hT.ne').mp hread
      rw [integral_const_mul]
      change (∫ z in E, w (centeredScale a restartBarycenter z) ∂planarArea) =
        M / (T*a^2) * (∫ z in E, w z ∂planarArea)
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff (mul_ne_zero hT.ne' (pow_ne_zero _ ha))).mpr
      calc
        _ = (a^2 * ∫ z in E, w (centeredScale a restartBarycenter z) ∂planarArea) * T := by ring
        _ = (∫ z in E, w z ∂planarArea) * M := hcross
        _ = _ := mul_comm _ _
    have hac : |a| < 1 := by
      rw [show a = (-1/2 : ℝ)^r by rfl, abs_pow]
      apply pow_lt_one₀ _ _ hr.ne'
      · positivity
      · norm_num
    exact ((central_restart_density_constant a w (fun _ => barycenter_mem)
      (fun _ => hac) (fun _ _ => hw _ barycenter_mem) (fun _ => hc.ne')
      (fun _ _ => hmaps)).mp he).2
  · intro h E hE hsub
    have hSame (G : Set (ℝ × ℝ)) (hG : MeasurableSet G) (hGS : G ⊆ S) :
        (∫ z in G, w (f z) ∂planarArea) = ∫ z in G, w z ∂planarArea :=
      setIntegral_congr_fun hG fun z hz => (h _ (hmaps (hGS hz))).trans (h _ (hGS hz)).symm
    have hden : M = a^2*T := by
      change (∫ z in centeredScale a restartBarycenter '' S, w z ∂planarArea) = a^2*T
      rw [affine_image_integral a ha w hm, hSame S hm Subset.rfl]
    change (∫ z in centeredScale a restartBarycenter '' E, w z ∂planarArea) / M =
      (∫ z in E, w z ∂planarArea) / T
    rw [affine_image_integral a ha w hE, hSame E hE hsub, hden,
      mul_div_mul_left _ _ (pow_ne_zero _ ha)]

end D5.S3.Geometry.UnitQuaternions.OctantRestart
