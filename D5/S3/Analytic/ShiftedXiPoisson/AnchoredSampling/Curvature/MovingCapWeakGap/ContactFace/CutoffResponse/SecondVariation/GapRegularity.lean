/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/GapRegularity
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The smooth stationary gap quotient from a derivative average. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CompactIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Tactic

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.GapRegularity

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CompactIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scaled_increment_eq_derivative_average {f : E → ℝ} {x q : E} {d : ℝ}
    (hd : d ≠ 0) (hSmooth : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (x+s • (d • q))) :
    (f (x+d • q)-f x)/d = ∫ s in (0:ℝ)..1, fderiv ℝ f (x+s • (d • q)) q := by
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv
    (n := 0) (f := f) (x := x) (y := d • q) hSmooth
  simp only [Nat.zero_add,Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,
    pow_zero,iteratedFDeriv_zero_apply,smul_eq_mul] at hTaylor
  rw [hTaylor, add_sub_cancel_left]
  change (∫ s in (0:ℝ)..1,
    (iteratedFDeriv ℝ 1 f (x+s • (d • q))) (fun _ => d • q))/d = _
  simp_rw [iteratedFDeriv_one_apply,ContinuousLinearMap.map_smul,smul_eq_mul,
    intervalIntegral.integral_const_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ hd]


private theorem contact_gap_eq_derivative_average
    {k : ℝ} {G : ℝ × ℝ → ℝ} {W : ℝ → ℝ}
    (hG : ContDiffAt ℝ 2 G (0,k)) (hW : ContinuousAt W 0) (hW₀ : W 0 = k)
    (hZero : ∀ᶠ t in 𝓝 0, G (t,W t) = 0) :
    let e : ℝ × ℝ := (0,1)
    ∀ᶠ p in 𝓝 (0,k), p.2 ≠ W p.1 →
      G p/(p.2-W p.1) = ∫ s in (0:ℝ)..1,
        fderiv ℝ G ((p.1,W p.1) + s • ((p.2-W p.1) • e)) e := by
  intro e
  let b : ℝ × ℝ := (0,k)
  let path (r : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
    (r.1.1,W r.1.1) + r.2 • ((r.1.2-W r.1.1) • e)
  have hb (s : ℝ) : path (b,s) = b := by simp [path,b,hW₀]
  have hc (s : ℝ) : ContinuousAt path (b,s) := by
    have hp : ContinuousAt (fun r : (ℝ × ℝ) × ℝ => r.1.1) (b,s) := by fun_prop
    have hw : ContinuousAt (fun r : (ℝ × ℝ) × ℝ => W r.1.1) (b,s) :=
      hW.comp_of_eq hp rfl
    unfold path
    fun_prop (disch := assumption)
  have hN (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ∀ᶠ r in 𝓝 (b,s), ContDiffAt ℝ 2 G (path r) :=
    (hc s).eventually (by rw [hb]; exact hG.eventually (by norm_num))
  let N : Set ((ℝ × ℝ) × ℝ) := {r | ContDiffAt ℝ 2 G (path r)}
  have hTube : N ∈ (𝓝 b) ×ˢ (𝓝ˢ (Icc (0:ℝ) 1)) :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall (fun s hs => by
      rw [← nhds_prod_eq]
      exact hN s hs)
  rcases mem_prod_iff.mp hTube with ⟨U,hU,V,hV,hUV⟩
  have hV' : Icc (0:ℝ) 1 ⊆ V := subset_of_mem_nhdsSet hV
  have ht : Tendsto Prod.fst (𝓝 b) (𝓝 0) := continuous_fst.continuousAt
  filter_upwards [hU, ht.eventually hZero] with p hp hz
  intro hd
  have hSmooth (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ContDiffAt ℝ 1 G ((p.1,W p.1) + s • ((p.2-W p.1) • e)) :=
    by
      have hLocal : (p,s) ∈ N := hUV ⟨hp,hV' hs⟩
      change ContDiffAt ℝ 2 G (path (p,s)) at hLocal
      exact hLocal.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have h := scaled_increment_eq_derivative_average (f := G) (x := (p.1,W p.1))
    (q := e) (d := p.2-W p.1) (sub_ne_zero.mpr hd) hSmooth
  have hend : (p.1,W p.1) + (p.2-W p.1) • e = p := by
    ext <;> simp [e,sub_eq_add_neg]
  rw [hend,hz,sub_zero] at h
  exact h

theorem contact_gap_ratio_extension
    {n : WithTop ℕ∞} (hn : n = 1 ∨ n = 2)
    {k : ℝ} {G : ℝ × ℝ → ℝ} {W : ℝ → ℝ}
    (hG : ContDiffAt ℝ (n+1) G (0,k)) (hW : ContDiffAt ℝ n W 0) (hW₀ : W 0 = k)
    (hZero : ∀ᶠ t in 𝓝 0, G (t,W t) = 0) :
    ∃ τ : ℝ × ℝ → ℝ, ContDiffAt ℝ n τ (0,k) ∧
      τ (0,k) = fderiv ℝ G (0,k) (0,1) ∧
      ∀ᶠ p in 𝓝 (0,k), p.2 ≠ W p.1 → G p/(p.2-W p.1) = τ p := by
  let b : ℝ × ℝ := (0,k)
  let e : ℝ × ℝ := (0,1)
  let path (r : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
    (r.1.1,W r.1.1) + r.2 • ((r.1.2-W r.1.1) • e)
  let τ (p : ℝ × ℝ) := ∫ s in (0:ℝ)..1, (fderiv ℝ G (path (p,s))) e
  have hb (s : ℝ) : path (b,s) = b := by simp [path,b,hW₀]
  have hc (s : ℝ) : ContDiffAt ℝ n path (b,s) := by
    have hp : ContDiffAt ℝ n (fun r : (ℝ × ℝ) × ℝ => r.1.1) (b,s) := by fun_prop
    have hw : ContDiffAt ℝ n (fun r : (ℝ × ℝ) × ℝ => W r.1.1) (b,s) := hW.comp (b,s) hp
    unfold path
    fun_prop (disch := assumption)
  have hIntegrand (s : ℝ) : ContDiffAt ℝ n
      (fun r : (ℝ × ℝ) × ℝ => fderiv ℝ G (path r) e) (b,s) := by
    have hs : ContDiffAt ℝ n (fderiv ℝ G) (path (b,s)) := by
      rw [hb]
      exact hG.fderiv_right le_rfl
    exact (hs.comp _ (hc s)).clm_apply contDiffAt_const
  refine ⟨τ,?_,by simp [τ,hb,b,e],?_⟩
  · rcases hn with h | h
    · rw [h] at hIntegrand ⊢
      have hAverage := contDiffAt_compact_general_average_of_joint
        (μ := volume.restrict (Icc (0:ℝ) 1)) isCompact_Icc measurableSet_Icc
        (ae_restrict_mem measurableSet_Icc) (fun s _ => hIntegrand s)
      simpa only [τ, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
        integral_Icc_eq_integral_Ioc] using hAverage.1
    · rw [h] at hIntegrand ⊢
      exact contDiffAt_two_interval_average_of_joint fun s _ => hIntegrand s
  · have hOrder : (2 : WithTop ℕ∞) ≤ n+1 := by rcases hn with rfl | rfl <;> norm_num
    exact contact_gap_eq_derivative_average (hG.of_le hOrder) hW.continuousAt hW₀ hZero

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.GapRegularity
