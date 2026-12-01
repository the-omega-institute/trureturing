import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
UNCOMPILED source-only draft. No Lean invocation or kernel acceptance is claimed.

The two public statements retain local integrability on `[1, infinity)` and
`f =o[atTop] (fun x : Real => x ^ a)`, for arbitrary real `a` and complex `f`.
Integrability for every positive damping parameter is proved before the boundary
limit. The finite part uses `(1,R]` and the tail uses `(R,infinity)`, so their
union is exactly `(1,infinity)` and they are actually disjoint.

The mathematical design follows step 8 of the supplied advisory Pro derivation.
This file does not reproduce Mellin open-domain differentiability machinery.
-/

open MeasureTheory Set Filter Asymptotics
open scoped Topology

noncomputable section

namespace MellinBoundaryAbelian

private lemma locallyIntegrableOn_norm_mul_rpow
    {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici (1 : ℝ)) volume) (b : ℝ) :
    LocallyIntegrableOn (fun x : ℝ => ‖f x‖ * x ^ b) (Ici (1 : ℝ)) volume := by
  have hweight : ContinuousOn (fun x : ℝ => x ^ b) (Ici (1 : ℝ)) :=
    continuousOn_of_forall_continuousAt fun x hx =>
      Real.continuousAt_rpow_const x b (Or.inl (ne_of_gt (zero_lt_one.trans_le hx)))
  exact hf.norm.mul_continuousOn hweight isClosed_Ici.isLocallyClosed

private lemma integrableOn_norm_mul_rpow_Ioc
    {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici (1 : ℝ)) volume) (b R : ℝ) :
    IntegrableOn (fun x : ℝ => ‖f x‖ * x ^ b) (Ioc (1 : ℝ) R) volume := by
  have hcc : IntegrableOn (fun x : ℝ => ‖f x‖ * x ^ b) (Icc (1 : ℝ) R) volume :=
    (locallyIntegrableOn_norm_mul_rpow hf b).integrableOn_compact_subset
      (fun _ hx => hx.1) isCompact_Icc
  exact hcc.mono_set Ioc_subset_Icc_self

private lemma exists_norm_le_rpow_tail
    {f : ℝ → ℂ} {a : ℝ} (hf : f =o[atTop] (fun x : ℝ => x ^ a))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, R ≤ x → ‖f x‖ ≤ ε * x ^ a := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hf.bound hε)
  have hmax : ∀ x : ℝ, max 1 R₀ ≤ x → ‖f x‖ ≤ ε * x ^ a := by
    intro x hx
    have hxpos : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hxpos.le a)]
      using hR₀ x ((le_max_right _ _).trans hx)
  exact ⟨max 1 R₀, le_max_left _ _, hmax⟩

private lemma weighted_norm_le_tail
    {f : ℝ → ℂ} {a ε δ x : ℝ} (hx : 0 < x) (hf : ‖f x‖ ≤ ε * x ^ a) :
    ‖f x‖ * x ^ (-a - δ - 1) ≤ ε * x ^ (-δ - 1) := by
  calc
    ‖f x‖ * x ^ (-a - δ - 1) ≤ (ε * x ^ a) * x ^ (-a - δ - 1) :=
      mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg hx.le _)
    _ = ε * x ^ (-δ - 1) := by
      rw [mul_assoc, ← Real.rpow_add hx,
        show a + (-a - δ - 1) = -δ - 1 by ring]

/-- Absolute integrability of the damped absolute Mellin integrand, for every
positive damping parameter. This is established by compact integrability and an
integrable power majorant, independently of any integral evaluation. -/
theorem integrableOn_norm_mul_rpow
    {f : ℝ → ℂ} {a δ : ℝ}
    (hlocal : LocallyIntegrableOn f (Ici (1 : ℝ)) volume)
    (hsmall : f =o[atTop] (fun x : ℝ => x ^ a)) (hδ : 0 < δ) :
    IntegrableOn (fun x : ℝ => ‖f x‖ * x ^ (-a - δ - 1))
      (Ioi (1 : ℝ)) volume := by
  obtain ⟨R, hR, hbound⟩ := exists_norm_le_rpow_tail hsmall (by norm_num : (0 : ℝ) < 1)
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hhead := integrableOn_norm_mul_rpow_Ioc hlocal (-a - δ - 1) R
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => ‖f x‖ * x ^ (-a - δ - 1)) (volume.restrict (Ioi R)) :=
    ((locallyIntegrableOn_norm_mul_rpow hlocal (-a - δ - 1)).mono_set
      (show Ioi R ⊆ Ici (1 : ℝ) from fun _ hx => hR.trans hx.le)).aestronglyMeasurable
  have htail : IntegrableOn (fun x : ℝ => ‖f x‖ * x ^ (-a - δ - 1))
      (Ioi R) volume := by
    apply (integrableOn_Ioi_rpow_of_lt (a := -δ - 1) (by linarith) hRpos).mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := hRpos.trans hx
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hxpos.le _))]
    simpa only [one_mul] using weighted_norm_le_tail hxpos (hbound x hx.le)
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  exact hhead.union htail

private lemma integral_weighted_norm_nonneg (f : ℝ → ℂ) (a δ : ℝ) :
    0 ≤ ∫ x in Ioi (1 : ℝ), ‖f x‖ * x ^ (-a - δ - 1) ∂volume := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans hx).le _)

/-- The absolute Abelian boundary estimate: small-o growth forces the positively
damped absolute Mellin integral, multiplied by the damping parameter, to tend to
zero from the right. No integral at the undamped boundary is assumed. -/
theorem tendsto_mul_integral_norm_rpow_zero
    {f : ℝ → ℂ} {a : ℝ}
    (hlocal : LocallyIntegrableOn f (Ici (1 : ℝ)) volume)
    (hsmall : f =o[atTop] (fun x : ℝ => x ^ a)) :
    Tendsto
      (fun δ : ℝ => δ * ∫ x in Ioi (1 : ℝ), ‖f x‖ * x ^ (-a - δ - 1) ∂volume)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (0 : ℝ)) := by
  -- Obtain true integrability uniformly as a statement for every δ > 0,
  -- before using monotonicity or an additive decomposition of the integrals.
  have hint : ∀ δ : ℝ, 0 < δ →
      IntegrableOn (fun x : ℝ => ‖f x‖ * x ^ (-a - δ - 1)) (Ioi (1 : ℝ)) volume :=
    fun _ hδ => integrableOn_norm_mul_rpow hlocal hsmall hδ
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hb.trans_le
      (mul_nonneg hδ.le (integral_weighted_norm_nonneg f a δ))
  · intro b hb
    obtain ⟨R, hR, hbound⟩ := exists_norm_le_rpow_tail hsmall (half_pos hb)
    have hRpos : 0 < R := zero_lt_one.trans_le hR
    let C : ℝ := ∫ x in Ioc (1 : ℝ) R, ‖f x‖ * x ^ (-a - 1) ∂volume
    have hbase := integrableOn_norm_mul_rpow_Ioc hlocal (-a - 1) R
    have hestimate : ∀ δ : ℝ, 0 < δ →
        δ * (∫ x in Ioi (1 : ℝ), ‖f x‖ * x ^ (-a - δ - 1) ∂volume)
          ≤ δ * C + b / 2 := by
      intro δ hδ
      have hfull := hint δ hδ
      have hhead : IntegrableOn (fun x : ℝ => ‖f x‖ * x ^ (-a - δ - 1))
          (Ioc (1 : ℝ) R) volume := hfull.mono_set Ioc_subset_Ioi_self
      have htail : IntegrableOn (fun x : ℝ => ‖f x‖ * x ^ (-a - δ - 1))
          (Ioi R) volume := hfull.mono_set (Ioi_subset_Ioi hR)
      have hhead_le :
          (∫ x in Ioc (1 : ℝ) R, ‖f x‖ * x ^ (-a - δ - 1) ∂volume) ≤ C := by
        apply setIntegral_mono_on hhead hbase measurableSet_Ioc
        intro x hx
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx.1.le (by linarith)) (norm_nonneg _)
      have hpower : IntegrableOn (fun x : ℝ => x ^ (-δ - 1)) (Ioi R) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hRpos
      have htail_le :
          (∫ x in Ioi R, ‖f x‖ * x ^ (-a - δ - 1) ∂volume)
            ≤ (b / 2) * (∫ x in Ioi R, x ^ (-δ - 1) ∂volume) := by
        rw [← integral_const_mul]
        apply setIntegral_mono_on htail (hpower.const_mul (b / 2)) measurableSet_Ioi
        intro x hx
        exact weighted_norm_le_tail (hRpos.trans hx) (hbound x hx.le)
      have hpower_value : (∫ x in Ioi R, x ^ (-δ - 1) ∂volume) = R ^ (-δ) / δ := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hRpos]
        rw [show -δ - 1 + 1 = -δ by ring]
        exact neg_div_neg_eq _ _
      have htail_scaled :
          δ * (∫ x in Ioi R, ‖f x‖ * x ^ (-a - δ - 1) ∂volume) ≤ b / 2 := by
        calc
          δ * (∫ x in Ioi R, ‖f x‖ * x ^ (-a - δ - 1) ∂volume)
              ≤ δ * ((b / 2) * (R ^ (-δ) / δ)) := by
                simpa only [hpower_value] using mul_le_mul_of_nonneg_left htail_le hδ.le
          _ = (b / 2) * R ^ (-δ) := by
            calc
              δ * ((b / 2) * (R ^ (-δ) / δ)) =
                  (b / 2) * R ^ (-δ) * (δ / δ) := by ring
              _ = (b / 2) * R ^ (-δ) := by rw [div_self hδ.ne', mul_one]
          _ ≤ b / 2 := by
            have hpow_le : R ^ (-δ) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hpow_le (half_pos hb).le
      have hsplit :
          (∫ x in Ioi (1 : ℝ), ‖f x‖ * x ^ (-a - δ - 1) ∂volume) =
            (∫ x in Ioc (1 : ℝ) R, ‖f x‖ * x ^ (-a - δ - 1) ∂volume) +
            (∫ x in Ioi R, ‖f x‖ * x ^ (-a - δ - 1) ∂volume) := by
        rw [← Ioc_union_Ioi_eq_Ioi hR]
        exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hhead htail
      rw [hsplit, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left hhead_le hδ.le) htail_scaled
    have hlimC : Tendsto (fun δ : ℝ => δ * C)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (0 : ℝ)) := by
      have ht : Tendsto (fun δ : ℝ => δ * C) (nhds (0 : ℝ)) (nhds (0 * C)) :=
        tendsto_id.mul_const C
      simpa only [zero_mul] using ht.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,
      hlimC.eventually (eventually_lt_nhds (half_pos hb))] with δ hδ hδC
    have hupper := hestimate δ hδ
    linarith

end MellinBoundaryAbelian
