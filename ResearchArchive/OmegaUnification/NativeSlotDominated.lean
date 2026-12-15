import NativeSlotCount
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace NativeSlotDominated
open Real Filter Set MeasureTheory NativeSlotCount
open scoped Topology
noncomputable section

def slope (x t : ℝ) := (sin (x*t) - 2*((1-cos (x*t))/(x*t)))/t^2

theorem linear (u : ℝ) : |1-cos u| ≤ |u| := by
  have r := Real.cos_two_mul_eq_one_sub (u/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at r
  rw [r,abs_of_nonneg (by nlinarith [sq_nonneg (sin (u/2))] : 0 ≤ 1-(1-2*sin (u/2)^2))]
  have a := mul_le_mul (abs_sin_le_one (u/2)) (Real.abs_sin_le_abs (x := u/2))
    (abs_nonneg _) zero_le_one
  rw [← sq,sq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  linarith

theorem bound (x t : ℝ) : |slope x t| ≤ 3/t^2 := by
  unfold slope
  rw [abs_div,abs_of_nonneg (sq_nonneg t)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sin_le_one (x*t),div_le_one_of_le₀ (linear (x*t)) (abs_nonneg _)]

theorem small (t : ℝ) (p : 0 < t) : Tendsto (fun x => slope x t) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.hasDerivAt_cos 0).tendsto_slope_zero_right
  simp at h
  have r : Tendsto (fun x : ℝ => x*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const t
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos hx p
  have s := Real.continuous_sin.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp r).1
  have u := (s.add ((h.comp r).const_mul 2)).div_const (t^2)
  simp only [sin_zero,mul_zero,add_zero,zero_div] at u
  apply u.congr'
  filter_upwards with x
  simp only [Function.comp_apply,slope]
  ring

theorem envelope (B K t : ℝ) (b : 0 ≤ B) (k : 0 ≤ K) (p : 1 ≤ t) :
    (B+K*(log t)^2)*(3/t^2) ≤ (B+16*K)*3*t^((1/2:ℝ)-2) := by
  have q := zero_lt_one.trans_le p
  have h := pow_le_pow_left₀ (log_nonneg p)
    (Real.log_le_rpow_div q.le (by norm_num : (0:ℝ)<1/4)) 2
  rw [div_pow,← Real.rpow_mul_natCast q.le] at h
  norm_num at h
  have v := Real.one_le_rpow p (by norm_num : (0:ℝ) ≤ 1/2)
  rw [Real.rpow_sub q,Real.rpow_two]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h k,mul_le_mul_of_nonneg_left v b]

def residual (a t : ℝ) := (Zeta23.Ncount a t : ℝ) - (mainTerm t-mainTerm a)

theorem vanish : ∃ U : ℝ, 1 < U ∧ ∀ a ≥ U,
    Tendsto (fun x => ∫ t in Ioi a, |residual a t * slope x t|) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,K,U,b,k,u,h⟩ := NativeSlotCount.interval
  refine ⟨U,u,?_⟩
  intro a ha
  have p := zero_lt_one.trans (u.trans_le ha)
  have m : Monotone (fun t => (Zeta23.Ncount a t : ℝ)) := by
    intro s t l
    dsimp only
    exact_mod_cast Zeta23.Ncount_mono (a := a) (c := a) le_rfl l
  have r : Measurable (residual a) := by
    unfold residual mainTerm
    exact m.measurable.sub (by fun_prop)
  have i := integrableOn_Ioi_rpow_of_lt (by norm_num : (1/2:ℝ)-2 < -1) p
  have e := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi a)) (l := 𝓝[>] (0:ℝ))
    (F := fun x t => |residual a t * slope x t|) (f := fun _ => (0:ℝ))
    (fun t => (B+16*K)*3*t^((1/2:ℝ)-2))
  suffices v : Tendsto (fun x => ∫ t in Ioi a, |residual a t * slope x t|)
      (𝓝[>] 0) (𝓝 (∫ _ in Ioi a, (0:ℝ))) by simpa using v
  refine e ?_ ?_ (i.const_mul ((B+16*K)*3)) ?_
  · filter_upwards with x
    apply Measurable.aestronglyMeasurable
    unfold slope
    fun_prop
  · filter_upwards with x
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have l : a ≤ t := le_of_lt ht
    rw [Real.norm_eq_abs,abs_abs,abs_mul]
    exact (mul_le_mul (h a t ha l) (bound x t) (abs_nonneg _) (by positivity)).trans
      (envelope B K t b k ((u.le.trans ha).trans l))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa using ((small t (p.trans ht)).const_mul (residual a t)).abs

theorem kernelDerivative (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (fun y => (1-cos (x*y))/y^2) (x*slope x t) t := by
  convert ((((hasDerivAt_id' t).const_mul x).cos).const_sub 1).div
    ((hasDerivAt_id' t).pow 2) (by positivity : t^2 ≠ 0) using 1
  unfold slope
  simp only [Pi.pow_apply]
  push_cast
  field_simp

#print axioms kernelDerivative
#print axioms vanish
#print axioms bound
#print axioms small
#print axioms envelope
end
end NativeSlotDominated
