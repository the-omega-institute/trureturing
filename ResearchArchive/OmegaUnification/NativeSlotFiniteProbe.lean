import NativeSlotIntegerGain
namespace NativeSlotFiniteProbe
open Filter Set NativeSlotHeightLaw NativeSlotProjectedCorner NativeSlotDirectional
open NativeSlotEighteen NativeSlotScalarCode NativeSlotIsolatedHit NativeSlotIntegerGain
open NativeSlotRobustHit NativeSlotDecoder
open scoped Topology
noncomputable section

def traceAt (y h : ℝ) (i : Fin 18) (t : ℝ) := full (y-i.val*t) (h+t)

def probe (y h t : ℝ) : Vec := fun i =>
  slope (traceAt y h i) 0 t - slope (traceAt y h i) 0 (-t)

theorem limit (rh : RiemannHypothesis) (y h : ℝ) (p : 0 < y) (q : 0 < h) :
    Tendsto (probe y h) (𝓝[>] 0) (𝓝 (readings y h)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  obtain ⟨l,a,b⟩ := measure rh y h i.val p q
  have left : Tendsto (slope (traceAt y h i) 0) (𝓝[<] 0) (𝓝 l) :=
    (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Iio 0 by simp)).mp
      (a.mono Iio_subset_Iic_self)
  have right : Tendsto (slope (traceAt y h i) 0) (𝓝[>] 0) (𝓝 (l+scan y h i.val)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp
      (b.mono Ioi_subset_Ici_self)
  have neg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((continuous_neg.tendsto (0:ℝ)).mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      change -t < 0
      linarith
  simpa only [Function.comp_def,add_sub_cancel_left,probe,readings] using
    right.sub (left.comp neg)

theorem finite (rh : RiemannHypothesis) (B y h e : ℝ) (p : 0 < B)
    (v : Valid B y h) (r : e < level B/72) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : Vec, ‖x-probe y h t‖ ≤ e →
      ∀ k, rule B x k ↔ Hit y h k := by
  filter_upwards [Metric.tendsto_nhds.mp (limit rh y h v.1 v.2.1) _ (sub_pos.mpr r)] with t ht
  intro x hx
  apply (improved B p).2 y h v x
  have a := dist_triangle x (probe y h t) (readings y h)
  simp only [dist_eq_norm] at ht a
  linarith

#print axioms limit
#print axioms finite
end
end NativeSlotFiniteProbe
