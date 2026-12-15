import NativeSlotRobustHit
namespace NativeSlotSampledJump
open Filter Real Set NativeSlotHeightLaw NativeSlotProjectedCorner NativeSlotDirectional
open NativeSlotRobustHit NativeSlotIsolatedHit
open scoped Topology
noncomputable section

def estimateJump (f : ℝ → ℝ) (t : ℝ) := (f t + f (-t) - 2*f 0)/t

theorem limit (f : ℝ → ℝ) (j : ℝ) (a : Jump f 0 j) :
    Tendsto (estimateJump f) (𝓝[>] 0) (𝓝 j) := by
  obtain ⟨l,u,v⟩ := a
  have r := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp
    (v.mono Ioi_subset_Ici_self)
  have s := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Iio 0 by simp)).mp
    (u.mono Iio_subset_Iic_self)
  have neg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).neg
    filter_upwards [self_mem_nhdsWithin] with t ht using neg_neg_of_pos (show 0 < t from ht)
  have h := r.sub (s.comp neg)
  rw [add_sub_cancel_left] at h
  apply h.congr
  intro t
  simp only [Function.comp_apply,slope_def_field,sub_zero,estimateJump,div_neg]
  ring

theorem perturb (f g : ℝ → ℝ) (t A : ℝ) (p : 0 < t)
    (b : ∀ u ∈ ({t,-t,0} : Set ℝ), |g u-f u| ≤ A*t/720) :
    |estimateJump g t - estimateJump f t| ≤ A/180 := by
  unfold estimateJump
  rw [← sub_div,abs_div,abs_of_pos p,div_le_iff₀ p,abs_le]
  constructor <;> linarith [abs_le.mp (b t (by simp)),abs_le.mp (b (-t) (by simp)),
    abs_le.mp (b 0 (by simp))]

def trace (y h c t : ℝ) := full (y-c*t) (h+t)

theorem sampled (rh : RiemannHypothesis) (y h B : ℝ) (p : 0 < y) (q : 0 < h)
    (cap : y+17*h ≤ B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (g : ℝ → ℝ → ℝ) (v : ℝ → ℝ), padded v →
      (∀ i : Fin 18, v i.val = estimateJump (g i.val) t) →
      (∀ i : Fin 18, ∀ u ∈ ({t,-t,0} : Set ℝ),
        |g i.val u - trace y h i.val u| ≤ floorSignal B*t/720) →
      ∀ k, Hit y h k ↔ floorSignal B / 18 < |delta v k| := by
  have pos : 0 < floorSignal B := mul_pos (exp_pos _) (log_pos (by norm_num))
  have all : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i : Fin 18,
      |estimateJump (trace y h i.val) t - scan y h i.val| < floorSignal B/180 := by
    apply eventually_all.mpr
    intro i
    have r := limit (trace y h i.val) _ (measure rh y h i.val p q)
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp r (floorSignal B/180) (by positivity)
  filter_upwards [all,self_mem_nhdsWithin] with t ht pt
  intro g v pad eq noise
  apply robust v y h B (floorSignal B/90) pad _ q.le cap (by linarith)
  intro i
  rw [eq i]
  have z := perturb (trace y h i.val) (g i.val) t (floorSignal B) pt (noise i)
  exact (abs_sub_le _ (estimateJump (trace y h i.val) t) _).trans (by linarith [ht i])

#print axioms sampled
end
end NativeSlotSampledJump
