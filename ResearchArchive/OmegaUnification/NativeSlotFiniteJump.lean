import NativeSlotSampledJump
namespace NativeSlotFiniteJump
open Filter Real Set NativeSlotHeightLaw NativeSlotTail NativeSlotSampledJump
open NativeSlotRobustHit NativeSlotIsolatedHit
open scoped Topology
noncomputable section

def mesh (B T : ℝ) := (1440 / floorSignal B)*(log T/T)

theorem shrinks (B : ℝ) : Tendsto (mesh B) atTop (𝓝[>] 0) := by
  have a : 0 < floorSignal B := mul_pos (exp_pos _) (log_pos (by norm_num))
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · unfold mesh
    simpa only [mul_zero,id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (1440 / floorSignal B)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T h
  change 0 < mesh B T
  unfold mesh
  have l := log_pos h
  have p : 0 < T := by linarith
  positivity

theorem tailBudget : ∀ᶠ T : ℝ in atTop, 2*(Z-M T) ≤ log T/T := by
  have r : 1/(2*π) < 1/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [pi_gt_three]
  filter_upwards [NativeSlotTail.tail.eventually (gt_mem_nhds r),
    eventually_gt_atTop (1:ℝ)] with T ht p
  have e := (div_lt_iff₀ (log_pos p)).mp ht
  rw [le_div_iff₀ (show 0 < T by linarith)]
  linarith

theorem finiteRecovery (rh : RiemannHypothesis) (y h B : ℝ) (p : 0 < y) (q : 0 < h)
    (cap : y+17*h ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ (g : ℝ → ℝ → ℝ) (v : ℝ → ℝ), padded v →
      (∀ i : Fin 18, v i.val = estimateJump (g i.val) (mesh B T)) →
      (∀ i : Fin 18, ∀ u ∈ ({mesh B T,-mesh B T,0} : Set ℝ),
        |g i.val u - finite (y-i.val*u) (h+u) T| ≤ log T/T) →
      ∀ k, Hit y h k ↔ floorSignal B / 18 < |delta v k| := by
  have a : 0 < floorSignal B := mul_pos (exp_pos _) (log_pos (by norm_num))
  have r := shrinks B
  have s := tendsto_nhdsWithin_iff.mp r
  filter_upwards [r.eventually (sampled rh y h B p q cap),tailBudget,
    s.1.eventually (gt_mem_nhds q),s.1.eventually (gt_mem_nhds
      (show 0 < y/17 by positivity)),s.2] with T good tail small tiny pos
  intro g v pad eq noise
  apply good g v pad eq
  intro i u hu
  have l : (i.val:ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
  have z : 0 < mesh B T := pos
  have c : 0 ≤ (i.val:ℝ) := by positivity
  have bounds : 0 < y-i.val*u ∧ 0 < h+u := by
    simp only [mem_insert_iff,mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl <;> constructor <;> nlinarith
  have d := estimate rh _ _ T bounds.1 bounds.2
  rw [abs_sub_comm] at d
  apply (abs_sub_le _ (finite (y-i.val*u) (h+u) T) _).trans
  unfold trace
  rw [show floorSignal B * mesh B T /720 = 2*(log T/T) by
    unfold mesh
    field_simp
    ring]
  linarith [noise i u hu]

#print axioms finiteRecovery
end
end NativeSlotFiniteJump
