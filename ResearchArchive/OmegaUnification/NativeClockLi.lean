import NativeClockMass
import NativeLiMass

namespace NativeClockLi
open NativeClockMass NativeLiMass Real Filter
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open scoped Topology

theorem calibration_iff (f : ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (h : Tendsto f atTop (𝓝 (√d/(8*π*NativeZeroWindow.tail 0)))) :
    Tendsto f atTop (𝓝 (√d/(8*π*(firstLiMass/2)))) ↔ RiemannHypothesis := by
  rw [← li_normalization_iff]
  constructor
  · intro h'
    have he := tendsto_nhds_unique h h'
    have hz := native_normalization.1
    have hl := firstLiMass_pos
    have := (div_eq_div_iff (by positivity) (by positivity)).mp he
    apply mul_left_cancel₀ (show √d*(8*π) ≠ 0 by positivity)
    linarith only [this]
  · intro he
    rwa [he] at h

def A (i : Bool) : ℝ := if i then 2 else 1
def B (_ : Bool) : ℝ := 2

noncomputable def score (T : ℝ) :=
  sSup (scores T T⁻¹ (NativeZeroWindow.tail 0) A B)

theorem score_limit :
    Tendsto score atTop (𝓝 (√(6/5)/(8*π*NativeZeroWindow.tail 0))) := by
  have h := joint_limit A B true false true false (8/5) (6/5) (3/2) 2
    (NativeZeroWindow.tail 0) 2 (by norm_num [A,B]) (by norm_num [A,B])
    (by norm_num) (by norm_num) (by norm_num [A,B]) (by norm_num [B])
    (by norm_num [A,B]) (by intro k; cases k <;> norm_num [A,B])
    (by intro k; cases k <;> norm_num [A,B]) (by intro k; norm_num [B])
    native_normalization.1 (fun T => T⁻¹) (fun _ => 0) (fun _ => A) (fun _ => B)
    tendsto_inv_atTop_zero tendsto_const_nhds
    (by filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT; exact inv_pos.mpr hT)
    (by exact Eventually.of_forall fun _ k => by cases k <;> norm_num [A,B])
    native_normalization.2
  exact h.1

theorem score_iff :
    Tendsto score atTop (𝓝 (√(6/5)/(8*π*(firstLiMass/2)))) ↔ RiemannHypothesis :=
  calibration_iff score (6/5) (by norm_num) score_limit

#print axioms calibration_iff
#print axioms score_limit
#print axioms score_iff
noncomputable def samples (T : ℝ) : ℕ := ⌊T/log (T^2)⌋₊

theorem sample_rate (d : ℝ) (hd : 0 < d) :
    let Z := NativeZeroWindow.tail 0
    Tendsto (fun T => (samples T : ℝ)*(NativeZeroWindow.tail (√(1/d)*T)/Z))
      atTop (𝓝 (√d/(4*π*Z))) := by
  intro Z
  have hz : 0 < Z := native_normalization.1
  have ha : 0 < √(1/d) := by positivity
  have h := NativeZeroWindow.scaled_tail _ Z ha hz
  rw [show 1/(4*π*Z*√(1/d)) = √d/(4*π*Z) by
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one]; field_simp] at h
  have hq : Tendsto (fun T => NativeZeroWindow.tail (√(1/d)*T)/Z) atTop (𝓝 0) := by
    have hm := (((cumulative_limit Z native_normalization.2).comp
      (tendsto_id.const_mul_atTop ha)).const_sub Z).div_const Z
    rw [sub_self,zero_div] at hm
    apply hm.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact congrArg (fun x : ℝ => x/Z)
      (tail_exact (√(1/d)*T) Z (by positivity) native_normalization.2).symm
  have hl := h.sub hq
  rw [sub_zero] at hl
  have hpos := (tendsto_order.mp h).1 0 (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h ?_ ?_
  all_goals
    filter_upwards [hpos,eventually_gt_atTop (1:ℝ)] with T hp ht
    have ht' : 0 < T := by linarith
    have hs := log_pos (show 1 < T^2 by nlinarith)
    have hq' := pos_of_mul_pos_left hp (by positivity)
    unfold samples
  · linarith only [mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (T/log (T^2))) hq']
  · exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ T/log (T^2)))
      hq'.le).trans_eq (mul_comm _ _)

#print axioms sample_rate
noncomputable def repeatedRisk (T : ℝ) :=
  sInf (risks T T⁻¹ (NativeZeroWindow.tail 0) A B (samples T))

theorem repeated_limit :
    Tendsto repeatedRisk atTop (𝓝 (exp (-(√(6/5)/(4*π*NativeZeroWindow.tail 0)))/2)) := by
  have h := iid_joint_limit A B true false true false (8/5) (6/5) (3/2) 2
    (NativeZeroWindow.tail 0) 2 (by norm_num [A,B]) (by norm_num [A,B])
    (by norm_num) (by norm_num) (by norm_num [A,B]) (by norm_num [B])
    (by norm_num [A,B]) (by intro k; cases k <;> norm_num [A,B])
    (by intro k; cases k <;> norm_num [A,B]) (by intro k; norm_num [B])
    native_normalization.1 (fun T => T⁻¹) (fun _ => 0) (fun _ => A) (fun _ => B)
    tendsto_inv_atTop_zero tendsto_const_nhds
    (by filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT; exact inv_pos.mpr hT)
    (by exact Eventually.of_forall fun _ k => by cases k <;> norm_num [A,B])
    native_normalization.2 samples _ (sample_rate (6/5) (by norm_num))
  exact h.1

theorem repeated_iff :
    Tendsto repeatedRisk atTop (𝓝 (exp (-(√(6/5)/(4*π*(firstLiMass/2))))/2)) ↔
      RiemannHypothesis := by
  rw [← li_normalization_iff]
  constructor
  · intro h
    have he := tendsto_nhds_unique repeated_limit h
    have hx := Real.exp_injective (div_left_inj' (by norm_num : (2:ℝ) ≠ 0) |>.mp he)
    have hz := native_normalization.1
    have hl := firstLiMass_pos
    have heq := (div_eq_div_iff (by positivity) (by positivity)).mp (neg_inj.mp hx)
    apply mul_left_cancel₀ (show √(6/5)*(4*π) ≠ 0 by positivity)
    linarith only [heq]
  · intro h
    rw [← h]
    exact repeated_limit

#print axioms repeated_limit
#print axioms repeated_iff
noncomputable def scoreGap (T : ℝ) :=
  √(6/5)/(4*π*score T)-firstLiMass

noncomputable def riskGap (T : ℝ) :=
  √(6/5)/(2*π*(-log (2*repeatedRisk T)))-firstLiMass

theorem score_gap_limit :
    Tendsto scoreGap atTop (𝓝 (2*NativeZeroWindow.tail 0-firstLiMass)) := by
  have hz := native_normalization.1
  have h := ((tendsto_const_nhds (x := √(6/5 : ℝ))).div
    (score_limit.const_mul (4*π)) (by positivity)).sub_const firstLiMass
  rw [show √(6/5)/(4*π*(√(6/5)/(8*π*NativeZeroWindow.tail 0))) =
    2*NativeZeroWindow.tail 0 by field_simp; ring] at h
  exact h

theorem risk_gap_limit :
    Tendsto riskGap atTop (𝓝 (2*NativeZeroWindow.tail 0-firstLiMass)) := by
  have hz := native_normalization.1
  have h := repeated_limit.const_mul 2
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  have hl := (h.log (by positivity)).neg
  rw [Real.log_exp,neg_neg] at hl
  have hr := ((tendsto_const_nhds (x := √(6/5 : ℝ))).div
    (hl.const_mul (2*π)) (by positivity)).sub_const firstLiMass
  rw [show √(6/5)/(2*π*(√(6/5)/(4*π*NativeZeroWindow.tail 0))) =
    2*NativeZeroWindow.tail 0 by field_simp; ring] at hr
  exact hr

#print axioms score_gap_limit
#print axioms risk_gap_limit
theorem readout_bounds (ε : ℝ) (hε : 0 < ε) :
    let E := ∑' n, displacement n
    ∀ᶠ T in atTop, ∀ x ∈ ({scoreGap T, riskGap T} : Set ℝ),
      (x-ε)/3 < E ∧ E < x+ε := by
  intro E
  let L := 2*NativeZeroWindow.tail 0-firstLiMass
  have h₁ : E ≤ L := total_displacement.2.1
  have h₂ : L ≤ 3*E := total_displacement.2.2
  have bound (f : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 L)) :
      ∀ᶠ T in atTop, (f T-ε)/3 < E ∧ E < f T+ε := by
    filter_upwards [(tendsto_order.mp hf).1 (L-ε) (by linarith),
      (tendsto_order.mp hf).2 (L+ε) (by linarith)] with T hl hu
    constructor <;> linarith
  filter_upwards [bound scoreGap score_gap_limit,bound riskGap risk_gap_limit] with T hs hr
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact hs
  · exact hr

theorem common_zero_iff :
    (Tendsto scoreGap atTop (𝓝 0) ∨ Tendsto riskGap atTop (𝓝 0)) ↔ RiemannHypothesis := by
  rw [← li_normalization_iff]
  constructor
  · rintro (h | h)
    · linarith [tendsto_nhds_unique score_gap_limit h]
    · linarith [tendsto_nhds_unique risk_gap_limit h]
  · intro h
    have he : 2*NativeZeroWindow.tail 0-firstLiMass = 0 := by linarith
    exact Or.inl (he ▸ score_gap_limit : Tendsto scoreGap atTop (𝓝 0))

#print axioms readout_bounds
#print axioms common_zero_iff
end NativeClockLi
