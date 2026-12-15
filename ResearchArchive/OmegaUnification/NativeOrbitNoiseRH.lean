import NativeOrbitLimit
namespace NativeOrbitNoiseRH
open NativeWords NativeMeeting NativeOrbitLimit NativeTailRate NativeGainRH NativeCalibrationLimit
open Real Filter
open scoped Topology
noncomputable section

theorem cancel (F : ℕ → ℕ) (Y d : ℕ → ℝ) (h : ∀ᶠ i in atTop, d (F i) = d i) :
    single F Y ↔ single F (fun i => Y i-d i) := by
  unfold single
  apply exists_congr
  intro C
  apply and_congr_right
  intro _
  constructor <;> intro e <;> filter_upwards [e,h] with i a b <;>
    simpa only [b,sub_sub_sub_cancel_right] using a

theorem zeroRate (F : ℕ → ℕ) (Y : ℕ → ℝ) (g : ∀ᶠ i in atTop, 2*i ≤ F i)
    (t : Tendsto Y atTop (𝓝 0)) :
    single F Y ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, |Y i| ≤ (C*windowRate i)^2 := by
  obtain ⟨N,h⟩ := eventually_atTop.mp g
  have z (i : ℕ) (hi : N+1 ≤ i) : limitAt F Y i 0 := by
    have grow (k : ℕ) : i+k ≤ F^[k] i := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have := h (F^[k] i) (by omega)
        omega
    have u : Tendsto (fun k => F^[k] i) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop b] with k hk
      exact hk.trans ((Nat.le_add_left k i).trans (grow k))
    exact t.comp u
  rw [equivalence F Y g]
  apply exists_congr
  intro C
  apply and_congr_right
  intro _
  constructor
  · intro e
    filter_upwards [e,eventually_ge_atTop (N+1)] with i a hi
    obtain ⟨d,⟨l,b⟩,_⟩ := a
    simpa [tendsto_nhds_unique l (z i hi)] using b
  · intro e
    filter_upwards [e,eventually_ge_atTop (N+1)] with i a hi
    exact ⟨0,⟨z i hi,by simpa using a⟩,fun _ p => tendsto_nhds_unique p.1 (z i hi)⟩

theorem criterion (F : ℕ → ℕ) (Y d : ℕ → ℝ) (a b B : ℝ)
    (g : ∀ᶠ i in atTop, 2*i ≤ F i) (hd : ∀ᶠ i in atTop, d (F i) = d i)
    (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B)
    (h : ∀ᶠ i in atTop, a*squareError i^2-B*windowRate i^2 ≤ Y i-d i ∧
      Y i-d i ≤ b*squareError i^2+B*windowRate i^2) :
    single F Y ↔ RiemannHypothesis := by
  have z : Tendsto (fun i => Y i-d i) atTop (𝓝 0) := by
    have l := ((vanishes.pow 2).const_mul a).sub ((decay.pow 2).const_mul B)
    have u := ((vanishes.pow 2).const_mul b).add ((decay.pow 2).const_mul B)
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,add_zero] at l u
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
      (h.mono fun _ e => e.1) (h.mono fun _ e => e.2)
  rw [cancel F Y d hd,zeroRate F _ g z]
  constructor
  · rintro ⟨C,hC,c⟩
    apply (readout_iff_rh ∅ (fun _ => 0)).mp
    apply (dyadic_criterion _ _).mpr
    apply window_rate_of_square
    refine ⟨√((C^2+B)/a),by positivity,?_⟩
    filter_upwards [h,c] with i e v
    apply le_of_sq_le_sq _ (by unfold windowRate; positivity)
    rw [sq_abs,mul_pow,sq_sqrt (by positivity : 0 ≤ (C^2+B)/a),
      div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith [e.1,le_abs_self (Y i-d i)]
  · intro rh
    obtain ⟨C,hC,c⟩ := square_rate rh
    refine ⟨√(b*C^2+B),by positivity,?_⟩
    filter_upwards [h,c] with i e v
    have w := pow_le_pow_left₀ (abs_nonneg _) v 2
    rw [sq_abs] at w
    rw [abs_le,mul_pow,sq_sqrt (by positivity : 0 ≤ b*C^2+B)]
    constructor
    · linarith [e.1,mul_nonneg ha.le (sq_nonneg (squareError i)),
        mul_nonneg hb.le (sq_nonneg (C*windowRate i))]
    · linarith [e.2,mul_le_mul_of_nonneg_left w hb.le]

#print axioms criterion
#print axioms cancel
#print axioms zeroRate
end
end NativeOrbitNoiseRH
