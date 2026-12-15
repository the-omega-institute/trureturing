import NativeSlotTail
namespace NativeSlotWave
open Real Filter NativeSlotShell NativeSlotTail
open scoped Topology
noncomputable section

def F (x T : ℝ) :=
  ∑ ρ ∈ (Zeta23.zerosIn_finite 0 T).toFinset,
    (Zeta23.zeroMult ρ : ℝ)/(ρ.im^2+1/4)*cos (x*ρ.im)

theorem monoWave (x : ℝ) : Monotone (fun T => M T + F x T) := by
  intro a b h
  dsimp only [M,mass,F]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ρ hr
    simp only [Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq] at hr ⊢
    exact ⟨hr.1,hr.2.1,hr.2.2.trans h⟩
  · intro ρ _ _
    rw [← mul_one_add]
    exact mul_nonneg (by positivity) (by linarith [neg_one_le_cos (x*ρ.im)])

def G (x : ℝ) := (⨆ T, M T + F x T) - Z

theorem limit (x : ℝ) : Tendsto (F x) atTop (𝓝 (G x)) := by
  have h : BddAbove (Set.range (fun T => M T + F x T)) := by
    refine ⟨Z+Z,?_⟩
    rintro _ ⟨T,rfl⟩
    have m : M T ≤ Z := ge_of_tendsto converges
      ((eventually_ge_atTop T).mono fun _ h => NativeSlotTail.mono h)
    exact add_le_add m (le_trans (Finset.sum_le_sum fun ρ _ =>
      mul_le_of_le_one_right (by positivity) (cos_le_one _)) m)
  simpa only [G,add_sub_cancel_left] using (tendsto_atTop_ciSup (monoWave x) h).sub converges

theorem bound (x T : ℝ) : |G x-F x T| ≤ Z-M T := by
  have h := (converges.add (limit x))
  have l := ge_of_tendsto h ((eventually_ge_atTop T).mono fun _ t => monoWave x t)
  have m : Monotone (fun U => M U - F x U) := by
    intro a b hab
    dsimp only [M,mass,F]
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ρ hr
      simp only [Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq] at hr ⊢
      exact ⟨hr.1,hr.2.1,hr.2.2.trans hab⟩
    · intro ρ _ _
      exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) (cos_le_one _))
  have u := ge_of_tendsto (converges.sub (limit x))
    ((eventually_ge_atTop T).mono fun _ t => m t)
  rw [abs_le]
  constructor <;> linarith

theorem far (b : ℝ) (p : 0 < b) :
    Tendsto (fun T => (Z-M (b*T))*T/log T) atTop (𝓝 (C/b)) := by
  have h := tail.comp (tendsto_id.const_mul_atTop p)
  have r := ((tendsto_const_nhds (x := log b)).div_atTop Real.tendsto_log_atTop).add_const 1
  have u := (h.mul r).div_const b
  rw [zero_add,mul_one] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 1,(tendsto_id.const_mul_atTop p).eventually
    (eventually_gt_atTop 1)] with T t v
  have l := log_pos t
  have m : 0 < log (b*T) := log_pos v
  simp only [Function.comp_apply,id_eq]
  field_simp
  rw [log_mul p.ne' (zero_lt_one.trans t).ne']

theorem reduce (x : ℝ → ℝ)
    (h : ∀ b : ℝ, 1 < b → Tendsto
      (fun T => (F (x T) (b*T)-F (x T) T)*T/log T) atTop (𝓝 0)) :
    Tendsto (fun T => (G (x T)-F (x T) T)*T/log T) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨b,t,v⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (((tendsto_const_nhds (x := C)).div_atTop tendsto_id).eventually (gt_mem_nhds e))).exists
  have p := zero_lt_one.trans t
  have u := (far b p).add (h b t).abs
  rw [abs_zero,add_zero] at u
  filter_upwards [u.eventually (gt_mem_nhds v),eventually_gt_atTop 1] with T a r
  rw [Real.dist_eq,sub_zero]
  have l := log_pos r
  have q := zero_lt_one.trans r
  refine lt_of_le_of_lt ?_ a
  rw [abs_div,abs_mul,abs_of_pos l,abs_of_pos q,abs_div,abs_mul,abs_of_pos l,abs_of_pos q,
    ← add_div,← add_mul]
  apply div_le_div_of_nonneg_right _ l.le
  apply mul_le_mul_of_nonneg_right _ q.le
  exact (abs_sub_le _ (F (x T) (b*T)) _).trans (add_le_add_left (bound _ _) _)

#print axioms reduce
#print axioms far
#print axioms bound
#print axioms limit
end
end NativeSlotWave
