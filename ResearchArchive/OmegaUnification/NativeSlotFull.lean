import NativeSlotEndpoint
import NativeSlotHeight
import NativeSlotWave
namespace NativeSlotFull
open Real Filter Set MeasureTheory NativeSlotEndpoint NativeSlotHeight NativeSlotWave
open NativeSlotTail NativeSlotDensity
open scoped Topology
noncomputable section

theorem quad (x t : ℝ) : |test x t| ≤ x^2/2 := by
  by_cases ht : t = 0
  · subst t
    simp [test]
    positivity
  unfold test
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _)),
    div_le_iff₀ (sq_pos_of_ne_zero ht)]
  have r := Real.cos_two_mul_eq_one_sub (x*t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at r
  have a := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x*t/2)) 2
  rw [sq_abs,sq_abs] at a
  nlinarith

theorem low (a : ℝ) : ∃ C : ℝ, ∀ x, |gap 0 x a| ≤ C*x^2 := by
  let s := (Zeta23.zerosIn_finite 0 a).toFinset
  let N := ∑ ρ ∈ s, (Zeta23.zeroMult ρ : ℝ)
  let V := ∫ t in Ioc (0:ℝ) a, |density t|
  refine ⟨(N+V)/2,?_⟩
  intro x
  have h : IntegrableOn log (Ioc 0 a) := intervalIntegral.intervalIntegrable_log'.1
  have i : IntegrableOn density (Ioc 0 a) :=
    (h.sub (integrableOn_const (C := log (2*π)) (by simp))).div_const _
  unfold gap
  rw [integral_Icc_eq_integral_Ioc,show (N+V)/2*x^2 = N*(x^2/2)+V*(x^2/2) by ring]
  apply (abs_sub _ _).trans
  apply add_le_add
  · unfold N
    rw [Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro ρ _
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (quad _ _) (Nat.cast_nonneg _)
  · unfold V
    rw [← Real.norm_eq_abs,← integral_mul_const]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (i.abs.mul_const _)
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (quad _ _) (abs_nonneg _)

theorem join (x y z : ℝ) (hx : 0 ≤ x) (hy : x ≤ y)
    (i : IntegrableOn (profile z) (Ioi 0)) :
    gap 0 z y = gap 0 z x + gap x z y := by
  classical
  have e : (Zeta23.zerosIn_finite 0 y).toFinset =
      (Zeta23.zerosIn_finite 0 x).toFinset ∪ (Zeta23.zerosIn_finite x y).toFinset := by
    ext ρ
    simp only [Finset.mem_union,Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p,q,r⟩
      exact (le_or_gt ρ.im x).imp (fun t => ⟨p,q,t⟩) (fun t => ⟨p,t,r⟩)
    · rintro (⟨p,q,r⟩|⟨p,q,r⟩)
      · exact ⟨p,q,r.trans hy⟩
      · exact ⟨p,hx.trans_lt q,r⟩
  have j : (∫ t in Ioc 0 y, profile z t) =
      (∫ t in Ioc 0 x, profile z t) + ∫ t in Ioc x y, profile z t := by
    rw [← setIntegral_union (show Disjoint (Ioc 0 x) (Ioc x y) from Set.disjoint_left.mpr fun _ h k => (not_lt.mpr h.2) k.1) measurableSet_Ioc
      (i.mono_set Ioc_subset_Ioi_self) (i.mono_set (fun t h => hx.trans_lt h.1)),
      Ioc_union_Ioc_eq_Ioc hx hy]
  unfold gap
  simp only [integral_Icc_eq_integral_Ioc]
  rw [e,Finset.sum_union]
  · unfold profile at j
    unfold test
    rw [j]
    ring
  apply Finset.disjoint_left.mpr
  intro ρ a b
  simp only [Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq] at a b
  exact (not_lt.mpr a.2.2) b.2.1


theorem bridge (x T : ℝ) :
    |gap 0 x T - (M T-F x T-(∫ t in Icc 0 T, profile x t))| ≤ x^2/8*M T := by
  unfold gap profile test
  rw [sub_sub_sub_cancel_right]
  unfold M NativeSlotShell.mass F
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  convert finiteCorrection x T using 2
  apply Finset.sum_congr rfl
  intro ρ _
  ring


theorem expansion : Tendsto (fun x => (G x-Z)/x + log (1/x)/4) (𝓝[>] 0) (𝓝 constantTerm) := by
  obtain ⟨a,p,h⟩ := high
  obtain ⟨r,s⟩ := h a le_rfl
  obtain ⟨C,c⟩ := low a
  have z := zero_lt_one.trans p
  have l : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have d := tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply transfer
  have y := ((l.const_mul (C+Z/8)).add s.abs)
  rw [mul_zero,abs_zero,zero_add] at y
  apply squeeze_zero_norm' _ y
  filter_upwards [self_mem_nhdsWithin,d.eventually (eventually_gt_atTop (4*constantTerm))] with x hx e
  have q : 0 < x := hx
  have i : IntegrableOn (profile x) (Ioi 0) := by
    by_contra bad
    have v := height x q
    rw [integral_undef bad,one_div] at v
    change 4*constantTerm < log x⁻¹ at e
    exact (mul_pos q (show 0 < log x⁻¹/4-constantTerm by linarith)).ne v
  have t := (r x q).const_add (gap 0 x a)
  have u : Tendsto (gap 0 x) atTop (𝓝 (gap 0 x a + -x*remainder a x)) := by
    apply t.congr'
    filter_upwards [eventually_ge_atTop a] with b hb
    exact (join a b x z.le hb i).symm
  have j : Tendsto (fun b => ∫ t in Icc 0 b, profile x t) atTop
      (𝓝 (∫ t in Ioi 0, profile x t)) := by
    apply (intervalIntegral_tendsto_integral_Ioi 0 i tendsto_id).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    rw [id_eq,intervalIntegral.integral_of_le hb,integral_Icc_eq_integral_Ioc]
  have v := le_of_tendsto_of_tendsto (u.sub ((converges.sub (limit x)).sub j)).abs
    (converges.const_mul (x^2/8)) (Eventually.of_forall (bridge x))
  rw [Real.norm_eq_abs,abs_div,abs_of_pos q,div_le_iff₀ q,abs_le]
  have w := abs_le.mp (c x)
  have m := abs_le.mp v
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (remainder a x)) q.le,
    mul_le_mul_of_nonneg_left (neg_le_abs (remainder a x)) q.le]

#print axioms expansion
#print axioms join
#print axioms bridge
#print axioms low

end
end NativeSlotFull
