import NativeSlotFull
import NativeSlotResidualRate
namespace NativeSlotFullRate
open Real Filter Set MeasureTheory NativeSlotEndpoint NativeSlotHeight NativeSlotWave
open NativeSlotTail NativeSlotDensity NativeSlotFull
open scoped Topology
noncomputable section

theorem estimate : ∃ A : ℝ, ∀ a ≥ A, ∃ C : ℝ, ∀ᶠ x in 𝓝[>] (0:ℝ),
    |(G x-Z)/x + log (1/x)/4 - constantTerm| ≤ (C+Z/8)*x + |remainder a x| := by
  obtain ⟨A,p,h⟩ := high
  refine ⟨A,?_⟩
  intro a ha
  obtain ⟨r,_⟩ := h a ha
  obtain ⟨C,c⟩ := low a
  refine ⟨C,?_⟩
  have z := zero_lt_one.trans (p.trans_le ha)
  have d := tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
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
  rw [height x q] at v
  rw [abs_le]
  have w := abs_le.mp (c x)
  have m := abs_le.mp v
  constructor <;> field_simp <;> nlinarith
    [mul_le_mul_of_nonneg_left (le_abs_self (remainder a x)) q.le,
     mul_le_mul_of_nonneg_left (neg_le_abs (remainder a x)) q.le]

theorem weighted : Tendsto (fun x => log (1/x) *
    ((G x-Z)/x + log (1/x)/4 - constantTerm)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A,h⟩ := estimate
  obtain ⟨U,_,w⟩ := NativeSlotResidualRate.weighted
  let a := max A U
  obtain ⟨C,c⟩ := h a (le_max_left _ _)
  have l := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).const_mul (C+Z/8)
  have v := l.add (w a (le_max_right _ _))
  rw [mul_zero,zero_add] at v
  apply squeeze_zero_norm' _ v
  filter_upwards [c,(tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually
    (eventually_ge_atTop 1)] with x hx px
  have p : 0 ≤ log (1/x) := by rw [one_div]; exact log_nonneg px
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg p]
  refine (mul_le_mul_of_nonneg_left hx p).trans ?_
  rw [mul_add]
  apply add_le_add
  · simp only [Function.comp_apply,id_eq,one_div,div_inv_eq_mul]
    exact le_of_eq (by ring)
  · apply mul_le_mul_of_nonneg_left _ p
    unfold remainder
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := volume.restrict (Ioi a))
      (fun t => NativeSlotDominated.residual a t * NativeSlotDominated.slope x t)

theorem fixedLag (j : ℝ) (p : 0 < j) :
    Tendsto (fun D => log (1/D) * ((G (j*D)-Z)/D +
      j*log (1/D)/4 - j*(constantTerm + log j/4))) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun D : ℝ => j*D) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).const_mul j
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos p hx
  have s := ((weighted.comp t).add
    (((expansion.comp t).sub_const constantTerm).const_mul (log j))).const_mul j
  rw [sub_self,mul_zero,add_zero,mul_zero] at s
  apply s.congr'
  filter_upwards [self_mem_nhdsWithin] with D h
  have q : 0 < D := h
  simp only [Function.comp_apply,one_div,log_inv,log_mul p.ne' q.ne']
  field_simp
  ring

#print axioms fixedLag
#print axioms estimate
#print axioms weighted
end
end NativeSlotFullRate
