import NativeSlotAbel
import NativeSlotCount
namespace NativeSlotDensity
open Real Filter MeasureTheory Set NativeSlotAbel NativeSlotCount
noncomputable section

def density (t : ℝ) := (log t-log (2*π))/(2*π)

theorem derivative (a t : ℝ) (p : 0 < t) :
    HasDerivAt (fun x => mainTerm x - mainTerm a) (density t) t := by
  unfold mainTerm density
  apply HasDerivAt.sub_const
  convert ((hasDerivAt_id' t).div_const (2*π)).mul
    (((Real.hasDerivAt_log p.ne').sub_const (log (2*π))).sub_const 1) using 1
  field_simp
  ring

theorem identity (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (f g : ℝ → ℝ)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) (hg : ContinuousOn g (Icc a b)) :
    (∑ ρ ∈ (Zeta23.zerosIn_finite a b).toFinset, (Zeta23.zeroMult ρ : ℝ)*f ρ.im) -
      (∫ t in Icc a b, density t*f t) =
    ((Zeta23.Ncount a b : ℝ)-(mainTerm b-mainTerm a))*f b -
      ∫ t in Icc a b, ((Zeta23.Ncount a t : ℝ)-(mainTerm t-mainTerm a))*g t := by
  have p : ∀ t ∈ Icc a b, 0 < t := fun t h => ha.trans_le h.1
  have d : ContinuousOn density (Icc a b) :=
    ((continuousOn_id.log (fun t h => (p t h).ne')).sub continuousOn_const).div_const _
  have e : ∀ t ∈ Icc a b, HasDerivAt (fun x => mainTerm x-mainTerm a) (density t) t :=
    fun t h => derivative a t (p t h)
  have c : ContinuousOn (fun x => mainTerm x-mainTerm a) (Icc a b) :=
    fun t h => (e t h).continuousAt.continuousWithinAt
  have m : MonotoneOn (fun x => (Zeta23.Ncount a x : ℝ)) (Icc a b) := by
    intro x _ y _ h
    dsimp only
    exact_mod_cast Zeta23.Ncount_mono (a := a) (c := a) le_rfl h
  have i : IntegrableOn (fun x => (Zeta23.Ncount a x : ℝ)) (Icc a b) :=
    m.integrableOn_isCompact isCompact_Icc
  have r := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => mainTerm x-mainTerm a) (v := f) (u' := density) (v' := g)
    (a := a) (b := b) (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab]))
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab]))
  simp only [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,
    sub_self,zero_mul,sub_zero] at r
  simp only [sub_mul (↑(Zeta23.Ncount a _) : ℝ)]
  have j : IntegrableOn (fun t => (mainTerm t-mainTerm a)*g t) (Icc a b) := (c.mul hg).integrableOn_Icc
  rw [integral_sub (i.mul_continuousOn hg isCompact_Icc) j,
    abel a b f g hf hg,r]
  ring

theorem discrepancy : ∃ B K U : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 1 < U ∧
    ∀ a b L : ℝ, U ≤ a → a ≤ b → ∀ f g : ℝ → ℝ,
    (∀ t ∈ Icc a b, HasDerivAt f (g t) t) → ContinuousOn g (Icc a b) →
    (∀ t ∈ Icc a b, |g t| ≤ L) →
    |(∑ ρ ∈ (Zeta23.zerosIn_finite a b).toFinset, (Zeta23.zeroMult ρ : ℝ)*f ρ.im) -
      (∫ t in Icc a b, density t*f t)| ≤ (B+K*(log b)^2)*(|f b|+L*(b-a)) := by
  obtain ⟨B,K,U,hB,hK,hU,h⟩ := NativeSlotCount.interval
  refine ⟨B,K,U,hB,hK,hU,?_⟩
  intro a b L ha hab f g hf hg hl
  have p := zero_lt_one.trans (hU.trans_le ha)
  rw [identity a b p hab f g hf hg,mul_add,← mul_assoc _ L]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h a b ha hab) (abs_nonneg _)
  rw [← Real.norm_eq_abs,← Real.volume_real_Icc_of_le hab]
  apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
  intro t ht
  rw [Real.norm_eq_abs,abs_mul]
  have v := pow_le_pow_left₀ (log_pos ((hU.trans_le ha).trans_le ht.1)).le
    (log_le_log (p.trans_le ht.1) ht.2) 2
  exact mul_le_mul ((h a t ha ht.1).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left v hK) _)) (hl t ht)
      (abs_nonneg _) (by positivity)

#print axioms derivative
#print axioms discrepancy
#print axioms identity
end
end NativeSlotDensity
