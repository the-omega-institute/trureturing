import NativeSlotHopfEquivalence
namespace NativeSlotRelativeAngle
open Real Filter NativeSlotHopfLoop NativeSlotHopfIntrinsic NativeSlotHopfEquivalence
open NativeSlotPrimeHopf (lift imageLift)
open scoped Topology
noncomputable section

def D (φ ψ x y : ℝ) := gap (hopf (lift φ x)) (hopf (lift ψ y))

theorem flip (φ x : ℝ) : hopf (lift (φ+π) (-x)) = hopf (lift φ x) := by
  rw [imageLift,imageLift]
  simp [sin_add_pi,cos_add_pi]

theorem law (φ ψ x y : ℝ) :
    D φ ψ x y ^ 2 = sin (x-y)^2 + sin (2*x)*sin (2*y)*(1-cos (φ-ψ))/2 := by
  unfold D
  rw [imageLift,imageLift]
  unfold gap
  dsimp
  rw [div_pow,Real.sq_sqrt (by positivity),cos_sub]
  have r : cos (2*x-2*y) = 1-2*sin (x-y)^2 := by
    rw [← mul_sub,cos_two_mul]
    linarith [sin_sq_add_cos_sq (x-y)]
  rw [cos_sub] at r
  linear_combination (sin (2*x)^2 * sin_sq_add_cos_sq φ + sin (2*y)^2 * sin_sq_add_cos_sq ψ +
    sin_sq_add_cos_sq (2*x) + sin_sq_add_cos_sq (2*y) - 2*r)/4

theorem rate (A : ℝ → ℝ) (a : ℝ) (h : Tendsto A (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => sin (t*A t)/t) (𝓝[>] 0) (𝓝 a) := by
  have z : Tendsto (fun t => t*A t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).mul h
  have l := (continuous_sinc.continuousAt.tendsto.comp z).mul h
  rw [sinc_zero,one_mul] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have p : 0 < t := ht
  simp only [Function.comp_apply]
  by_cases e : A t = 0
  · simp [e]
  rw [sinc_of_ne_zero (mul_ne_zero p.ne' e)]
  field_simp

theorem relative (φ ψ A B : ℝ → ℝ) (a b c : ℝ)
    (ha : Tendsto A (𝓝[>] 0) (𝓝 a)) (hb : Tendsto B (𝓝[>] 0) (𝓝 b))
    (hc : Tendsto (fun t => cos (φ t-ψ t)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t => (D (φ t) (ψ t) (t*A t) (t*B t)/t)^2)
      (𝓝[>] 0) (𝓝 (a^2+b^2-2*a*b*c)) := by
  have l := ((rate _ _ (ha.sub hb)).pow 2).add
    ((((rate _ _ (ha.const_mul 2)).mul (rate _ _ (hb.const_mul 2))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub hc)).div_const 2)
  rw [show a^2+b^2-2*a*b*c = (a-b)^2+2*a*(2*b)*(1-c)/2 by ring]
  apply l.congr'
  filter_upwards with t
  rw [div_pow,div_pow,law,← mul_sub,mul_left_comm 2 t,mul_left_comm 2 t]
  ring

open NativeSlotFiniteProbe NativeSlotEnergyEquivalence NativeSlotProjectedCorner

theorem aligned (rh : RiemannHypothesis) (φ ψ : Fin 18 → ℝ → ℝ)
    (hc : ∀ i, Tendsto (fun t => cos (φ i t-ψ i t)) (𝓝[>] 0) (𝓝 1))
    (y h u g : ℝ) (p : 0 < y) (q : 0 < h) (r : 0 < u) (s : 0 < g) :
    (∀ i, Tendsto (fun t => (D (φ i t) (ψ i t) (t*probe y h t i) (t*probe u g t i)/t)^2)
      (𝓝[>] 0) (𝓝 0)) ↔ ∀ i : Fin 18, atom (y+i.val*h) = atom (u+i.val*g) := by
  rw [← same]
  have l (i) := relative (φ i) (ψ i) _ _ _ _ 1 (tendsto_pi_nhds.mp (limit rh y h p q) i)
    (tendsto_pi_nhds.mp (limit rh u g r s) i) (hc i)
  constructor
  · intro e
    funext i
    have a := tendsto_nhds_unique (l i) (e i)
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith
  intro e i
  specialize l i
  rw [e] at l
  convert l using 2
  ring

#print axioms aligned
#print axioms relative
#print axioms law
#print axioms flip
end
end NativeSlotRelativeAngle
