import NativeSlotRelativeAngle
namespace NativeSlotFreePhase
open Real Filter NativeSlotRelativeAngle NativeSlotFiniteProbe NativeSlotScalarCode
open scoped Topology
noncomputable section

theorem decompose (φ ψ x y : ℝ) :
    2*D φ ψ x y ^ 2 =
    (1+cos (φ-ψ))*sin (x-y)^2 + (1-cos (φ-ψ))*sin (x+y)^2 := by
  have e : sin (x+y)^2 - sin (x-y)^2 = sin (2*x)*sin (2*y) := by
    rw [sin_add,sin_sub,sin_two_mul,sin_two_mul]
    ring
  rw [law]
  linear_combination (cos (φ-ψ)-1)*e

theorem independent (φ ψ A B : ℝ → ℝ) (a b : ℝ)
    (ha : Tendsto A (𝓝[>] 0) (𝓝 a)) (hb : Tendsto B (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun t => (D (φ t) (ψ t) (t*A t) (t*B t)/t)^2) (𝓝[>] 0) (𝓝 0) ↔
    (a = 0 ∧ b = 0) ∨
    (a = b ∧ Tendsto (fun t => cos (φ t-ψ t)) (𝓝[>] 0) (𝓝 1)) ∨
    (a = -b ∧ Tendsto (fun t => cos (φ t-ψ t)) (𝓝[>] 0) (𝓝 (-1))) := by
  let C := fun t => cos (φ t-ψ t)
  let X := fun t => (sin (t*(A t-B t))/t)^2
  let Y := fun t => (sin (t*(A t+B t))/t)^2
  let Z := fun t => (D (φ t) (ψ t) (t*A t) (t*B t)/t)^2
  have hx : Tendsto X (𝓝[>] 0) (𝓝 ((a-b)^2)) := (rate _ _ (ha.sub hb)).pow 2
  have hy : Tendsto Y (𝓝[>] 0) (𝓝 ((a+b)^2)) := (rate _ _ (ha.add hb)).pow 2
  have eq (t) : 2*Z t = (1+C t)*X t + (1-C t)*Y t := by
    unfold Z C X Y
    simp only [div_pow,← mul_div_assoc,decompose,mul_add,mul_sub]
    ring
  have xx (t) : 0 ≤ X t := sq_nonneg _
  have yy (t) : 0 ≤ Y t := sq_nonneg _
  have l (t) : 0 ≤ 1+C t := by unfold C; linarith [neg_one_le_cos (φ t-ψ t)]
  have r (t) : 0 ≤ 1-C t := sub_nonneg.mpr (cos_le_one _)
  constructor
  · intro z
    have zz : Tendsto (fun t => 2*Z t) (𝓝[>] 0) (𝓝 0) := by simpa using z.const_mul 2
    have u : Tendsto (fun t => (1+C t)*X t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds zz
        (fun t => mul_nonneg (l t) (xx t)) (fun t => by rw [eq]; exact le_add_of_nonneg_right (mul_nonneg (r t) (yy t)))
    have v : Tendsto (fun t => (1-C t)*Y t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds zz
        (fun t => mul_nonneg (r t) (yy t)) (fun t => by rw [eq]; exact le_add_of_nonneg_left (mul_nonneg (l t) (xx t)))
    have plus (n : a+b ≠ 0) : Tendsto C (𝓝[>] 0) (𝓝 1) := by
      have h := v.div hy (pow_ne_zero 2 n)
      rw [zero_div] at h
      have w := (tendsto_const_nhds (x := (1:ℝ))).sub h
      rw [sub_zero] at w
      apply w.congr'
      filter_upwards [hy.eventually_ne (pow_ne_zero 2 n)] with t ht
      rw [Pi.div_apply,mul_div_cancel_right₀ _ ht,sub_sub_cancel]
    have minus (n : a-b ≠ 0) : Tendsto C (𝓝[>] 0) (𝓝 (-1)) := by
      have h := u.div hx (pow_ne_zero 2 n)
      rw [zero_div] at h
      have w := h.sub (tendsto_const_nhds (x := (1:ℝ)))
      rw [zero_sub] at w
      apply w.congr'
      filter_upwards [hx.eventually_ne (pow_ne_zero 2 n)] with t ht
      rw [Pi.div_apply,mul_div_cancel_right₀ _ ht,add_sub_cancel_left]
    by_cases m : a+b = 0
    · by_cases n : a-b = 0
      · exact Or.inl ⟨by linarith,by linarith⟩
      exact Or.inr (Or.inr ⟨by linarith,minus n⟩)
    by_cases n : a-b = 0
    · exact Or.inr (Or.inl ⟨by linarith,plus m⟩)
    have bad := tendsto_nhds_unique (plus m) (minus n)
    norm_num at bad
  rintro (⟨rfl,rfl⟩|⟨e,h⟩|⟨e,h⟩)
  · have bound : Tendsto (fun t => X t+Y t) (𝓝[>] 0) (𝓝 0) := by simpa using hx.add hy
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound
    · exact fun t => sq_nonneg _
    intro t
    change Z t ≤ X t + Y t
    linarith [eq t,mul_nonneg (r t) (xx t),mul_nonneg (l t) (yy t)]
  · have w := relative φ ψ A B a b 1 ha hb h
    rwa [show a^2+b^2-2*a*b*1 = 0 by rw [e]; ring] at w
  have w := relative φ ψ A B a b (-1) ha hb h
  rwa [show a^2+b^2-2*a*b*(-1) = 0 by rw [e]; ring] at w

theorem grid (rh : RiemannHypothesis) (φ ψ : Fin 18 → ℝ → ℝ)
    (y h u g : ℝ) (p : 0 < y) (q : 0 < h) (r : 0 < u) (s : 0 < g) :
    (∀ i, Tendsto (fun t => (D (φ i t) (ψ i t) (t*probe y h t i) (t*probe u g t i)/t)^2)
      (𝓝[>] 0) (𝓝 0)) ↔
    ∀ i, (readings y h i = 0 ∧ readings u g i = 0) ∨
      (readings y h i = readings u g i ∧
        Tendsto (fun t => cos (φ i t-ψ i t)) (𝓝[>] 0) (𝓝 1)) ∨
      (readings y h i = -readings u g i ∧
        Tendsto (fun t => cos (φ i t-ψ i t)) (𝓝[>] 0) (𝓝 (-1))) := by
  exact forall_congr' fun i => independent (φ i) (ψ i) _ _ _ _
    (tendsto_pi_nhds.mp (limit rh y h p q) i) (tendsto_pi_nhds.mp (limit rh u g r s) i)

#print axioms grid
#print axioms decompose
#print axioms independent
end
end NativeSlotFreePhase
