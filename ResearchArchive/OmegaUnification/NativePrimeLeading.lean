import NativePrimeTangent
namespace NativePrimeLeading
open NativePrimeTangent NativePrimeSigned NativePrimeOrderNoise NativePrimeSlack
open NativeWords NativeGainRH Filter Topology
noncomputable section

theorem direction (c r : ℝ) (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ p : ℕ → Quaternion ℝ, closeFit c p n →
      ∃ z : E, obs (p n) = s n • z ∧ dist z v < r := by
  filter_upwards [approx c (r/2) (half_pos hr)] with n a
  intro p hp
  have b := a p hp
  by_cases h : s n = 0
  · simp [h] at b
    exact ⟨v,by simp [h,b],by simpa using hr⟩
  refine ⟨(s n)⁻¹ • obs (p n),(smul_inv_smul₀ h _).symm,?_⟩
  rw [dist_eq_norm,← inv_smul_smul₀ h v,← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by positivity))
  rw [mul_comm (r/2),← mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr h),one_mul]
  exact half_lt_self hr

theorem leadingRH (F : E → ℝ) (G : ℝ × E → ℝ) (d : ℕ) (hd : 0 < d)
    (fac : ∀ᶠ u in 𝓝 ((0:ℝ),v), F (u.1 • u.2) - F 0 = u.1^d * G u)
    (cont : ContinuousAt G (0,v)) (ne : G (0,v) ≠ 0)
    (P : ℕ → Prop) (K : ℝ) (hk : 0 ≤ K) (hm : NativePrimeSparse.mesh P K)
    (c : ℝ) (p : ℕ → Quaternion ℝ) (hp : ∀ᶠ n in atTop, P n → closeFit c p n) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n →
      |F (obs (p n)) - F 0| ≤ C * windowRate n ^ d) ↔ RiemannHypothesis := by
  let A := |G (0,v)|
  have pos : 0 < A := abs_pos.mpr ne
  have lo := cont.tendsto.abs.eventually (lt_mem_nhds (half_lt_self pos))
  have hi := cont.tendsto.abs.eventually (gt_mem_nhds (show A < A+1 by linarith))
  obtain ⟨r,hr,u⟩ := Metric.eventually_nhds_iff.mp (fac.and (lo.and hi))
  have cmp : ∀ᶠ n in atTop, P n →
      |squareError n|^d ≤ (2^d * (2/A)) * |F (obs (p n)) - F 0| ∧
      |F (obs (p n)) - F 0| ≤ (2^d * (A+1)) * |squareError n|^d := by
    filter_upwards [hp,direction c r hr,small.eventually (Metric.ball_mem_nhds _ hr),
      vanishes.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2))] with n a b t q
    intro e
    obtain ⟨z,hz,hv⟩ := b p (a e)
    obtain ⟨f,l,j⟩ := u (y := (s n,z)) (by rw [Prod.dist_eq]; exact max_lt t hv)
    change A/2 < |G (s n,z)| at l
    change |G (s n,z)| < A+1 at j
    change F (s n • z) - F 0 = s n ^ d * G (s n,z) at f
    rw [hz,f,abs_mul,abs_pow]
    have w := stable _ 0 (le_of_lt q) (by norm_num)
    rw [show signed 0 = 0 by simp [formula],sub_zero,sub_zero] at w
    change |squareError n| ≤ 2 * |s n| ∧ |s n| ≤ 2 * |squareError n| at w
    constructor
    · apply (pow_le_pow_left₀ (abs_nonneg _) w.1 d).trans
      rw [mul_pow,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_mul_eq_mul_div,le_div_iff₀ pos]
      linarith [mul_le_mul_of_nonneg_left l.le (abs_nonneg (s n) |> fun h => pow_nonneg h d)]
    · have y := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) w.2 d) j.le
        (abs_nonneg _) (by positivity)
      rw [mul_pow] at y
      exact y.trans_eq (by ring)
  rw [← NativePrimeSparse.sparse P K hk hm]
  constructor <;> rintro ⟨C,hC,t⟩
  · let B := 2^d * (2/A) * C
    have bp : 0 ≤ B := by unfold B; positivity
    refine ⟨B+1,by positivity,?_⟩
    filter_upwards [cmp,t] with n a b
    intro e
    have wn : 0 ≤ windowRate n := by unfold windowRate; positivity
    by_contra! bad
    have y := (a e).1.trans (mul_le_mul_of_nonneg_left (b e) (by positivity))
    rw [← mul_assoc] at y
    have z := pow_lt_pow_left₀ bad (by positivity) hd.ne'
    rw [mul_pow] at z
    exact z.not_ge (y.trans (mul_le_mul_of_nonneg_right
      ((show B ≤ B+1 by linarith).trans (le_self_pow₀ (by linarith) hd.ne')) (by positivity)))
  · refine ⟨2^d * (A+1) * C^d,by positivity,?_⟩
    filter_upwards [cmp,t] with n a b
    intro e
    rw [mul_assoc,← mul_pow]
    exact (a e).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (b e) d) (by positivity))

theorem productRH (i j : Fin 5) (hi : i ≠ 0) (hj : j ≠ 0)
    (P : ℕ → Prop) (K : ℝ) (hk : 0 ≤ K) (hm : NativePrimeSparse.mesh P K)
    (c : ℝ) (p : ℕ → Quaternion ℝ) (hp : ∀ᶠ n in atTop, P n → closeFit c p n) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n →
      |obs (p n) i * obs (p n) j| ≤ C * windowRate n ^ 2) ↔ RiemannHypothesis := by
  have a := leadingRH (fun z => z i * z j) (fun u => u.2 i * u.2 j) 2 (by decide)
    (by filter_upwards with u; simp; ring) (by fun_prop) (by simp [v,hi,hj])
    P K hk hm c p hp
  simpa using a

#print axioms productRH
#print axioms leadingRH
end
end NativePrimeLeading
