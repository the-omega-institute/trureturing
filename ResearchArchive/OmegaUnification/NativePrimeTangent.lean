import NativePrimeChannels
namespace NativePrimeTangent
open NativePrimeChannels NativePrimeSlack NativePrimeInvariant NativePrimeSigned
open NativePrimeSignedOrder NativePrimeOrderNoise NativeWords NativeGainRH Filter Topology
noncomputable section
abbrev E := Fin 5 → ℝ
def v : E := fun i => if i = 0 then 0 else 1
def s (n : ℕ) := signed (squareError n)

theorem small : Tendsto s atTop (𝓝 0) := by
  change Tendsto (fun n => signed (squareError n)) atTop (𝓝 0)
  simpa [formula,Function.comp_def] using
    (Real.continuous_sin.tendsto _).comp (vanishes.const_mul 2)

theorem approx (c δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ p : ℕ → Quaternion ℝ, closeFit c p n →
      ‖obs (p n) - s n • v‖ ≤ δ*|s n| := by
  filter_upwards [(small.abs.const_mul c).eventually
    (gt_mem_nhds (by simpa using (show 0 < 2*δ by positivity) : c*|(0:ℝ)| < 2*δ))] with n hn
  intro p hp
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ*|s n|)).mpr
  intro i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_sub_comm]
  have a : |s n * v i - obs (p n) i| ≤ c * |mid (squareError n) (squareError n)| := by
    by_cases h : i = 0
    · subst i
      have b := (hp.2 0).1
      change |tag (rotor _ _) - obs (p n) 0| ≤ _ at b
      rw [NativePrimeSignedOrder.forward] at b
      simpa [v] using b
    · simpa [v,h,s] using coordinate _ _ _ hp i h
  apply a.trans
  change c*|s n * s n / 2| ≤ _
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change c*|s n| < 2*δ at hn
  linarith [mul_le_mul_of_nonneg_right hn.le (abs_nonneg (s n))]

theorem expansion (F : E → ℝ) (L : E →L[ℝ] ℝ) (h : HasFDerivAt F L 0)
    (c ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p : ℕ → Quaternion ℝ, closeFit c p n →
      |F (obs (p n)) - F 0 - s n * L v| ≤ ε*|s n| := by
  let δ := ε / (2*(‖L‖+1))
  have hd : 0 < δ := by unfold δ; positivity
  have bound : ‖L‖*δ ≤ ε/2 := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have hv : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold v
    split <;> simp
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp
    (h.isLittleO.def (show 0 < ε/4 by positivity))
  filter_upwards [approx c δ hd,approx c 1 one_pos,
    small.abs.eventually (gt_mem_nhds (by simpa using half_pos hr : |(0:ℝ)| < r/2))] with n a b t
  intro p hp
  let y := obs (p n)
  have hy : ‖y‖ ≤ 2*|s n| := by
    have u := norm_sub_norm_le (obs (p n)) (s n • v)
    have w := b p hp
    have z : ‖s n • v‖ ≤ |s n| := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hv
    change ‖obs (p n)‖ ≤ _
    linarith
  have e := hh (y := y) (by rw [dist_zero_right]; linarith)
  simp only [sub_zero,Real.norm_eq_abs] at e
  have f := (L.le_opNorm (y - s n • v)).trans
    (mul_le_mul_of_nonneg_left (a p hp) (norm_nonneg _))
  rw [map_sub,map_smul,smul_eq_mul,Real.norm_eq_abs] at f
  change |F y - F 0 - s n * L v| ≤ _
  rw [show F y - F 0 - s n * L v = (F y - F 0 - L y) + (L y - s n * L v) by ring]
  apply (abs_add_le _ _).trans
  linarith [mul_le_mul_of_nonneg_right bound (abs_nonneg (s n)),
    mul_le_mul_of_nonneg_left hy he.le]

theorem tangentRH (F : E → ℝ) (L : E →L[ℝ] ℝ) (h : HasFDerivAt F L 0)
    (ne : L v ≠ 0) (P : ℕ → Prop) (K : ℝ) (hk : 0 ≤ K) (hm : NativePrimeSparse.mesh P K)
    (c : ℝ) (p : ℕ → Quaternion ℝ) (hp : ∀ᶠ n in atTop, P n → closeFit c p n) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n →
      |F (obs (p n)) - F 0| ≤ C*windowRate n) ↔ RiemannHypothesis := by
  have pos := abs_pos.mpr ne
  have cmp : ∀ᶠ n in atTop, P n →
      |L v| * |squareError n| ≤ 4*|F (obs (p n)) - F 0| ∧
      |F (obs (p n)) - F 0| ≤ 3*|L v| * |squareError n| := by
    filter_upwards [hp,expansion F L h c _ (half_pos pos),
      vanishes.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2))] with n a b u
    intro e
    have z := stable _ 0 (le_of_lt u) (by norm_num)
    rw [show signed 0 = 0 by simp [formula],sub_zero,sub_zero] at z
    have w := b p (a e)
    have l := abs_sub_abs_le_abs_sub (s n * L v) (F (obs (p n)) - F 0)
    have r := abs_sub_abs_le_abs_sub (F (obs (p n)) - F 0) (s n * L v)
    rw [abs_sub_comm (s n * L v),abs_mul] at l
    rw [abs_mul] at r
    unfold s at l r w
    constructor
    · linarith [mul_le_mul_of_nonneg_left z.1 pos.le]
    · linarith [mul_le_mul_of_nonneg_left z.2 pos.le]
  rw [← NativePrimeSparse.sparse P K hk hm]
  constructor <;> rintro ⟨C,hC,t⟩
  · refine ⟨4*C/|L v|,by positivity,?_⟩
    filter_upwards [cmp,t] with n a b
    intro e
    rw [div_mul_eq_mul_div,le_div_iff₀ pos]
    linarith [(a e).1,b e]
  · refine ⟨3*|L v| * C,by positivity,?_⟩
    filter_upwards [cmp,t] with n a b
    intro e
    rw [mul_assoc (3*|L v|)]
    exact (a e).2.trans (mul_le_mul_of_nonneg_left (b e) (by positivity))

#print axioms tangentRH
#print axioms expansion
end
end NativePrimeTangent
