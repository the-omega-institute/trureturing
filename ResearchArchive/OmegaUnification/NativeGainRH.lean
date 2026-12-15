import NativePrimeLimit
namespace NativeGainRH
open NativeWords Real Filter
open scoped Topology
noncomputable section

def test (Y : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∃ j > i,
    Y i - Y j ≤ (C*windowRate i)^2 - (C*windowRate j)^2

theorem vanishes : Tendsto squareError atTop (𝓝 0) := by
  apply (square_converges ∅).congr'
  filter_upwards with n
  rw [square_identity ∅ n (by simp),sub_neg_eq_add]
  rfl

theorem upper (Y : ℕ → ℝ) (b : ℝ)
    (h : ∀ᶠ i in atTop, Y i ≤ b*squareError i^2) (u : test Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, Y i ≤ (C*windowRate i)^2 := by
  obtain ⟨C,hC,c⟩ := u
  obtain ⟨N,v⟩ := eventually_atTop.mp (c.and h)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi
  by_contra! e
  let f (j : ℕ) := Y j - (C*windowRate j)^2
  have reach (k : ℕ) : ∃ j ≥ i+k, f i ≤ f j := by
    induction k with
    | zero => exact ⟨i,le_rfl,le_rfl⟩
    | succ k ih =>
      obtain ⟨j,hj,a⟩ := ih
      obtain ⟨m,hm,d⟩ := (v j (by omega)).1
      exact ⟨m,by omega,a.trans (by unfold f; linarith)⟩
  have z : b*(0:ℝ)^2 < f i := by unfold f; linarith
  obtain ⟨K,w⟩ := eventually_atTop.mp (((vanishes.pow 2).const_mul b).eventually (gt_mem_nhds z))
  obtain ⟨j,hj,a⟩ := reach K
  have d : b*squareError j^2 < f i := w j (by omega)
  exact d.not_ge (a.trans ((sub_le_self _ (sq_nonneg _)).trans (v j (by omega)).2))

theorem criterion (Y : ℕ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ᶠ i in atTop, a*squareError i^2 ≤ Y i ∧ Y i ≤ b*squareError i^2) :
    test Y ↔ RiemannHypothesis := by
  constructor
  · intro u
    obtain ⟨C,hC,c⟩ := upper Y b (h.mono fun _ z => z.2) u
    apply (readout_iff_rh ∅ (fun _ => 0)).mp
    apply (dyadic_criterion _ _).mpr
    apply window_rate_of_square
    refine ⟨C/√a,by positivity,?_⟩
    filter_upwards [h,c] with i d e
    apply le_of_sq_le_sq _ (by unfold windowRate; positivity)
    rw [sq_abs,div_mul_eq_mul_div,div_pow,sq_sqrt ha.le,le_div_iff₀ ha,mul_comm]
    exact d.1.trans e
  · intro rh
    obtain ⟨C,hC,c⟩ := square_rate rh
    refine ⟨2*(√b*C),by positivity,?_⟩
    filter_upwards [h,twice_top.eventually h,c,rate_contract,eventually_ge_atTop 1] with i x y u v hi
    refine ⟨2*i,by omega,?_⟩
    have z : 0 ≤ Y (2*i) := le_trans (by positivity) y.1
    have l := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs] at l
    have w : Y i ≤ (√b*C*windowRate i)^2 := by
      rw [mul_assoc,mul_pow,sq_sqrt hb.le]
      exact x.2.trans (mul_le_mul_of_nonneg_left l hb.le)
    have d := pow_le_pow_left₀ (by unfold windowRate; positivity)
      (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ √b*C)) 2
    linarith [sq_nonneg (√b*C*windowRate i)]

theorem relative (X Y : ℕ → ℝ) (a b δ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ δ) (hu : δ < 1)
    (h : ∀ᶠ i in atTop, a*squareError i^2 ≤ X i ∧ X i ≤ b*squareError i^2)
    (e : ∀ᶠ i in atTop, |Y i-X i| ≤ δ*X i) : test Y ↔ RiemannHypothesis := by
  apply criterion Y ((1-δ)*a) ((1+δ)*b) (mul_pos (by linarith) ha) (by positivity)
  filter_upwards [h,e] with i z t
  obtain ⟨l,r⟩ := abs_le.mp t
  constructor
  · linarith [mul_le_mul_of_nonneg_left z.1 (sub_nonneg.mpr hu.le)]
  · linarith [mul_le_mul_of_nonneg_left z.2 (by positivity : 0 ≤ 1+δ)]

theorem constantNoise (ε : ℝ) (he : 0 < ε) :
    (∀ᶠ i in atTop, |ε/2 - squareError i^2| ≤ ε) ∧ test (fun _ => ε/2) := by
  constructor
  · filter_upwards [(vanishes.pow 2).eventually (gt_mem_nhds
      (by linarith : (0:ℝ)^2 < ε))] with i h
    change squareError i^2 < ε at h
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (squareError i)]
  · refine ⟨0,le_rfl,?_⟩
    filter_upwards with i
    exact ⟨i+1,by omega,by simp⟩

#print axioms relative
#print axioms constantNoise
#print axioms criterion
end
end NativeGainRH
