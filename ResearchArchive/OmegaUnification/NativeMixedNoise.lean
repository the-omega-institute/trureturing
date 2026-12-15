import NativeExpandingRH
import NativeGainRH
namespace NativeMixedNoise
open NativeWords NativeGainRH NativeExpandingRH Real Filter
noncomputable section

theorem criterion (Y : ℕ → ℝ) (a b B d : ℝ) (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B)
    (h : ∀ᶠ i in atTop, a*squareError i^2-B*windowRate i^2 ≤ Y i-d ∧
      Y i-d ≤ b*squareError i^2+B*windowRate i^2) :
    test Y ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,c⟩
    let Z (i : ℕ) := Y i-d-B*windowRate i^2
    have t : test Z := by
      refine ⟨C,hC,?_⟩
      filter_upwards [c,decreasing] with i e m
      obtain ⟨j,hj,v⟩ := e
      refine ⟨j,hj,?_⟩
      unfold Z
      have u := pow_le_pow_left₀ (by unfold windowRate; positivity) (m j hj.le) 2
      linarith [mul_le_mul_of_nonneg_left u hB]
    have u : ∀ᶠ i in atTop, Z i ≤ b*squareError i^2 := by
      filter_upwards [h] with i e
      unfold Z
      linarith [e.2]
    obtain ⟨K,hK,k⟩ := upper Z b u t
    apply (readout_iff_rh ∅ (fun _ => 0)).mp
    apply (dyadic_criterion _ _).mpr
    apply window_rate_of_square
    refine ⟨√((K^2+2*B)/a),by positivity,?_⟩
    filter_upwards [h,k] with i e v
    unfold Z at v
    apply le_of_sq_le_sq _ (by unfold windowRate; positivity)
    rw [sq_abs,mul_pow,sq_sqrt (by positivity : 0 ≤ (K^2+2*B)/a),
      div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith [e.1]
  · intro rh
    obtain ⟨C,hC,c⟩ := square_rate rh
    let M := b*C^2+2*B
    have hm : 0 ≤ M := by unfold M; positivity
    refine ⟨2*√M,by positivity,?_⟩
    filter_upwards [h,twice_top.eventually h,c,rate_contract,eventually_ge_atTop 1] with i x y u v hi
    refine ⟨2*i,by omega,?_⟩
    have l := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs] at l
    have z := pow_le_pow_left₀ (by unfold windowRate; positivity) v 2
    have q : windowRate (2*i)^2 ≤ windowRate i^2 := by linarith [sq_nonneg (windowRate i)]
    have w : Y i - Y (2*i) ≤ M*windowRate i^2 := by
      unfold M
      linarith [x.2,y.1,mul_le_mul_of_nonneg_left l hb.le,mul_le_mul_of_nonneg_left q hB,
        mul_nonneg ha.le (sq_nonneg (squareError (2*i)))]
    simp only [mul_pow,sq_sqrt hm]
    linarith [mul_le_mul_of_nonneg_left z hm,mul_nonneg hm (sq_nonneg (windowRate i))]

theorem mixed (X Y : ℕ → ℝ) (a b B d δ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hB : 0 ≤ B) (hd : 0 ≤ δ) (hu : δ < 1)
    (h : ∀ᶠ i in atTop, a*squareError i^2 ≤ X i ∧ X i ≤ b*squareError i^2)
    (e : ∀ᶠ i in atTop, |Y i-d-X i| ≤ δ*X i+B*windowRate i^2) :
    test Y ↔ RiemannHypothesis := by
  apply criterion Y ((1-δ)*a) ((1+δ)*b) B d (mul_pos (by linarith) ha) (by positivity) hB
  filter_upwards [h,e] with i z t
  obtain ⟨l,r⟩ := abs_le.mp t
  constructor
  · linarith [mul_le_mul_of_nonneg_left z.1 (sub_nonneg.mpr hu.le)]
  · linarith [mul_le_mul_of_nonneg_left z.2 (by positivity : 0 ≤ 1+δ)]

#print axioms mixed
#print axioms criterion
end
end NativeMixedNoise
