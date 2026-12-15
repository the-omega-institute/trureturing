import NativeHopfOrderPeak
import NativeGainRH
namespace NativePrimeOrderRH
open NativeWords NativeHopfOrderPeak NativeHopfPeak NativeHopfStability NativeGainRH Filter Real
noncomputable section

def signal (s : ℝ) :=
  let c := √(1-s^2)
  peak (axis 1 0) (axis 0 1) (X c s * Y c s) (Y c s * X c s)

theorem formula (s : ℝ) (h : s^2 ≤ 1) :
    signal s = 16*s^4*(1-s^2) := by
  have e : (√(1-s^2))^2 + s^2 = 1 := by rw [sq_sqrt (by linarith)]; ring
  unfold signal
  dsimp only
  rw [aligned e e,max_self,sq_sqrt (by linarith)]
  ring

theorem bounds : ∀ᶠ n in atTop,
    squareError n ^ 4 ≤ signal (squareError n) ∧
    signal (squareError n) ≤ (2*squareError n)^4 := by
  filter_upwards [(vanishes.pow 2).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)^2 < 1/2))] with n h
  change squareError n ^ 2 < 1/2 at h
  rw [formula _ (by linarith)]
  constructor <;> linarith [mul_nonneg (show 0 ≤ squareError n ^ 4 by positivity)
    (show 0 ≤ 1/2-squareError n^2 by linarith),show 0 ≤ squareError n^6 by positivity,
    show 0 ≤ squareError n^4 by positivity]

theorem orderRH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, signal (squareError n) ≤ (C*windowRate n)^4) ↔
    RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,h⟩
    apply (readout_iff_rh ∅ (fun _ => 0)).mp
    apply (dyadic_criterion _ _).mpr
    apply window_rate_of_square
    refine ⟨C,hC,?_⟩
    filter_upwards [bounds,h] with n a b
    by_contra! e
    have d := pow_lt_pow_left₀ e (by unfold windowRate; positivity) (by decide : 4 ≠ 0)
    rw [show |squareError n|^4 = squareError n^4 by
      rw [show 4 = 2*2 by decide,pow_mul,sq_abs,pow_mul]] at d
    exact d.not_ge (a.1.trans b)
  · intro rh
    obtain ⟨C,hC,h⟩ := square_rate rh
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [bounds,h] with n a b
    apply a.2.trans
    rw [mul_assoc,show (2*squareError n)^4 = (2*|squareError n|)^4 by
      rw [mul_pow,mul_pow,show 4 = 2*2 by decide,pow_mul (|_|),sq_abs,pow_mul (squareError n)]]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4

#print axioms formula
#print axioms bounds
#print axioms orderRH
end
end NativePrimeOrderRH
