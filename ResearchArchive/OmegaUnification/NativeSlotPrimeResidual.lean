import NativeSlotPrimeHalf
import NativeSlotObserved
namespace NativeSlotPrimeResidual
open Real Filter NativeSlotWindow NativeSlotSign NativeSlotObserved NativeSlotWave NativeSlotPrimeSeries
open scoped Topology
noncomputable section

def residual (T D : ℕ → ℝ) (θ : ℝ) (n : ℕ) :=
  let u := shifted T D θ n
  6*π*boundary*u*(2*F (6*D n) u - prime (6*D n))

variable (rh : RiemannHypothesis) (T D : ℕ → ℝ) (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (r : Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary))
include rh hd hD hT r

theorem phase (θ : ℝ) (p : 0 ≤ θ) :
    Tendsto (fun n => residual T D θ n - sin (6*(D n*T n+θ))) atTop (𝓝 0) := by
  have h : Tendsto (shifted T D θ) atTop atTop := by
    apply tendsto_atTop_mono' _ _ hT
    filter_upwards [hd] with n d
    exact le_add_of_nonneg_right (div_nonneg p d.le)
  have t : Tendsto (fun n => shifted T D θ n*D n/L (D n)) atTop (𝓝 boundary) := by
    have u := r.add ((tendsto_const_nhds (x := θ)).div_atTop (grows D hd hD))
    rw [add_zero] at u
    apply u.congr'
    filter_upwards [hd] with n d
    rw [shifted,add_mul,div_mul_cancel₀ _ d.ne',add_div]

  have b := NativeSlotWindow.pos
  have a := (NativeSlotScale.scale D (shifted T D θ) boundary b hd hD h t).2.const_mul (6:ℝ)
  have u := NativeSlotPhaseLimit.sine (shifted T D θ) (fun n => 6*D n) (6*boundary)
    (by positivity) h (a.congr' (by filter_upwards with n; ring))
  have v := u.const_mul (-12*π*boundary)
  rw [mul_zero] at v
  apply v.congr'
  filter_upwards [hd] with n d
  have e : 6*D n*shifted T D θ n = 6*(D n*T n+θ) := by
    unfold shifted
    field_simp
  dsimp only [residual]
  rw [e,NativeSlotPrimeHalf.twice rh _ (by positivity)]
  field_simp
  ring

theorem agree (θ : ℝ) (p : 0 ≤ θ) :
    Tendsto (fun n => residual T D θ n - six T D θ n) atTop (𝓝 0) := by
  simpa only [sub_sub_sub_cancel_right,sub_zero] using
    (phase rh T D hd hD hT r θ p).sub (recover T D hd hD hT r θ p)

theorem pair :
    Tendsto (fun n => (residual T D 0 n - sin (6*(D n*T n)))^2 +
      (residual T D (π/12) n - cos (6*(D n*T n)))^2) atTop (𝓝 0) := by
  have a := phase rh T D hd hD hT r 0 le_rfl
  have b := phase rh T D hd hD hT r (π/12) (by positivity)
  have v := (a.pow 2).add (b.pow 2)
  rw [show (0:ℝ)^2+0^2 = 0 by norm_num] at v
  apply v.congr'
  filter_upwards with n
  rw [add_zero,show 6*(D n*T n+π/12) = 6*(D n*T n)+π/2 by ring,sin_add_pi_div_two]


theorem survives : ∀ᶠ n in atTop,
    1/4 < (residual T D 0 n)^2 + (residual T D (π/12) n)^2 := by
  filter_upwards [(pair rh T D hd hD hT r).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with n h
  let a := residual T D 0 n
  let b := residual T D (π/12) n
  let x := 6*(D n*T n)
  change (a-sin x)^2+(b-cos x)^2 < 1/4 at h
  change 1/4 < a^2+b^2
  nlinarith [sin_sq_add_cos_sq x,sq_nonneg (2*a-sin x),sq_nonneg (2*b-cos x)]

#print axioms survives
#print axioms phase
#print axioms agree
#print axioms pair
end
end NativeSlotPrimeResidual
