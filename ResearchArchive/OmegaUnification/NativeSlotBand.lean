import NativeSlotObserved
namespace NativeSlotBand
open Real Filter NativeSlotWindow NativeSlotSign NativeSlotObserved NativeSlotWave
open scoped Topology
noncomputable section

def residual (T D : ℕ → ℝ) (θ : ℝ) (n : ℕ) :=
  let u := shifted T D θ n
  6*π*boundary*u*(2*F (6*D n) u - 2*G (6*D n))

variable (T D : ℕ → ℝ) (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (r : Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary))
include hd hD hT r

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
  rw [e]
  field_simp
  ring

omit hd hD hT r in
theorem cancel (u v a b c : ℝ) :
    12*π*boundary*u*v*(a-b)/(u+v) =
    (v*(6*π*boundary*u*(2*a-c))-u*(6*π*boundary*v*(2*b-c)))/(u+v) := by
  ring

def band (θ : ℝ) (n : ℕ) :=
  let u := shifted T D θ n
  let v := shifted T D (θ+π/6) n
  12*π*boundary*u*v*(F (6*D n) u-F (6*D n) v)/(u+v)

theorem recoverBand (θ : ℝ) (p : 0 ≤ θ) :
    Tendsto (fun n => band T D θ n - sin (6*(D n*T n+θ))) atTop (𝓝 0) := by
  have a := phase T D hd hD hT r θ p
  have b := phase T D hd hD hT r (θ+π/6) (by positivity)
  have l := a.abs.add b.abs
  simp only [abs_zero,zero_add] at l
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ l
  filter_upwards [hd,hT.eventually (eventually_gt_atTop 0)] with n d t
  dsimp only [band]
  rw [cancel _ _ _ _ (2*G (6*D n)),
    show 6*(D n*T n+(θ+π/6)) = 6*(D n*T n+θ)+π by ring,sin_add_pi]
  let u := shifted T D θ n
  let v := shifted T D (θ+π/6) n
  have hu : 0 < u := by unfold u shifted; positivity
  have hv : 0 < v := by unfold v shifted; positivity
  let x := residual T D θ n
  let y := residual T D (θ+π/6) n
  let s := sin (6*(D n*T n+θ))
  change |(v*x-u*y)/(u+v)-s| ≤ |x-s|+|y- -s|
  rw [div_sub' (by positivity : u+v ≠ 0),abs_div,abs_of_pos (add_pos hu hv),
    div_le_iff₀ (add_pos hu hv)]
  rw [show v*x-u*y-(u+v)*s = v*(x-s)-u*(y- -s) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hu,abs_of_pos hv]
  nlinarith [mul_nonneg hu.le (abs_nonneg (x-s)),mul_nonneg hv.le (abs_nonneg (y- -s))]

theorem pair :
    Tendsto (fun n => (band T D 0 n - sin (6*(D n*T n)))^2 +
      (band T D (π/12) n - cos (6*(D n*T n)))^2) atTop (𝓝 0) := by
  have a := recoverBand T D hd hD hT r 0 le_rfl
  have b := recoverBand T D hd hD hT r (π/12) (by positivity)
  have v := (a.pow 2).add (b.pow 2)
  rw [show (0:ℝ)^2+0^2 = 0 by norm_num] at v
  apply v.congr'
  filter_upwards with n
  rw [add_zero,show 6*(D n*T n+π/12) = 6*(D n*T n)+π/2 by ring,sin_add_pi_div_two]


#print axioms pair
#print axioms phase
#print axioms cancel
#print axioms recoverBand
end
end NativeSlotBand
