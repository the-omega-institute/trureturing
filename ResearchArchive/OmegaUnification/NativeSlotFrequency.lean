import NativeSlotObserved
namespace NativeSlotFrequency
open Real Filter NativeSlotWindow NativeSlotSign NativeSlotObserved NativeSlotWave
open scoped Topology
noncomputable section

variable (k : ℝ) (hk : 0 < k)

def residual (T D : ℕ → ℝ) (θ : ℝ) (n : ℕ) :=
  let u := shifted T D θ n
  k*π*boundary*u*(2*F (k*D n) u - 2*G (k*D n))

variable (T D : ℕ → ℝ) (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (r : Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary))
include hk hd hD hT r

theorem phase (θ : ℝ) (p : 0 ≤ θ) :
    Tendsto (fun n => residual k T D θ n - sin (k*(D n*T n+θ))) atTop (𝓝 0) := by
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
  have a := (NativeSlotScale.scale D (shifted T D θ) boundary b hd hD h t).2.const_mul k
  have u := NativeSlotPhaseLimit.sine (shifted T D θ) (fun n => k*D n) (k*boundary)
    (by positivity) h (a.congr' (by filter_upwards with n; ring))
  have v := u.const_mul (-2*k*π*boundary)
  rw [mul_zero] at v
  apply v.congr'
  filter_upwards [hd] with n d
  have e : k*D n*shifted T D θ n = k*(D n*T n+θ) := by
    unfold shifted
    field_simp
  dsimp only [residual]
  rw [e]
  field_simp
  ring

omit hk hd hD hT r in
theorem cancel (u v a b c : ℝ) :
    2*k*π*boundary*u*v*(a-b)/(u+v) =
    (v*(k*π*boundary*u*(2*a-c))-u*(k*π*boundary*v*(2*b-c)))/(u+v) := by
  ring

def band (θ : ℝ) (n : ℕ) :=
  let u := shifted T D θ n
  let v := shifted T D (θ+π/k) n
  2*k*π*boundary*u*v*(F (k*D n) u-F (k*D n) v)/(u+v)

theorem recoverBand (θ : ℝ) (p : 0 ≤ θ) :
    Tendsto (fun n => band k T D θ n - sin (k*(D n*T n+θ))) atTop (𝓝 0) := by
  have a := phase k hk T D hd hD hT r θ p
  have b := phase k hk T D hd hD hT r (θ+π/k) (by positivity)
  have l := a.abs.add b.abs
  simp only [abs_zero,zero_add] at l
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ l
  filter_upwards [hd,hT.eventually (eventually_gt_atTop 0)] with n d t
  dsimp only [band]
  rw [cancel k _ _ _ _ (2*G (k*D n)),
    show k*(D n*T n+(θ+π/k)) = k*(D n*T n+θ)+π by field_simp; ring,sin_add_pi]
  let u := shifted T D θ n
  let v := shifted T D (θ+π/k) n
  have hu : 0 < u := by unfold u shifted; positivity
  have hv : 0 < v := by unfold v shifted; positivity
  let x := residual k T D θ n
  let y := residual k T D (θ+π/k) n
  let s := sin (k*(D n*T n+θ))
  change |(v*x-u*y)/(u+v)-s| ≤ |x-s|+|y- -s|
  rw [div_sub' (by positivity : u+v ≠ 0),abs_div,abs_of_pos (add_pos hu hv),
    div_le_iff₀ (add_pos hu hv)]
  rw [show v*x-u*y-(u+v)*s = v*(x-s)-u*(y- -s) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hu,abs_of_pos hv]
  nlinarith [mul_nonneg hu.le (abs_nonneg (x-s)),mul_nonneg hv.le (abs_nonneg (y- -s))]

theorem pair :
    Tendsto (fun n => (band k T D 0 n - sin (k*(D n*T n)))^2 +
      (band k T D (π/(2*k)) n - cos (k*(D n*T n)))^2) atTop (𝓝 0) := by
  have a := recoverBand k hk T D hd hD hT r 0 le_rfl
  have b := recoverBand k hk T D hd hD hT r (π/(2*k)) (by positivity)
  have v := (a.pow 2).add (b.pow 2)
  rw [show (0:ℝ)^2+0^2 = 0 by norm_num] at v
  apply v.congr'
  filter_upwards with n
  rw [add_zero,show k*(D n*T n+π/(2*k)) = k*(D n*T n)+π/2 by field_simp,sin_add_pi_div_two]


omit hk in
theorem fundamental :
    Tendsto (fun n => (band 1 T D 0 n - sin (D n*T n))^2 +
      (band 1 T D (π/2) n - cos (D n*T n))^2) atTop (𝓝 0) := by
  simpa only [one_mul,mul_one] using pair 1 zero_lt_one T D hd hD hT r

def synth (θ : ℝ) (n : ℕ) :=
  2*(-band 1 T D θ n + band 2 T D θ n/2 - band 3 T D θ n/3 +
    band 4 T D θ n/4 - band 5 T D θ n/5) + band 6 T D θ n/6

omit hk in
theorem reproduce (θ : ℝ) (p : 0 ≤ θ) :
    Tendsto (fun n => synth T D θ n - reading T D θ n) atTop (𝓝 0) := by
  have e := fun j hj => recoverBand j hj T D hd hD hT r θ p
  have a := (((((e 1 (by norm_num)).neg.add ((e 2 (by norm_num)).div_const 2)).sub
    ((e 3 (by norm_num)).div_const 3)).add ((e 4 (by norm_num)).div_const 4)).sub
    ((e 5 (by norm_num)).div_const 5)).const_mul 2
  have b := (a.add ((e 6 (by norm_num)).div_const 6)).sub (single T D hd hD hT r θ p)
  simp only [neg_zero,zero_div,zero_add,sub_zero,mul_zero] at b
  apply b.congr'
  filter_upwards with n
  unfold synth S
  ring_nf

omit hk in
theorem simultaneous (θ : Fin 18 → ℝ) (p : ∀ i, 0 ≤ θ i) :
    Tendsto (fun n => ∑ i, (synth T D (θ i) n - reading T D (θ i) n)^2) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ (fun i _ =>
    (reproduce T D hd hD hT r (θ i) (p i)).pow 2)

#print axioms simultaneous
#print axioms reproduce
#print axioms fundamental
#print axioms pair
#print axioms phase
#print axioms cancel
#print axioms recoverBand
end
end NativeSlotFrequency
