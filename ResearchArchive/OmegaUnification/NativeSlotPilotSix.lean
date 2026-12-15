import NativeSlotPilotCost
namespace NativeSlotPilotSix
open Real Finset NativeSlotOffset NativeSlotFirst NativeSlotPilot NativeSlotPilotCost
noncomputable section

def wave (x : ℝ) := Complex.exp (x*Complex.I)
def total (u : V) (y x : ℝ) :=
  ∑ i, (5*remove u i + data y i - 6*data x i)^2

theorem projectMix (u : V) (y x : ℝ) :
    ‖5*pilot u + wave y - 6*wave x‖^2 ≤ total u y x / 36 := by
  let f := fun k => signal (y+θ k)
  let g := fun k => signal (x+θ k)
  let a := fun k => 5*seq u k + f k
  let b := fun k => 6*g k
  have e : point a = 5*pilot u + wave y := by
    rw [wave,← circle]
    apply Complex.ext <;> simp [point,pilot,project,a,f,add_mul,mul_assoc,sum_add_distrib,← mul_sum] <;> ring
  have j : point b = 6*wave x := by
    rw [wave,← circle]
    apply Complex.ext <;> simp [point,project,b,g,mul_assoc,← mul_sum] <;> ring
  rw [← e,← j,Complex.sq_norm,Complex.normSq_apply,add_comm]
  have k := joint a b
  rw [← Fin.sum_univ_eq_sum_range (fun i => (a i-b i)^2) 18] at k
  simpa only [Complex.sub_re,Complex.sub_im,point,a,b,f,g,seq,dite_eq_left (Fin.isLt _),
    Fin.eta,data,total,pow_two] using k

theorem radial (r : ℝ) (v w : ℂ) (a : ‖v‖ = 1) (b : ‖w‖ = 1) :
    ‖5*((r:ℂ)*v)+v-6*w‖^2 =
      25*(r-1)^2 + 6*(5*r+1)*‖v-w‖^2 := by
  have hv : v.re*v.re+v.im*v.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,a]; norm_num
  have hw : w.re*w.re+w.im*w.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,b]; norm_num
  simp [Complex.sq_norm,Complex.normSq_apply]
  linear_combination ((5*r+1)^2-6*(5*r+1))*hv + (36-6*(5*r+1))*hw

theorem six (u : V) (x : ℝ) (h : energyAt u x ≤ 9/16) :
    energyAt u (phase u) ≤ 6 * energyAt u x := by
  let z := pilot u
  let w := wave x
  let v := wave (phase u)
  have a : ‖w‖ = 1 := by simp [w,wave,Complex.norm_exp]
  have b : ‖v‖ = 1 := by simp [v,wave,Complex.norm_exp]
  have j : (‖z‖ : ℂ)*v = z := Complex.norm_mul_exp_arg_mul_I z
  have e : ‖z-w‖^2 ≤ energyAt u x / 36 := estimate u x
  have l := (abs_le.mp (abs_norm_sub_norm_le z w)).1
  rw [a] at l
  have p : 7/8 ≤ ‖z‖ := by nlinarith
  have r := radial ‖z‖ v w b a
  rw [j] at r
  have m : ‖5*z+v-6*w‖^2 ≤ total u (phase u) x / 36 := projectMix u _ _
  have q : 1134 * ‖v-w‖^2 ≤ total u (phase u) x := by
    nlinarith only [m,r,sq_nonneg (‖z‖-1),sq_nonneg ‖v-w‖,
      mul_le_mul_of_nonneg_right p (sq_nonneg ‖v-w‖)]
  have c : (∑ i, (data (phase u) i-data x i)^2) ≤ 189*‖v-w‖^2 := curve _ _
  have t (i : Fin 18) :
      (5*remove u i + data (phase u) i - 6*data x i)^2 =
      30*(remove u i-data x i)^2 + 6*(data (phase u) i-data x i)^2 -
      5*(remove u i-data (phase u) i)^2 := by ring
  unfold total at q
  simp only [t,sum_sub_distrib,sum_add_distrib,← mul_sum] at q
  unfold energyAt
  linarith only [q,c]

theorem test (u : V) (x : ℝ) (h : energyAt u x ≤ 7/20000) :
    energyAt u (phase u) ≤ 21/10000 := by
  linarith [six u x (by linarith)]

#print axioms test
#print axioms six
#print axioms radial
#print axioms projectMix
end
end NativeSlotPilotSix
