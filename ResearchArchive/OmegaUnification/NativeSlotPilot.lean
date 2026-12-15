import NativeSlotOffset
namespace NativeSlotPilot
open Real Finset NativeSlotOffset NativeSlotFirst
noncomputable section

def seq (u : V) (k : ℕ) := if h : k < 18 then remove u ⟨k,h⟩ else 0
def pilot (u : V) := point (seq u)
def phase (u : V) := Complex.arg (pilot u)
def energyAt (u : V) (x : ℝ) := ∑ i, (remove u i - data x i)^2

theorem invariantPilot (u : V) (c : ℝ) : pilot (fun i => u i+c) = pilot u := by
  have e : seq (fun i => u i+c) = seq u := by
    funext k
    simp only [seq,invariant]
  rw [pilot,pilot,e]

theorem estimate (u : V) (x : ℝ) :
    ‖pilot u - Complex.exp (x*Complex.I)‖^2 ≤ energyAt u x / 36 := by
  have h := joint (seq u) (fun k => signal (x+θ k))
  rw [← Fin.sum_univ_eq_sum_range (fun k => (seq u k - signal (x+θ k))^2) 18] at h
  rw [pilot,← circle x,Complex.sq_norm,Complex.normSq_apply,add_comm]
  simpa only [Complex.sub_re,Complex.sub_im,point,seq,dite_eq_left (Fin.isLt _),Fin.eta,
    data,energyAt,pow_two] using h

theorem unitError (u : V) (x : ℝ) :
    ‖Complex.exp (phase u*Complex.I) - Complex.exp (x*Complex.I)‖^2 ≤ energyAt u x / 9 := by
  let z := pilot u
  let w := Complex.exp (x*Complex.I)
  let v := Complex.exp (phase u*Complex.I)
  have a : ‖w‖ = 1 := by simp [w,Complex.norm_exp]
  have b : ‖v‖ = 1 := by simp [v,Complex.norm_exp]
  have j : (‖z‖ : ℂ)*v = z := Complex.norm_mul_exp_arg_mul_I z
  have e : ‖v-z‖ ≤ ‖z-w‖ := by
    calc
      _ = ‖(1-(‖z‖ : ℂ))*v‖ := by rw [sub_mul,one_mul,j]
      _ = |‖z‖-‖w‖| := by
        rw [norm_mul,b,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs,a,abs_sub_comm]
      _ ≤ _ := abs_norm_sub_norm_le _ _
  have t := dist_triangle v z w
  simp only [dist_eq_norm] at t
  have m : ‖v-w‖ ≤ 2*‖z-w‖ := by linarith
  have k : ‖z-w‖^2 ≤ energyAt u x / 36 := estimate u x
  change ‖v-w‖^2 ≤ _
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) m 2]

theorem nonzero (u : V) (x : ℝ) (h : energyAt u x < 36) : pilot u ≠ 0 := by
  intro e
  have j := estimate u x
  simp [e,Complex.norm_exp] at j
  linarith

theorem exactCircle (x c : ℝ) :
    Complex.exp (phase (fun i => data x i + c)*Complex.I) = Complex.exp (x*Complex.I) := by
  unfold phase
  rw [invariantPilot]
  have e : energyAt (data x) x = 0 := by simp [energyAt,remove,zeroMean]
  have l := unitError (data x) x
  rw [e,zero_div] at l
  apply sub_eq_zero.mp
  simpa [phase] using l

#print axioms exactCircle
#print axioms nonzero
#print axioms invariantPilot
#print axioms estimate
#print axioms unitError
end
end NativeSlotPilot
