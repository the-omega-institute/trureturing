import NativeSlotFirst
namespace NativeSlotDisk
open Real NativeSlotFirst
noncomputable section

def clip (z : ℂ) := (max 1 ‖z‖)⁻¹ • z

theorem inside (z : ℂ) : ‖clip z‖ ≤ 1 := by
  have p : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [clip,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p,mul_one]
  exact le_max_right _ _

theorem fixed (z : ℂ) (h : ‖z‖ ≤ 1) : clip z = z := by
  simp [clip,max_eq_left h]

def dot (z w : ℂ) := z.re*w.re+z.im*w.im

theorem support (z w : ℂ) (h : ‖w‖ ≤ 1) :
    dot (z-clip z) (w-clip z) ≤ 0 := by
  rcases le_total ‖z‖ 1 with p|p
  · simp [fixed z p,dot]
  have q := zero_lt_one.trans_le p
  have e : ‖clip z‖ = 1 := by
    rw [clip,max_eq_right p,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr q),
      inv_mul_cancel₀ q.ne']
  have a : z-clip z = (‖z‖-1) • clip z := by
    rw [sub_smul,one_smul]
    congr 1
    rw [clip,max_eq_right p,smul_smul,mul_inv_cancel₀ q.ne',one_smul]
  have t := sq_nonneg ‖w-clip z‖
  have b := pow_le_pow_left₀ (norm_nonneg _) h 2
  have c := congrArg (fun r : ℝ => r^2) e
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at t b c
  rw [a]
  have d : dot (clip z) (w-clip z) ≤ 0 := by
    simp only [dot,Complex.sub_re,Complex.sub_im]
    nlinarith
  simpa only [dot,Complex.smul_re,Complex.smul_im,smul_eq_mul,mul_add,mul_assoc] using
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr p) d

theorem contract (z w : ℂ) : ‖clip z-clip w‖ ≤ ‖z-w‖ := by
  have a := support z _ (inside w)
  have b := support w _ (inside z)
  have e := sq_nonneg ‖z-w-(clip z-clip w)‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [dot,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at a b e ⊢
  nlinarith only [a,b,e]

theorem diskPower (z w : ℂ) (a : ‖z‖ ≤ 1) (b : ‖w‖ ≤ 1) (n : ℕ) :
    ‖z^n-w^n‖ ≤ n*‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z^(n+1)-w^(n+1) = (z^n-w^n)*z + w^n*(z-w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow]
    push_cast
    rw [add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) a).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) b))

def decode (u : ℕ → ℝ) := clip (point u) ^ 6

theorem exactDecode (x : ℝ) :
    decode (fun k => signal (x+θ k)) = Complex.exp (↑(6*x:ℝ)*Complex.I) := by
  rw [decode,circle,fixed _ (Complex.norm_exp_ofReal_mul_I x).le,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem stable (u v : ℕ → ℝ) :
    ‖decode u - decode v‖^2 ≤ ∑ k ∈ Finset.range 18, (u k-v k)^2 := by
  have h := (diskPower _ _ (inside (point u)) (inside (point v)) 6).trans
    (mul_le_mul_of_nonneg_left (contract _ _) (by positivity))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow,Complex.sq_norm,Complex.normSq_apply]
  norm_num [point]
  nlinarith [joint u v]

#print axioms stable
#print axioms exactDecode
#print axioms contract
#print axioms diskPower
#print axioms inside
#print axioms fixed
#print axioms support
end
end NativeSlotDisk
