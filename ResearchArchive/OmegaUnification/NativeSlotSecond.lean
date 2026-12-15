import NativeSlotDisk
namespace NativeSlotSecond
open Real Finset NativeSlotFirst NativeSlotDisk
noncomputable section

theorem tone (x a : ℝ) (j : ℕ) (p : 1 ≤ j) (q : j ≤ 6) :
    ∑ k ∈ range 18, sin (j*(x+θ k))*cos (a+2*θ k) =
      if j = 2 then 9*sin (2*x-a) else 0 := by
  have e (k : ℕ) : sin (j*(x+θ k))*cos (a+2*θ k) =
      (sin ((j*x+a)+(↑(j+2):ℝ)*θ k) + sin ((j*x-a)+(j-2)*θ k))/2 := by
    push_cast
    rw [show j*x+a+(j+2)*θ k = j*(x+θ k)+(a+2*θ k) by ring,
      show j*x-a+(j-2)*θ k = j*(x+θ k)-(a+2*θ k) by ring, sin_add,sin_sub]
    ring
  simp_rw [e]
  rw [← sum_div,sum_add_distrib,cancel _ _ (by omega) (by omega)]
  by_cases h : j = 2
  · subst j
    norm_num
    ring
  rw [ite_eq_right h]
  rcases lt_or_gt_of_ne h with l|l
  · have t : j = 1 := by omega
    subst j
    have z (k : ℕ) : sin ((↑(1:ℕ)*x-a)+(↑(1:ℕ)-2:ℝ)*θ k) =
        -sin ((a-x)+(↑(1:ℕ):ℝ)*θ k) := by
      rw [← sin_neg]
      congr 1
      push_cast
      ring
    simp_rw [z]
    rw [sum_neg_distrib,cancel _ _ (by decide) (by decide)]
    norm_num
  rw [show (j:ℝ)-2 = ↑(j-2) by rw [Nat.cast_sub l.le]; norm_num, cancel _ _ (by omega) (by omega)]
  norm_num

def project (u : ℕ → ℝ) (a : ℝ) :=
  (∑ k ∈ range 18, u k*cos (a+2*θ k))/9

theorem exactRead (x a : ℝ) :
    project (fun k => signal (x+θ k)) a = sin (2*x-a) := by
  have h1 := tone x a 1 (by decide) (by decide)
  have h2 := tone x a 2 (by decide) (by decide)
  have h3 := tone x a 3 (by decide) (by decide)
  have h4 := tone x a 4 (by decide) (by decide)
  have h5 := tone x a 5 (by decide) (by decide)
  have h6 := tone x a 6 (by decide) (by decide)
  norm_num at h1 h2 h3 h4 h5 h6
  unfold project signal
  simp only [add_mul,sub_mul,neg_mul,div_mul_eq_mul_div,mul_assoc,
    sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← sum_div,← mul_sum]
  rw [h1,h2,h3,h4,h5,h6]
  ring


theorem joint (u v : ℕ → ℝ) :
    (project u 0 - project v 0)^2 + (project u (-(π/2)) - project v (-(π/2)))^2 ≤
      (∑ k ∈ range 18, (u k-v k)^2) / 9 := by
  let a := project u 0 - project v 0
  let b := project u (-(π/2)) - project v (-(π/2))
  have c := cancel (π/2) 4 (by decide) (by decide)
  have d := cancel 0 4 (by decide) (by decide)
  have e (k : ℕ) : sin (π/2+(↑(4:ℕ):ℝ)*θ k) = 2*cos ((2*θ k))^2-1 := by
    push_cast
    rw [add_comm,sin_add_pi_div_two,show 4*θ k=2*(2*θ k) by ring,cos_two_mul]
  simp only [e,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at c
  have j : ∑ k ∈ range 18, cos ((2*θ k))^2 = 9 := by norm_num at c; linarith
  have l : ∑ k ∈ range 18, sin ((2*θ k))^2 = 9 := by
    simp_rw [sin_sq]
    rw [sum_sub_distrib,j]
    norm_num
  have m : ∑ k ∈ range 18, sin ((2*θ k))*cos ((2*θ k)) = 0 := by
    norm_num at d
    simp_rw [show ∀ k, sin (4*θ k)=2*(sin (2*θ k)*cos (2*θ k)) by intro k; rw [show 4*θ k=2*(2*θ k) by ring,sin_two_mul,mul_assoc]] at d
    rw [← mul_sum] at d
    linarith
  have x : ∑ k ∈ range 18, (u k-v k)*cos ((2*θ k)) = 9*a := by
    simp only [a,project,zero_add,sub_mul,sum_sub_distrib]
    ring
  have y : ∑ k ∈ range 18, (u k-v k)*sin ((2*θ k)) = 9*b := by
    simp only [b,project,cos_add,cos_neg,sin_neg,sin_pi_div_two,cos_pi_div_two,
      zero_mul,neg_mul,one_mul,zero_sub,neg_neg,sub_mul,sum_sub_distrib]
    ring
  have r (k : ℕ) : 0 ≤ (u k-v k)^2 + -2*a*((u k-v k)*cos ((2*θ k))) +
      -2*b*((u k-v k)*sin ((2*θ k))) + a^2*cos ((2*θ k))^2 + b^2*sin ((2*θ k))^2 +
      2*a*b*(sin ((2*θ k))*cos ((2*θ k))) := by
    nlinarith only [sq_nonneg (u k-v k-a*cos ((2*θ k))-b*sin ((2*θ k)))]
  have z := Finset.sum_nonneg (s := range 18) (fun k _ => r k)
  simp only [sum_add_distrib,← mul_sum,x,y,j,l,m] at z
  change a^2+b^2 ≤ _
  linarith

def second (u : ℕ → ℝ) : ℂ := ⟨project u (-(π/2)),project u 0⟩
def cube (u : ℕ → ℝ) := clip (second u) ^ 3

theorem exactCube (x : ℝ) :
    cube (fun k => signal (x+θ k)) = Complex.exp (↑(6*x:ℝ)*Complex.I) := by
  have c : second (fun k => signal (x+θ k)) = Complex.exp (↑(2*x:ℝ)*Complex.I) := by
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    apply Complex.ext <;> simp only [second,exactRead,sub_zero,sub_neg_eq_add,sin_add_pi_div_two,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring
  rw [cube,c,fixed _ (Complex.norm_exp_ofReal_mul_I _).le,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem cubeBound (u v : ℕ → ℝ) :
    ‖cube u - cube v‖^2 ≤ ∑ k ∈ range 18, (u k-v k)^2 := by
  have h := (diskPower _ _ (inside (second u)) (inside (second v)) 3).trans
    (mul_le_mul_of_nonneg_left (contract _ _) (by positivity))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow,Complex.sq_norm,Complex.normSq_apply]
  norm_num [second]
  nlinarith [joint u v]

def half (u : ℕ → ℝ) (k : ℕ) := if k < 9 then u (9+k) else u (k-9)
def oddPart (u : ℕ → ℝ) (k : ℕ) := (u k-half u k)/2
def evenPart (u : ℕ → ℝ) (k : ℕ) := (u k+half u k)/2

theorem splitEnergy (u v : ℕ → ℝ) :
    (∑ k ∈ range 18, (oddPart u k-oddPart v k)^2) +
    (∑ k ∈ range 18, (evenPart u k-evenPart v k)^2) =
    ∑ k ∈ range 18, (u k-v k)^2 := by
  rw [← sum_add_distrib,show 18 = 9+9 by decide,sum_range_add,sum_range_add,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  simp only [oddPart,evenPart,half,mem_range.mp hk,ite_true,
    show ¬9+k < 9 by omega,ite_false,Nat.add_sub_cancel_left]
  ring

theorem preserve (u : ℕ → ℝ) :
    decode (oddPart u) = decode u ∧ cube (evenPart u) = cube u := by
  have t (k : ℕ) : θ (9+k) = θ k+π := by unfold θ; push_cast; ring
  have a (x : ℝ) : NativeSlotFirst.project (oddPart u) x = NativeSlotFirst.project u x := by
    unfold NativeSlotFirst.project
    rw [show 18 = 9+9 by decide,sum_range_add,sum_range_add,
      ← sum_add_distrib,← sum_add_distrib]
    congr 2
    apply sum_congr rfl
    intro k hk
    simp only [oddPart,half,mem_range.mp hk,ite_true,show ¬9+k < 9 by omega,
      ite_false,Nat.add_sub_cancel_left,t,← add_assoc,cos_add_pi]
    ring
  have b (x : ℝ) : project (evenPart u) x = project u x := by
    unfold project
    rw [show 18 = 9+9 by decide,sum_range_add,sum_range_add,
      ← sum_add_distrib,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro k hk
    simp only [evenPart,half,mem_range.mp hk,ite_true,show ¬9+k < 9 by omega,
      ite_false,Nat.add_sub_cancel_left,t,mul_add,← add_assoc,cos_add_two_pi]
    ring
  simp only [decode,point,cube,second,a,b,and_self]

def blend (u : ℕ → ℝ) := (decode u + cube u)/2

theorem perfect (x : ℝ) :
    blend (fun k => signal (x+θ k)) = Complex.exp (↑(6*x:ℝ)*Complex.I) := by
  rw [blend,exactDecode,exactCube]
  ring

theorem gain (u v : ℕ → ℝ) :
    ‖blend u-blend v‖^2 ≤ (∑ k ∈ range 18, (u k-v k)^2)/2 := by
  have a := NativeSlotDisk.stable (oddPart u) (oddPart v)
  have b := cubeBound (evenPart u) (evenPart v)
  rw [(preserve u).1,(preserve v).1] at a
  rw [(preserve u).2,(preserve v).2] at b
  have h := add_le_add a b
  rw [splitEnergy] at h
  rw [show blend u-blend v = ((decode u-decode v)+(cube u-cube v))/2 by unfold blend; ring,
    norm_div,Complex.norm_ofNat,div_pow]
  have z := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (decode u-decode v) (cube u-cube v)) 2
  nlinarith only [h,z,sq_nonneg (‖decode u-decode v‖-‖cube u-cube v‖)]

#print axioms preserve
#print axioms perfect
#print axioms gain
#print axioms exactCube
#print axioms cubeBound
#print axioms splitEnergy
#print axioms joint
#print axioms tone
#print axioms exactRead
end
end NativeSlotSecond
