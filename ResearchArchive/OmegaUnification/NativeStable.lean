import NativeRobust

namespace NativeWords.Hex
set_option maxHeartbeats 3000000

def delta (q : Quaternion ℚ) (g : Fin 64) :=
  (step g q).re^2 - (step (reverseGate g) q).re^2

noncomputable section

theorem cast_gap (q : Quaternion ℚ) (g : Fin 64) : gap q g = |(delta q g : ℝ)| := by
  simp [gap,delta]

theorem four_energy (q : Quaternion ℚ) (e : ℝ)
    (ha : gap q 1 ≤ e) (hb : gap q 3 ≤ e) (hc : gap q 5 ≤ e) (hd : gap q 19 ≤ e) :
    (q.imI : ℝ)^2 + (q.imJ : ℝ)^2 + (q.imK : ℝ)^2 ≤ 7*e := by
  have h1 : delta q 1 - delta q 19 = -2*q.imI*q.imK := by
    norm_num [delta,step,reverseGate,spin,sign,Fin.val_ofNat]
    ring
  have h2 : delta q 3 ^ 2 = (q.imJ^2 - q.imK^2)^2 := by
    norm_num [delta,step,reverseGate,spin,sign,Fin.val_ofNat]
    ring
  have h3 : delta q 5 ^ 2 = (q.imI^2 - q.imK^2)^2 := by
    norm_num [delta,step,reverseGate,spin,sign,Fin.val_ofNat]
    ring
  have he : 0 ≤ e := (abs_nonneg _).trans ha
  rw [cast_gap] at ha hb hc hd
  have h : (delta q 1 : ℝ) - delta q 19 = -2*(q.imI : ℝ)*q.imK := by exact_mod_cast h1
  have hij : |(q.imJ : ℝ)^2 - (q.imK : ℝ)^2| ≤ e := by
    rw [← abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp (show (delta q 3 : ℝ)^2 =
      ((q.imJ : ℝ)^2 - (q.imK : ℝ)^2)^2 by exact_mod_cast h2))]
    exact hb
  have hik : |(q.imI : ℝ)^2 - (q.imK : ℝ)^2| ≤ e := by
    rw [← abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp (show (delta q 5 : ℝ)^2 =
      ((q.imI : ℝ)^2 - (q.imK : ℝ)^2)^2 by exact_mod_cast h3))]
    exact hc
  have hp : |(q.imI : ℝ)*q.imK| ≤ e := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
      (abs_le.mp hd).1,(abs_le.mp hd).2]
  have hm : (q.imI : ℝ)^2 ≤ e ∨ (q.imK : ℝ)^2 ≤ e := by
    by_contra! hn
    have hh := mul_lt_mul_of_pos_right hn.1 (he.trans_lt hn.2)
    have hh2 := mul_le_mul_of_nonneg_left hn.2.le he
    nlinarith [sq_abs ((q.imI : ℝ)*q.imK),pow_le_pow_left₀ (abs_nonneg _) hp 2]
  rcases hm with h|h <;> linarith [(abs_le.mp hij).2,(abs_le.mp hik).1,(abs_le.mp hik).2]

theorem sq_step (q : Quaternion ℚ) (g : Fin 64) :
    (step g q).re^2 ≤ Quaternion.normSq q := by
  rw [← step_norm g q,Quaternion.normSq_def']
  nlinarith

theorem raw_control (q : Quaternion ℚ) (hn : Quaternion.normSq q = 1) (g : Fin 64) :
    delta q g ^ 2 ≤ 16 * (q.imI^2 + q.imJ^2 + q.imK^2) := by
  let v : Quaternion ℚ := ⟨0,q.imI,q.imJ,q.imK⟩
  have lin (j : Fin 64) : (step j q).re = q.re * (step j 1).re + (step j v).re := by
    simp [step,v]
    ring
  have hr : ∀ j : Fin 64, (step j 1).re = (step (reverseGate j) 1).re := by
    decide +kernel
  have hsum : ((step g q).re + (step (reverseGate g) q).re)^2 ≤ 4 := by
    nlinarith [sq_step q g,sq_step q (reverseGate g),
      sq_nonneg ((step g q).re - (step (reverseGate g) q).re)]
  have hdiff : ((step g q).re - (step (reverseGate g) q).re)^2 ≤
      4*(q.imI^2+q.imJ^2+q.imK^2) := by
    have hv : Quaternion.normSq v = q.imI^2+q.imJ^2+q.imK^2 := by
      simp [Quaternion.normSq_def',v]
    rw [lin g,lin (reverseGate g),hr g,add_sub_add_left_eq_sub,← hv]
    nlinarith [sq_step v g,sq_step v (reverseGate g),
      sq_nonneg ((step g v).re + (step (reverseGate g) v).re)]
  rw [delta,sq_sub_sq,mul_pow]
  linarith [mul_le_mul hsum hdiff (sq_nonneg _) (by norm_num)]

theorem stable_four (q : Quaternion ℚ) (hn : Quaternion.normSq q = 1) (e : ℝ)
    (ha : gap q 1 ≤ e) (hb : gap q 3 ≤ e) (hc : gap q 5 ≤ e) (hd : gap q 19 ≤ e)
    (g : Fin 64) : gap q g ^ 2 ≤ 112*e := by
  have hu : (delta q g : ℝ)^2 ≤ 16*((q.imI : ℝ)^2+(q.imJ : ℝ)^2+(q.imK : ℝ)^2) := by
    exact_mod_cast raw_control q hn g
  rw [cast_gap,sq_abs]
  linarith [four_energy q e ha hb hc hd]

theorem axis_gaps (w x : ℚ) :
    let q : Quaternion ℚ := ⟨w,x,0,0⟩
    gap q 1 = 0 ∧ gap q 3 = 0 ∧ gap q 5 = (x:ℝ)^2 ∧ gap q 19 = 0 ∧
      gap q 4 = |(w:ℝ)*x| := by
  dsimp only
  simp only [cast_gap]
  norm_num [delta,step,reverseGate,spin,sign,Fin.val_ofNat]
  ring_nf
  simp [abs_neg,abs_mul]

theorem no_linear (C : ℝ) :
    ∃ (q : Quaternion ℚ) (e : ℝ), Quaternion.normSq q = 1 ∧
      gap q 1 ≤ e ∧ gap q 3 ≤ e ∧ gap q 5 ≤ e ∧ gap q 19 ≤ e ∧ C*e < gap q 4 := by
  obtain ⟨t,ht,hu⟩ := exists_rat_btwn (show (0:ℝ) < 1/(4*(|C|+1)) by positivity)
  have h := (lt_div_iff₀ (by positivity : (0:ℝ) < 4*(|C|+1))).mp hu
  have hs : (t:ℝ) < 1/2 := by nlinarith [mul_nonneg ht.le (abs_nonneg C)]
  let w := (1-t^2)/(1+t^2)
  let x := 2*t/(1+t^2)
  have hw : (w:ℝ) = (1-(t:ℝ)^2)/(1+(t:ℝ)^2) := by simp [w]
  have hx : (x:ℝ) = 2*(t:ℝ)/(1+(t:ℝ)^2) := by simp [x]
  have hp : 0 < (x:ℝ) := by rw [hx]; positivity
  have hc : C*x < (w:ℝ) := by
    rw [hw,hx,← mul_div_assoc]
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) ht.le]
  obtain ⟨a,b,c,d,f⟩ := axis_gaps w x
  refine ⟨⟨w,x,0,0⟩,(x:ℝ)^2,?_,a.le.trans (sq_nonneg _),b.le.trans (sq_nonneg _),
    c.le,d.le.trans (sq_nonneg _),?_⟩
  · simp [Quaternion.normSq_def',w,x]
    field_simp
    ring
  · rw [f,sq,← mul_assoc]
    exact (mul_lt_mul_of_pos_right hc hp).trans_le (le_abs_self _)

#print axioms no_linear
#print axioms stable_four
end
end NativeWords.Hex

