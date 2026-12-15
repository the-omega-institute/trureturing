import NativeSlotWindow
namespace NativeSlotLock
open Real Filter Set NativeSlotWindow NativeSlotSign NativeSlotLag NativeSlotTail NativeSlotZero
open scoped Topology
noncomputable section

def center := log boundary + 1 - log (2*π)

theorem solve (y : ℝ) (h : 2 ≤ y) :
    ∃ t : ℝ, y/2 ≤ t ∧ t + log t = y := by
  have p : 0 < y/2 := by linarith
  have c : ContinuousOn (fun t => t + log t) (Icc (y/2) y) := by
    fun_prop (disch := intros t ht; exact (p.trans_le ht.1).ne')
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (show y/2 ≤ y by linarith) c
    (show y ∈ Icc (y/2 + log (y/2)) (y + log y) from
      ⟨by linarith [log_le_sub_one_of_pos p],by linarith [log_nonneg (show 1 ≤ y by linarith)]⟩)
  exact ⟨t,ht.1,e⟩

theorem periodic (x : ℝ) (n : ℕ) : S (x+n*(2*π)) = S x := by
  have e (j : ℕ) : sin (j*(x+n*(2*π))) = sin (j*x) := by
    rw [show (j:ℝ)*(x+n*(2*π)) = j*x+↑(j*n)*(2*π) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  have a := e 2
  have b := e 3
  have c := e 4
  have d := e 5
  have f := e 6
  norm_num at a b c d f
  unfold S
  rw [a,b,c,d,f,Real.sin_add_nat_mul_two_pi]

def W (T D : ℕ → ℝ) (n : ℕ) := weight (M (T n)) (samples T D n) 6

theorem lock (x : ℝ) :
    ∃ T D : ℕ → ℝ, Tendsto T atTop atTop ∧ Tendsto D atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < D n ∧ xi (T n) (D n) = center ∧ D n*T n = x+n*(2*π)) ∧
      Tendsto (fun n => 24*π*M (T n)*T n*W T D n) atTop (𝓝 (S x/boundary)) := by
  let X := fun n : ℕ => x+n*(2*π)
  let y := fun n => X n/boundary-center
  have p := NativeSlotWindow.pos
  have u : Tendsto X atTop atTop :=
    tendsto_atTop_mono (fun n => le_rfl) (tendsto_atTop_add_const_left _ x
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2*π)))
  have v : Tendsto y atTop atTop := tendsto_atTop_add_const_right _ (-center)
    (u.atTop_div_const p)
  choose t ht using fun n => solve (max (y n) 2) (le_max_right _ _)
  have l : Tendsto t atTop atTop := tendsto_atTop_mono
    (fun n => (div_le_div_of_nonneg_right (le_max_left (y n) 2) (by norm_num : (0:ℝ) ≤ 2)).trans
      (ht n).1) (v.atTop_div_const (by norm_num : (0:ℝ)<2))
  let D := fun n => exp (-t n)
  let T := fun n => X n / D n
  have d : Tendsto D atTop (𝓝 0) := by
    apply (tendsto_exp_atTop.comp l).inv_tendsto_atTop.congr'
    filter_upwards with n
    simp [D,exp_neg]
  have a : ∀ᶠ n in atTop, 0 < D n := Eventually.of_forall fun _ => exp_pos _
  have h : Tendsto T atTop atTop := by
    apply tendsto_atTop_mono' _ _ u
    filter_upwards [u.eventually (eventually_gt_atTop 0),d.eventually
      (gt_mem_nhds zero_lt_one),a] with n hn dn pn
    exact le_div_self hn.le pn dn.le
  have e : ∀ᶠ n in atTop, 0 < D n ∧ xi (T n) (D n) = center ∧ D n*T n = X n := by
    filter_upwards [a,v.eventually (eventually_ge_atTop 2)] with n pn yn
    have b := (ht n).2
    rw [max_eq_left yn] at b
    refine ⟨pn,?_,mul_div_cancel₀ _ pn.ne'⟩
    unfold xi T
    rw [div_mul_cancel₀ _ pn.ne']
    simp only [L,D,one_div,log_inv,log_exp,neg_neg]
    unfold y at b
    linarith
  have l' := grows D a d
  have r : Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary) := by
    have z := (((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp l').add
      ((tendsto_const_nhds (x := center)).div_atTop l')).add_const 1).const_mul boundary
    rw [zero_add,zero_add,mul_one] at z
    apply z.congr'
    filter_upwards [e,l'.eventually (eventually_gt_atTop 0)] with n en ln
    have b := en.2.1
    unfold xi at b
    simp only [Function.comp_apply,id_eq]
    field_simp at b ⊢
    linarith
  refine ⟨T,D,h,d,e,?_⟩
  have z := (precise T D a d h r).add_const (S x/boundary)
  rw [zero_add] at z
  apply z.congr'
  filter_upwards [e] with n en
  unfold W signal
  rw [en.2.1,en.2.2,show S (X n) = S x from periodic x n]
  unfold center
  ring

theorem value : S (π/2) = -26/15 := by
  unfold S
  rw [show 2*(π/2) = π by ring,show 3*(π/2) = π/2+π by ring,
    show 4*(π/2) = 2*π by ring,show 5*(π/2) = π/2+2*π by ring,
    show 6*(π/2) = π+2*π by ring]
  norm_num [sin_add_pi,sin_add_two_pi]

theorem signs (x : ℝ) (p : S x ≠ 0) :
    ∃ T D : ℕ → ℝ, Tendsto T atTop atTop ∧ Tendsto D atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 < D n ∧ xi (T n) (D n) = center ∧ D n*T n = x+n*(2*π) ∧
        0 < S x * W T D n := by
  obtain ⟨T,D,h,d,e,v⟩ := lock x
  have a := NativeSlotWindow.pos
  have b : 0 < S x*(S x/boundary) := by rw [← mul_div_assoc,← sq]; positivity
  have z := NativeSlotZero.positiveZ
  refine ⟨T,D,h,d,?_⟩
  filter_upwards [e,(v.const_mul (S x)).eventually (lt_mem_nhds b),
    h.eventually (eventually_gt_atTop 0),(converges.comp h).eventually
    (lt_mem_nhds z)] with n en r t m
  refine ⟨en.1,en.2.1,en.2.2,?_⟩
  have u : 0 < M (T n) := m
  by_contra! q
  have y := mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ 24*π*M (T n)*T n) q
  linarith only [r,y]

theorem opposite :
    ∃ T D U E : ℕ → ℝ, Tendsto T atTop atTop ∧ Tendsto D atTop (𝓝 0) ∧
      Tendsto U atTop atTop ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 < D n ∧ 0 < E n ∧ xi (T n) (D n) = center ∧
        xi (U n) (E n) = center ∧ D n*T n = π/2+n*(2*π) ∧
        E n*U n = -(π/2)+n*(2*π) ∧ W T D n < 0 ∧ 0 < W U E n := by
  have neg : S (-(π/2)) = 26/15 := by
    rw [show S (-(π/2)) = -S (π/2) by unfold S; simp only [mul_neg,sin_neg]; ring,value]
    ring
  obtain ⟨T,D,t,d,h⟩ := signs (π/2) (by rw [value]; norm_num)
  obtain ⟨U,E,u,e,k⟩ := signs (-(π/2)) (by rw [neg]; norm_num)
  refine ⟨T,D,U,E,t,d,u,e,?_⟩
  filter_upwards [h,k] with n a b
  rw [value] at a
  rw [neg] at b
  exact ⟨a.1,b.1,a.2.1,b.2.1,a.2.2.1,b.2.2.1,by linarith [a.2.2.2],by linarith [b.2.2.2]⟩

#print axioms opposite
#print axioms signs
#print axioms value
#print axioms solve
#print axioms periodic
#print axioms lock
end
end NativeSlotLock
