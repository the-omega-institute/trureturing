import NativeSlotUniformGain
namespace NativeSlotCommonGain
open Real Filter NativeSlotFirst NativeSlotOffset NativeSlotWindow NativeSlotObserved
open NativeSlotSign NativeSlotContrast NativeSlotRaw NativeSlotLock NativeSlotSharpRaw
open NativeSlotActualGain NativeSlotUniformGain
open scoped Topology
noncomputable section

theorem lockAt (x center : ℝ) :
    ∃ T D : ℕ → ℝ, Tendsto T atTop atTop ∧ Tendsto D atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < D n ∧ xi (T n) (D n) = center ∧ D n*T n = x+n*(2*π)) ∧
      Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary) := by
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
  exact ⟨T,D,h,d,e,r⟩

theorem forcedShift (f : V → ℂ) (K : ℝ) (g : Stable f K) (w : Works f) (x z₀ : ℝ) :
    f (fun i => data x i + z₀) = target x := by
  obtain ⟨T,D,h,d,e,r⟩ := lockAt x (center+z₀/boundary)
  have a := e.mono fun _ t => t.1
  have p := NativeSlotWindow.pos
  have v := (residual T D a d h r).const_mul K
  rw [mul_zero] at v
  have z := (w T D a d h r).add v
  rw [add_zero] at z
  have b : ‖f (fun i => data x i + z₀)-target x‖^2 ≤ 0 := by
    have m := z.const_mul 2
    rw [mul_zero] at m
    apply ge_of_tendsto m
    filter_upwards [e] with n en
    have dn := en.1
    have q : obs T D n = fun i => ref T D n i + z₀ := by
      funext i
      have t (u : ℝ) : xi (shifted T D u n) (D n) = center + z₀/boundary + u/boundary := by
        rw [← en.2.1]
        unfold xi shifted
        rw [add_mul,div_mul_cancel₀ _ dn.ne']
        ring
      simp only [obs,ref,raw,reading,t,center]
      field_simp
      ring
    have j : data (D n*T n) = data x := by
      funext i
      rw [en.2.2]
      unfold data
      rw [show x+n*(2*π)+θ i.val = x+θ i.val+n*(2*π) by ring]
      exact periodic _ _
    have t : target (D n*T n) = target x := by
      rw [en.2.2,target,target,show 6*(x+n*(2*π)) = 6*x+↑(6*n)*(2*π) by push_cast; ring,
        cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi]
    simp only [err,j,t,q]
    have s := g (fun i => ref T D n i + z₀) (fun i => data x i + z₀)
    simp only [add_sub_add_right_eq_sub] at s
    have l := dist_triangle (f (fun i => data x i + z₀)) (f (fun i => ref T D n i + z₀)) (target x)
    simp only [dist_eq_norm] at l
    rw [norm_sub_rev (f (fun i => data x i + z₀)) (f (fun i => ref T D n i + z₀))] at l
    nlinarith only [s,sq_nonneg (‖f (fun i => ref T D n i + z₀)-f (fun i => data x i + z₀)‖-‖f (fun i => ref T D n i + z₀)-target x‖),
      pow_le_pow_left₀ (norm_nonneg _) l 2]
  apply sub_eq_zero.mp
  simpa using b


def OK (f : V → ℂ) := Stable f (4/21) ∧ Works f

theorem radii (f : ℕ → V → ℂ) (h : ∀ n, OK (f n)) (u : ℕ → V) (a : window u) :
    Tendsto (fun n => ‖f n (u n)‖) atTop (𝓝 1) := by
  obtain ⟨T,D,rfl,i,j,k,r⟩ := a
  have v := (residual T D i j k r).const_mul (4/21)
  rw [mul_zero] at v
  have t : Tendsto (fun n => ‖f n (obs T D n)-target (D n*T n)‖^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ v
    filter_upwards [i] with n dn
    obtain ⟨z,l⟩ := offset T D n dn
    rw [l,← forcedShift (f n) _ (h n).1 (h n).2 _ z]
    simpa only [err,add_sub_add_right_eq_sub] using
      (h n).1 (fun m => ref T D n m + z) (fun m => data (D n*T n) m + z)
  have q := t.sqrt
  simp only [sqrt_sq (norm_nonneg _),sqrt_zero] at q
  have e (x : ℝ) : ‖target x‖ = 1 := by
    have j : ‖target x‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simpa only [target,pow_two] using cos_sq_add_sin_sq (6*x)
    nlinarith [norm_nonneg (target x)]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) q
  rw [Real.dist_eq,← e (D n*T n)]
  exact abs_norm_sub_norm_le _ _


def Common (K : ℝ) := ∀ ε : ℝ, 0 < ε →
  ∃ n : ℕ, ∀ f, OK f → ∀ t δ s η : ℝ, Close n t δ → Close n s η →
    g (f (point t δ)) (f (point s η)) ≤ (K+ε)*d (point t δ) (point s η)

theorem sharp : IsLeast {K | Common K} (4/21) := by
  constructor
  · intro ε p
    by_contra! bad
    choose f h t δ s η a b fail using bad
    have m := ((tendsto_const_nhds (x := (4:ℝ))).div
      ((((radii f h _ (diagonal t δ a)).pow 2).const_add 1).mul
        (((radii f h _ (diagonal s η b)).pow 2).const_add 1)) (by norm_num)).mul_const (4/21)
    norm_num at m
    obtain ⟨n,l⟩ := (m.eventually (gt_mem_nhds (show (4:ℝ)/21 < 4/21+ε by linarith))).exists
    apply (fail n).not_ge
    rw [formula]
    apply le_trans (mul_le_mul_of_nonneg_left ((h n).1 _ _) (by positivity))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right l.le (by positivity)
  · intro K h
    obtain ⟨f,a,b⟩ := NativeSlotSharpRaw.sharp.1
    apply (NativeSlotUniformGain.sharp f a b).2
    intro ε p
    obtain ⟨n,m⟩ := h ε p
    exact ⟨n,m f ⟨a,b⟩⟩

#print axioms lockAt
#print axioms forcedShift
#print axioms radii
#print axioms sharp
end
end NativeSlotCommonGain
