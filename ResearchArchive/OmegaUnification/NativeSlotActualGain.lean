import NativeSlotSharpRaw
import NativeSlotStereoGain
namespace NativeSlotActualGain
open Real Filter NativeSlotFirst NativeSlotOffset NativeSlotWindow NativeSlotObserved
open NativeSlotSign NativeSlotContrast NativeSlotRaw NativeSlotLock NativeSlotSharpRaw
open NativeSlotStereo NativeSlotStereoGain
open scoped Topology
noncomputable section

def window (u : ℕ → V) := ∃ T D : ℕ → ℝ, u = obs T D ∧
  (∀ᶠ n in atTop, 0 < D n) ∧ Tendsto D atTop (𝓝 0) ∧ Tendsto T atTop atTop ∧
  Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary)

def g (a b : ℂ) := gap a.re a.im b.re b.im
def d (u v : V) := ∑ i, (u i-v i)^2
def Gain (f : V → ℂ) (K : ℝ) := ∀ u v, window u → window v →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, g (f (u n)) (f (v n)) ≤ (K+ε)*d (u n) (v n)

theorem formula (a b : ℂ) :
    g a b = 4 / ((1+‖a‖^2)*(1+‖b‖^2)) * ‖a-b‖^2 := by
  rw [g,chord]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,den]
  ring

theorem radial (f : V → ℂ) (w : Works f) (u : ℕ → V) (h : window u) :
    Tendsto (fun n => ‖f (u n)‖) atTop (𝓝 1) := by
  obtain ⟨T,D,rfl,a,b,c,r⟩ := h
  have t := (w T D a b c r).sqrt
  simp only [sqrt_sq (norm_nonneg _),sqrt_zero] at t
  have e (x : ℝ) : ‖target x‖ = 1 := by
    have j : ‖target x‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simpa only [target,pow_two] using cos_sq_add_sin_sq (6*x)
    nlinarith [norm_nonneg (target x)]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) t
  rw [Real.dist_eq,← e (D n*T n)]
  exact abs_norm_sub_norm_le _ _

theorem upperGain (f : V → ℂ) (h : Stable f (4/21)) (w : Works f) : Gain f (4/21) := by
  intro u v a b ε p
  have t := ((tendsto_const_nhds (x := (4:ℝ))).div
    ((((radial f w u a).pow 2).const_add 1).mul (((radial f w v b).pow 2).const_add 1))
      (by norm_num)).mul_const (4/21)
  norm_num at t
  filter_upwards [t.eventually (gt_mem_nhds (show (4:ℝ)/21 < 4/21+ε by linarith))] with n l
  rw [formula]
  apply le_trans (mul_le_mul_of_nonneg_left (h _ _) (by positivity))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right l.le (by positivity)

theorem realize (x : ℝ) : ∃ u, window u ∧ Tendsto u atTop (𝓝 (data x)) := by
  obtain ⟨T,D,h,d,e,_⟩ := lock x
  have a := e.mono fun _ t => t.1
  have l' := grows D a d
  have p := NativeSlotWindow.pos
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
  refine ⟨obs T D,⟨T,D,rfl,a,d,h,r⟩,?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  have l := single T D a d h r (θ i.val) (by unfold θ; positivity)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have m := l.abs
  rw [abs_zero] at m
  apply m.congr'
  filter_upwards [e] with n en
  have dn := en.1
  have q : obs T D n = ref T D n := by
    funext i
    have t (u : ℝ) : xi (shifted T D u n) (D n) = center + u/boundary := by
      rw [← en.2.1]
      unfold xi shifted
      rw [add_mul,div_mul_cancel₀ _ dn.ne']
      ring
    simp only [obs,ref,raw,reading,t,center]
    field_simp
    ring
  rw [q,Real.dist_eq]
  unfold ref data
  rw [en.2.2,show x+n*(2*π)+θ i.val = x+θ i.val+n*(2*π) by ring]
  exact congrArg (fun z => |reading T D (θ i.val) n-z|) (periodic _ _)

theorem conv (f : V → ℂ) (h : Stable f (4/21)) (w : Works f) (z : ℝ) (s : ℕ → V) (j : Tendsto s atTop (𝓝 (data z))) :
      Tendsto (fun n => f (s n)) atTop (𝓝 (target z)) := by
    rw [← forced f _ h w z]
    apply tendsto_iff_dist_tendsto_zero.mpr
    have m : Continuous (fun t => (4:ℝ)/21*d t (data z)) := by unfold d; fun_prop
    have r := (m.continuousAt.tendsto.comp j).sqrt
    simp only [Function.comp_apply,d,sub_self,zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero,mul_zero,sqrt_zero] at r
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) r
    rw [dist_eq_norm]
    exact le_sqrt_of_sq_le (h _ _)

theorem combine {E : Type} [TopologicalSpace E] (a b : ℕ → E) (x y : E)
    (h : Tendsto a atTop (𝓝 x)) (j : Tendsto b atTop (𝓝 y))
    (F : E → E → ℝ) (c : Continuous (fun t : E × E => F t.1 t.2)) :
    Tendsto (fun n => F (a n) (b n)) atTop (𝓝 (F x y)) :=
  c.continuousAt.tendsto.comp (h.prodMk_nhds j)

theorem pass (f : V → ℂ) (h : Stable f (4/21)) (w : Works f)
    (K ε : ℝ) (k : Gain f K) (p : 0 < ε) (x y : ℝ) :
    g (target x) (target y) ≤ (K+ε)*d (data x) (data y) := by
  obtain ⟨u,a,b⟩ := realize x
  obtain ⟨v,c,e⟩ := realize y
  have m : Continuous (fun t : ℂ × ℂ => g t.1 t.2) := by
    simp only [formula]
    fun_prop (disch := intro x; positivity)
  have r : Continuous (fun t : V × V => (K+ε)*d t.1 t.2) := by unfold d; fun_prop
  have l : Tendsto (fun n => g (f (u n)) (f (v n))) atTop (𝓝 (g (target x) (target y))) :=
    combine _ _ _ _ (conv f h w x u b) (conv f h w y v e) g m
  have t : Tendsto (fun n => (K+ε)*d (u n) (v n)) atTop (𝓝 ((K+ε)*d (data x) (data y))) :=
    combine u v _ _ b e (fun i j => (K+ε)*d i j) r
  exact le_of_tendsto_of_tendsto l t (k u v a c ε p)

theorem sharp (f : V → ℂ) (h : Stable f (4/21)) (w : Works f) :
    IsLeast {K | Gain f K} (4/21) := by
  refine ⟨upperGain f h w,?_⟩
  intro K k
  apply le_of_forall_pos_le_add
  intro ε p
  apply NativeSlotChord.sharp.2
  intro x y
  have q := pass f h w K ε k p x y
  have norm (t : ℝ) : ‖target t‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simpa only [target,pow_two] using cos_sq_add_sin_sq (6*t)
  rw [formula,norm,norm,show (4:ℝ)/((1+1)*(1+1)) = 1 by norm_num,one_mul,
    Complex.sq_norm,Complex.normSq_apply] at q
  rw [← Fin.sum_univ_eq_sum_range (fun i => (NativeSlotFirst.signal (x+θ i)-NativeSlotFirst.signal (y+θ i))^2) 18,add_comm]
  simpa only [Complex.sub_re,Complex.sub_im,target,d,data,pow_two] using q

#print axioms sharp
#print axioms upperGain
#print axioms realize
end
end NativeSlotActualGain
