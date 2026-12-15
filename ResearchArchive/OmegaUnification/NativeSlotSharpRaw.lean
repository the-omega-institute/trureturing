import NativeSlotRaw
import NativeSlotLock
namespace NativeSlotSharpRaw
open Real Filter NativeSlotFirst NativeSlotOffset NativeSlotWindow NativeSlotObserved
open NativeSlotSign NativeSlotContrast NativeSlotRaw NativeSlotLock
open scoped Topology
noncomputable section

def Works (f : V → ℂ) := ∀ T D : ℕ → ℝ, (∀ᶠ n in atTop, 0 < D n) →
  Tendsto D atTop (𝓝 0) → Tendsto T atTop atTop →
  Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary) →
  Tendsto (fun n => ‖f (obs T D n) - target (D n*T n)‖^2) atTop (𝓝 0)

def Stable (f : V → ℂ) (K : ℝ) :=
  ∀ u v, ‖f u - f v‖^2 ≤ K * ∑ i, (u i-v i)^2

theorem forced (f : V → ℂ) (K : ℝ) (g : Stable f K) (w : Works f) (x : ℝ) :
    f (data x) = target x := by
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
  have v := (residual T D a d h r).const_mul K
  rw [mul_zero] at v
  have z := (w T D a d h r).add v
  rw [add_zero] at z
  have b : ‖f (data x)-target x‖^2 ≤ 0 := by
    have m := z.const_mul 2
    rw [mul_zero] at m
    apply ge_of_tendsto m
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
    have s := g (ref T D n) (data x)
    have l := dist_triangle (f (data x)) (f (ref T D n)) (target x)
    simp only [dist_eq_norm] at l
    rw [norm_sub_rev (f (data x)) (f (ref T D n))] at l
    nlinarith only [s,sq_nonneg (‖f (ref T D n)-f (data x)‖-‖f (ref T D n)-target x‖),
      pow_le_pow_left₀ (norm_nonneg _) l 2]
  apply sub_eq_zero.mp
  simpa using b

theorem sharp : IsLeast {K : ℝ | ∃ f : V → ℂ, Stable f K ∧ Works f} (4/21) := by
  constructor
  · obtain ⟨f,g,w⟩ := actual
    refine ⟨f,fun u v => (g u v).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (by positivity)) (by norm_num)),?_⟩
    intro T D a b c d
    simpa using w T D a b c d (fun _ => 0)
  · rintro K ⟨f,g,w⟩
    apply NativeSlotSpeed.eighteen (fun i => θ i.val) (fun u => (f u).im) (fun u => (f u).re)
    · intro x
      change (f (data x)).im = _ ∧ (f (data x)).re = _
      rw [forced f K g w x]
      exact ⟨rfl,rfl⟩
    intro u v
    have t := g u v
    rw [Complex.sq_norm,Complex.normSq_apply] at t
    simp only [Complex.sub_re,Complex.sub_im,← sq] at t
    rw [add_comm]
    exact t

#print axioms forced
#print axioms sharp
end
end NativeSlotSharpRaw
