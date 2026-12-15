import NativeSlotTracking
import NativeSlotLinearInverse
namespace NativeSlotZoom
open Real Filter NativeSlotTracking NativeSlotProfileLimit NativeSlotLinearInverse
open scoped Topology
noncomputable section

structure Run where
  h : ℕ → ℝ
  T : ℕ → ℝ
  y : ℕ → ℝ
  d : ℝ
  p : 0 < d
  b : ∀ n, 0 < h n
  a : ∀ n, 0 < y n
  ht : Tendsto T atTop atTop
  hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d)
  hy : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0)

def phase (A : Run) (n : ℕ) := A.y n*A.T n

def readout (A : Run) (s : ℝ) (n : ℕ) :=
  9*A.d*NativeSlotTracking.error A.h A.T (fun i => s*A.y i) n

def agree (A B : Run) (s : ℝ) :=
  Tendsto (fun n => readout A s n-readout B s n) atTop (𝓝 0)

theorem approx (rh : RiemannHypothesis) (A : Run) (s : ℝ) (p : 0 < s) :
    Tendsto (fun n => readout A s n-profile (s*phase A n)) atTop (𝓝 0) := by
  have y : Tendsto (fun n => s*A.y n*A.T n/log (A.T n)) atTop (𝓝 0) := by
    have z := A.hy.const_mul s
    rw [mul_zero] at z
    apply z.congr
    intro n
    ring
  have v := (tracking rh A.h A.T (fun i => s*A.y i) A.d A.p A.b
    (fun n => mul_pos p (A.a n)) A.ht A.hh y).const_mul (9*A.d)
  rw [mul_zero] at v
  apply v.congr
  intro n
  have d := A.p
  simp only [readout,phase,mul_sub,mul_div_cancel₀ _ (by positivity : 9*A.d ≠ 0),mul_assoc]

theorem compare (rh : RiemannHypothesis) (A B : Run) (s : ℝ) (p : 0 < s) :
    agree A B s ↔ Tendsto (fun n => profile (s*phase A n)-profile (s*phase B n)) atTop (𝓝 0) := by
  have v := (approx rh A s p).sub (approx rh B s p)
  rw [sub_zero] at v
  unfold agree
  constructor
  · intro w
    have u := w.sub v
    rw [sub_zero] at u
    apply u.congr
    intro n
    ring
  intro w
  have u := w.add v
  rw [add_zero] at u
  apply u.congr
  intro n
  ring

theorem forward (rh : RiemannHypothesis) (A B : Run) (s : ℝ) (p : 0 < s)
    (R : ℝ) (a : ∀ᶠ n in atTop, phase A n ∈ Set.Icc 0 R)
    (b : ∀ᶠ n in atTop, phase B n ∈ Set.Icc 0 R)
    (w : Tendsto (fun n => phase A n-phase B n) atTop (𝓝 0)) : agree A B s := by
  rw [compare rh A B s p]
  have g : Continuous (fun t => profile (s*t)) :=
    NativeSlotProfileLimit.continuous.comp (continuous_const.mul continuous_id)
  have u := (isCompact_Icc (a := (0:ℝ)) (b := R)).uniformContinuousOn_of_continuous g.continuousOn
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,k⟩ := Metric.uniformContinuousOn_iff.mp u ε he
  filter_upwards [a,b,Metric.tendsto_nhds.mp w δ hδ] with n ha hb h
  simp only [Real.dist_eq,sub_zero] at h ⊢
  simpa only [Real.dist_eq] using k (phase A n) ha (phase B n) hb (by rwa [Real.dist_eq])


theorem small (x y : ℝ) (a : x ∈ Set.Icc 0 (π/4)) (b : y ∈ Set.Icc 0 (π/4)) :
    |x-y| ≤ 4*π*|profile x-profile y| := by
  wlog l : y ≤ x generalizing x y
  · rw [abs_sub_comm,abs_sub_comm (profile x)]
    exact this y x b a (le_of_not_ge l)
  rcases l.eq_or_lt with e|e
  · simp [e]
  have h := (near y x b.1 e a.2).trans (le_abs_self _)
  unfold NativeSlotTail.C at h
  field_simp at h
  rw [abs_of_pos (sub_pos.mpr e),abs_sub_comm (profile x)]
  linarith

theorem oneView (rh : RiemannHypothesis) (A B : Run) (s R : ℝ) (p : 0 < s)
    (r : s*R ≤ π/4) (a : ∀ᶠ n in atTop, phase A n ∈ Set.Icc 0 R)
    (b : ∀ᶠ n in atTop, phase B n ∈ Set.Icc 0 R) :
    agree A B s ↔ Tendsto (fun n => phase A n-phase B n) atTop (𝓝 0) := by
  refine ⟨fun h => ?_,forward rh A B s p R a b⟩
  have v := (((compare rh A B s p).mp h).abs.const_mul (4*π)).div_const s
  rw [abs_zero,mul_zero,zero_div] at v
  apply squeeze_zero_norm' _ v
  filter_upwards [a,b] with n ha hb
  have l (x : ℝ) (hx : x ∈ Set.Icc 0 R) : s*x ∈ Set.Icc 0 (π/4) :=
    ⟨mul_nonneg p.le hx.1,(mul_le_mul_of_nonneg_left hx.2 p.le).trans r⟩
  have w := small _ _ (l _ ha) (l _ hb)
  rw [← mul_sub,abs_mul,abs_of_pos p] at w
  rw [Real.norm_eq_abs,le_div_iff₀ p,mul_comm]
  exact w

def twice (A : Run) : Run where
  h := A.h
  T := A.T
  y := fun n => 2*A.y n
  d := A.d
  p := A.p
  b := A.b
  a := fun n => mul_pos (by norm_num) (A.a n)
  ht := A.ht
  hh := A.hh
  hy := by
    have w := A.hy.const_mul (2:ℝ)
    rw [mul_zero] at w
    apply w.congr
    intro n
    ring

theorem lost (rh : RiemannHypothesis) (A : Run) (h : Tendsto (phase A) atTop atTop) :
    Tendsto (fun n => phase (twice A) n-phase A n) atTop atTop ∧
    ∀ s : ℝ, 0 < s → agree A (twice A) s := by
  have f (n : ℕ) : phase (twice A) n = 2*phase A n := by simp [phase,twice,mul_assoc]
  constructor
  · apply h.congr
    intro n
    rw [f]
    ring
  intro s p
  rw [compare rh A (twice A) s p]
  have v := NativeSlotDecay.limit.comp (h.const_mul_atTop p)
  have w := NativeSlotDecay.limit.comp (h.const_mul_atTop (mul_pos p (by norm_num : (0:ℝ)<2)))
  have z := v.sub w
  rw [sub_zero] at z
  apply z.congr
  intro n
  simp only [Function.comp_apply,f,mul_assoc]

theorem witness (rh : RiemannHypothesis) :
    ∃ A B : Run, Tendsto (fun n => phase B n-phase A n) atTop atTop ∧
      ∀ s : ℝ, 0 < s → agree A B s := by
  let x (n : ℕ) := (n:ℝ)+1
  let T (n : ℕ) := exp ((x n)^2)
  have xp (n : ℕ) : 0 < x n := by unfold x; positivity
  have xt : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht : Tendsto T atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp xt)
  have hp (n : ℕ) : 0 < T n := exp_pos _
  let A : Run := {
    T := T
    h := fun n => (x n)^2/T n
    y := fun n => x n/T n
    d := 1
    p := one_pos
    a := fun n => div_pos (xp n) (hp n)
    b := fun n => div_pos (pow_pos (xp n) _) (hp n)
    ht := ht
    hh := by
      apply tendsto_const_nhds.congr
      intro n
      rw [div_mul_cancel₀ _ (hp n).ne']
      simp only [T,log_exp,div_self (pow_pos (xp n) 2).ne']
    hy := by
      apply ((tendsto_const_nhds (x := (1:ℝ))).div_atTop xt).congr
      intro n
      rw [div_mul_cancel₀ _ (hp n).ne']
      simp only [T,log_exp]
      have := xp n
      field_simp
  }
  have h : Tendsto (phase A) atTop atTop := by
    apply xt.congr
    intro n
    exact (div_mul_cancel₀ _ (hp n).ne').symm
  exact ⟨A,twice A,lost rh A h⟩

#print axioms witness
#print axioms oneView
#print axioms lost
end
end NativeSlotZoom
