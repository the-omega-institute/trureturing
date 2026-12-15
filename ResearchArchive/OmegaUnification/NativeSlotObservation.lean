import NativeSlotTracking
import NativeSlotLinearInverse
namespace NativeSlotObservation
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
  arc : ∀ᶠ n in atTop, y n*T n ∈ Set.Icc 0 π

def phase (A : Run) (n : ℕ) := A.y n*A.T n

def readout (A : Run) (s : ℝ) (n : ℕ) :=
  9*A.d*NativeSlotTracking.error A.h A.T (fun i => s*A.y i) n

def agree (A B : Run) (s : ℝ) :=
  Tendsto (fun n => readout A s n-readout B s n) atTop (𝓝 0)

theorem approx (rh : RiemannHypothesis) (A : Run) (s : ℝ) (p : 0 < s) :
    Tendsto (fun n => readout A s n-profile (s*phase A n)) atTop (𝓝 0) := by
  have y : Tendsto (fun n => s*A.y n*A.T n/log (A.T n)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ((tendsto_const_nhds (x := s*π)).div_atTop
      (tendsto_log_atTop.comp A.ht))
    · filter_upwards [A.arc,A.ht.eventually (eventually_gt_atTop 1)] with n h t
      rw [mul_assoc]
      exact div_nonneg (mul_nonneg p.le h.1) (log_pos t).le
    filter_upwards [A.arc,A.ht.eventually (eventually_gt_atTop 1)] with n h t
    rw [mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 p.le) (log_pos t).le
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
    (w : Tendsto (fun n => phase A n-phase B n) atTop (𝓝 0)) : agree A B s := by
  rw [compare rh A B s p]
  have g : Continuous (fun t => profile (s*t)) :=
    NativeSlotProfileLimit.continuous.comp (continuous_const.mul continuous_id)
  have u := (isCompact_Icc (a := (0:ℝ)) (b := π)).uniformContinuousOn_of_continuous g.continuousOn
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,k⟩ := Metric.uniformContinuousOn_iff.mp u ε he
  filter_upwards [A.arc,B.arc,Metric.tendsto_nhds.mp w δ hδ] with n ha hb h
  simp only [Real.dist_eq,sub_zero] at h ⊢
  simpa only [Real.dist_eq] using k (phase A n) ha (phase B n) hb (by rwa [Real.dist_eq])

theorem twoViews (rh : RiemannHypothesis) (A B : Run) (c : ℝ) (p : 0 < c) (q : c < 1) :
    agree A B 1 ∧ agree A B c ↔
      Tendsto (fun n => phase A n-phase B n) atTop (𝓝 0) := by
  refine ⟨?_,fun w => ⟨forward rh A B 1 one_pos w,forward rh A B c p w⟩⟩
  rintro ⟨a,b⟩
  have u := (compare rh A B 1 one_pos).mp a
  simp only [one_mul] at u
  have v := (compare rh A B c p).mp b
  have r := (((u.abs.const_mul c).add v.abs).const_mul (32*π)).div_const (c*(1-c)^2)
  simp only [abs_zero,mul_zero,add_zero,zero_div] at r
  apply squeeze_zero_norm' _ r
  filter_upwards [A.arc,B.arc] with n ha hb
  rw [Real.norm_eq_abs]
  exact inverseBound c p q (phase B n) (phase A n) _ _ hb ha le_rfl le_rfl

#print axioms twoViews
#print axioms forward
end
end NativeSlotObservation
