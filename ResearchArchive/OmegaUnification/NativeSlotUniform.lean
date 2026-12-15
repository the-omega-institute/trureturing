import NativeSlotAdaptive
namespace NativeSlotUniform
open Real Filter NativeSlotZoom NativeSlotAdaptive NativeSlotProfileLimit
open scoped Topology
noncomputable section

theorem control (ε : ℝ) (p : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    |x-y| < η*(1+x+y) → |profile x-profile y| < ε := by
  obtain ⟨R,hR⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp NativeSlotDecay.limit (ε/2) (half_pos p))
  let M := 4*|R|+4
  have mp : 0 < M := by unfold M; positivity
  have u := (isCompact_Icc (a := (0:ℝ)) (b := M)).uniformContinuousOn_of_continuous
    NativeSlotProfileLimit.continuous.continuousOn
  obtain ⟨δ,d,k⟩ := Metric.uniformContinuousOn_iff.mp u ε p
  refine ⟨min (1/4) (δ/(1+M)),by positivity,?_⟩
  intro x y a b l
  have t : 0 < 1+x+y := by positivity
  rw [← Real.dist_eq]
  rcases le_total (x+y) M with h|h
  · apply k x ⟨a,by linarith⟩ y ⟨b,by linarith⟩
    rw [Real.dist_eq]
    apply l.trans_le
    calc
      _ ≤ δ/(1+M)*(1+M) := mul_le_mul (min_le_right _ _) (by linarith) t.le (by positivity)
      _ = δ := div_mul_cancel₀ _ (by positivity)
  have v := l.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) t.le)
  obtain ⟨f,g⟩ := abs_lt.mp v
  unfold M at h
  have hx : R ≤ x := by linarith [le_abs_self R]
  have hy : R ≤ y := by linarith [le_abs_self R]
  apply (dist_triangle _ 0 _).trans_lt
  rw [dist_comm 0]
  linarith [hR x hx,hR y hy]

abbrev S := Set.Ioc (0:ℝ) 1

def uniform (A B : Run) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s : S, |readout A s n-readout B s n| < ε

theorem varying (rh : RiemannHypothesis) (A : Run) (s : ℕ → S) :
    Tendsto (fun n => readout A (s n) n-profile ((s n:ℝ)*phase A n)) atTop (𝓝 0) := by
  let Y (n : ℕ) := (s n:ℝ)*A.y n
  have hy : Tendsto (fun n => Y n*A.T n/log (A.T n)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ A.hy
    · filter_upwards [A.ht.eventually (eventually_gt_atTop 1)] with n t
      exact div_nonneg (mul_nonneg (mul_pos (s n).property.1 (A.a n)).le
        (zero_lt_one.trans t).le) (log_pos t).le
    filter_upwards [A.ht.eventually (eventually_gt_atTop 1)] with n t
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (A.a n).le (s n).property.2) (zero_lt_one.trans t).le) (log_pos t).le
  let B : Run := { A with y := Y, a := fun n => mul_pos (s n).property.1 (A.a n), hy := hy }
  have v := NativeSlotZoom.approx rh B 1 one_pos
  apply v.congr
  intro n
  simp only [readout,B,Y,phase,one_mul,mul_assoc,NativeSlotTracking.error]

theorem along (rh : RiemannHypothesis) (A B : Run) (s : ℕ → S)
    (h : Tendsto (gap A B) atTop (𝓝 0)) :
    Tendsto (fun n => readout A (s n) n-readout B (s n) n) atTop (𝓝 0) := by
  have w : Tendsto (fun n => profile ((s n:ℝ)*phase A n)-profile ((s n:ℝ)*phase B n))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε p
    obtain ⟨η,j,k⟩ := control ε p
    filter_upwards [A.ht.eventually (eventually_gt_atTop 0),
      B.ht.eventually (eventually_gt_atTop 0),Metric.tendsto_nhds.mp h η j] with n a b v
    have x : 0 < phase A n := mul_pos (A.a n) a
    have y : 0 < phase B n := mul_pos (B.a n) b
    have t := (s n).property.1
    simp only [Real.dist_eq,sub_zero] at v ⊢
    apply k _ _ (mul_pos t x).le (mul_pos t y).le
    unfold gap weight at v
    rw [abs_div,abs_of_pos x,abs_of_pos y,abs_of_pos (by positivity : 0 < 1+phase A n+phase B n),
      div_lt_iff₀ (by positivity)] at v
    rw [← mul_sub,abs_mul,abs_of_pos t]
    linarith [mul_lt_mul_of_pos_left v t,mul_le_mul_of_nonneg_left (s n).property.2 j.le]
  have z := ((varying rh A s).sub (varying rh B s)).add w
  rw [sub_zero,add_zero] at z
  apply z.congr
  intro n
  ring

theorem characterize (rh : RiemannHypothesis) (A B : Run) :
    uniform A B ↔ Tendsto (gap A B) atTop (𝓝 0) := by
  constructor
  · intro h
    rw [← NativeSlotAdaptive.criterion rh]
    apply Metric.tendsto_nhds.mpr
    intro ε p
    filter_upwards [h ε p] with n hn
    have l : scale A B n ≤ 1 := by
      unfold scale weight
      rw [div_le_iff₀ (by positivity)]
      linarith [pi_lt_four,abs_nonneg (phase A n),abs_nonneg (phase B n)]
    have v := hn ⟨scale A B n,pos A B n,l⟩
    simpa only [Real.dist_eq,sub_zero,readout,zoom,NativeSlotTracking.error,one_mul] using v
  intro h ε p
  classical
  let bad (n : ℕ) (s : S) := ¬ |readout A s n-readout B s n| < ε
  let s (n : ℕ) : S := if u : ∃ t, bad n t then u.choose else ⟨1,one_pos,le_rfl⟩
  filter_upwards [Metric.tendsto_nhds.mp (along rh A B s h) ε p] with n hn
  intro t
  by_contra l
  have v : ∃ t, bad n t := ⟨t,l⟩
  have r : bad n (s n) := by
    unfold s
    rw [dite_eq_left v]
    exact v.choose_spec
  exact r (by simpa only [Real.dist_eq,sub_zero] using hn)

#print axioms characterize
#print axioms along
end
end NativeSlotUniform
