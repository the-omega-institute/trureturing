import NativeSlotUniform
namespace NativeSlotDyadic
open Real Filter NativeSlotZoom NativeSlotAdaptive NativeSlotUniform NativeSlotProfileLimit
open scoped Topology
noncomputable section

theorem existsLevel (x : ℝ) : ∃ k : ℕ, x ≤ (2:ℝ)^k := by
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ)<2)
  exact ⟨k,h.le⟩

def level (x : ℝ) := Nat.find (existsLevel x)
theorem cover (x : ℝ) : x ≤ (2:ℝ)^level x := Nat.find_spec (existsLevel x)

theorem tight (x : ℝ) (h : 1 ≤ x) : (2:ℝ)^level x ≤ 2*x := by
  cases e : level x with
  | zero => simp; linarith
  | succ k =>
    have w : ¬ x ≤ (2:ℝ)^k := by
      intro a
      have v : level x ≤ k := Nat.find_min' (existsLevel x) a
      omega
    rw [pow_succ]
    linarith

def sample (k : ℕ) : S :=
  ⟨(π/4)/(2:ℝ)^k,by positivity,by
    rw [div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k),pi_lt_four]⟩

def depth (A B : Run) (n : ℕ) := level (1+|log (A.T n)|+|log (B.T n)|)

def tested (A B : Run) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k ≤ depth A B n,
    |readout A (sample k) n-readout B (sample k) n| < ε

theorem height (A : Run) : ∀ᶠ n in atTop, |phase A n| ≤ |log (A.T n)| := by
  filter_upwards [A.ht.eventually (eventually_gt_atTop 1),
    A.hy.eventually (gt_mem_nhds zero_lt_one)] with n t h
  rw [abs_of_pos (show 0 < phase A n from mul_pos (A.a n) (zero_lt_one.trans t)),
    abs_of_pos (log_pos t)]
  change A.y n*A.T n/log (A.T n) < 1 at h
  rw [div_lt_iff₀ (log_pos t),one_mul] at h
  exact h.le

theorem estimate (x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) :
    let w := 1+|x|+|y|
    let s : ℝ := sample (level w)
    |(x-y)/w| ≤ 32*|profile (s*x)-profile (s*y)| := by
  intro w s
  have wp : 0 < w := by unfold w; positivity
  have l : 1 ≤ w := by unfold w; linarith [abs_nonneg x,abs_nonneg y]
  have sp : 0 < s := (sample (level w)).property.1
  have r (z : ℝ) (hz : 0 ≤ z) (v : z ≤ w) : s*z ∈ Set.Icc 0 (π/4) := by
    refine ⟨mul_nonneg sp.le hz,?_⟩
    change π/4/(2:ℝ)^level w*z ≤ π/4
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (v.trans (cover w)) (by positivity)
  have j := small _ _ (r x a (by unfold w; rw [abs_of_nonneg a,abs_of_nonneg b]; linarith))
    (r y b (by unfold w; rw [abs_of_nonneg a,abs_of_nonneg b]; linarith))
  rw [← mul_sub,abs_mul,abs_of_pos sp] at j
  have e : π/8 ≤ s*w := by
    change π/8 ≤ π/4/(2:ℝ)^level w*w
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (tight w l) pi_pos.le]
  rw [abs_div,abs_of_pos wp,div_le_iff₀ wp]
  apply le_of_mul_le_mul_left _ (show 0 < π/8 by positivity)
  linarith [mul_le_mul_of_nonneg_right e (abs_nonneg (x-y)),mul_le_mul_of_nonneg_right j wp.le]

theorem finiteTest (rh : RiemannHypothesis) (A B : Run) :
    tested A B ↔ Tendsto (gap A B) atTop (𝓝 0) := by
  constructor
  · intro h
    let s (n : ℕ) := sample (level (weight A B n))
    have v : Tendsto (fun n => readout A (s n) n-readout B (s n) n) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε p
      filter_upwards [h ε p,height A,height B] with n t a b
      rw [Real.dist_eq,sub_zero]
      apply t
      exact Nat.find_min' (existsLevel (weight A B n))
        (le_trans (by unfold weight; linarith : weight A B n ≤ 1+|log (A.T n)|+|log (B.T n)|)
          (cover _))
    have u := v.sub ((varying rh A s).sub (varying rh B s))
    simp only [sub_zero] at u
    have z : Tendsto (fun n => profile ((s n:ℝ)*phase A n)-profile ((s n:ℝ)*phase B n))
        atTop (𝓝 0) := by
      apply u.congr
      intro n
      ring
    have w := z.abs.const_mul 32
    rw [abs_zero,mul_zero] at w
    apply squeeze_zero_norm' _ w
    filter_upwards [A.ht.eventually (eventually_gt_atTop 0),
      B.ht.eventually (eventually_gt_atTop 0)] with n a b
    rw [Real.norm_eq_abs]
    exact estimate (phase A n) (phase B n) (mul_pos (A.a n) a).le (mul_pos (B.a n) b).le
  intro h ε p
  filter_upwards [(NativeSlotUniform.characterize rh A B).mpr h ε p] with n hn
  exact fun k _ => hn (sample k)

#print axioms estimate
#print axioms finiteTest
end
end NativeSlotDyadic
