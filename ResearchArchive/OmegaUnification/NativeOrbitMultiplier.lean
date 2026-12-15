import NativeMeeting
namespace NativeOrbitMultiplier
open NativeMeeting NativeWords Real Filter
noncomputable section

theorem bound (F : ℕ → ℕ) (X Y Z : ℕ → ℝ) (a b c : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ i, a*|Z i-Z (F i)| ≤ b*|X i-X (F i)|+c*|Y i-Y (F i)|)
    (hx : single F X) (hy : single F Y) : single F Z := by
  obtain ⟨A,_,x⟩ := hx
  obtain ⟨B,_,y⟩ := hy
  let M := b*A^2+c*B^2
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨√(M/a),by positivity,?_⟩
  filter_upwards [x,y] with i u v
  rw [mul_pow,mul_pow (√(M/a)),sq_sqrt (div_nonneg hm ha.le),
    ← mul_sub,div_mul_eq_mul_div,le_div_iff₀ ha]
  unfold M
  linarith [h i,mul_le_mul_of_nonneg_left u hb,mul_le_mul_of_nonneg_left v hc]

theorem classification (F : ℕ → ℕ) (g : ℕ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hg : ∀ i, a ≤ |g i| ∧ |g i| ≤ b) :
    (∀ Y : ℕ → ℝ, (∃ M : ℝ, 0 ≤ M ∧ ∀ i, |Y i| ≤ M) →
      (single F Y ↔ single F (fun i => g i*Y i))) ↔ single F g := by
  constructor
  · intro h
    have t : single F (fun _ => 1) := by
      refine ⟨0,le_rfl,?_⟩
      filter_upwards with i
      simp
    simpa using (h (fun _ => 1) ⟨1,by norm_num,fun _ => by simp⟩).mp t
  · rintro u Y ⟨M,hM,m⟩
    constructor
    · intro v
      refine bound F Y g _ 1 b M one_pos hb hM ?_ v u
      intro i
      rw [one_mul,show g i*Y i-g (F i)*Y (F i) =
        g i*(Y i-Y (F i))+Y (F i)*(g i-g (F i)) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hg i).2 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (m _) (abs_nonneg _))
    · intro v
      refine bound F _ g Y a 1 M ha zero_le_one hM ?_ v u
      intro i
      apply (mul_le_mul_of_nonneg_right (hg i).1 (abs_nonneg _)).trans
      rw [← abs_mul,one_mul,show g i*(Y i-Y (F i)) =
        (g i*Y i-g (F i)*Y (F i))-Y (F i)*(g i-g (F i)) by ring]
      apply (abs_sub _ _).trans
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (m _) (abs_nonneg _))

#print axioms classification
end
end NativeOrbitMultiplier
