import NativeSlotFirstMinimum
namespace NativeSlotHalfPeriods
open Real NativeSlotTail NativeSlotProfileLimit NativeSlotProfileIntegral NativeSlotFirstMinimum
noncomputable section

def edge (n : ℕ) : ℝ := n*π
def s (n : ℕ) : ℝ := (-1:ℝ)^n

theorem nextEdge (n : ℕ) : edge (n+1) = edge n + π := by simp [edge,add_mul]
theorem nextSign (n : ℕ) : s (n+1) = -s n := by simp [s,pow_succ]
theorem sqSign (n : ℕ) : s n*s n = 1 := by
  unfold s
  rw [← mul_pow]
  norm_num

theorem rise (n : ℕ) (x y : ℝ) (p : 0 < x) (l : edge n ≤ x) (q : x < y)
    (r : y ≤ edge (n+1)) : s n*D x < s n*D y := by
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope D (fun t => C*sin t/t) q
    (fun t ht => (second t (p.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => second t (p.trans ht.1))
  have v := p.trans hu.1
  rw [nextEdge] at r
  have m := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (l.trans_lt hu.1))
    (show u-edge n < π by linarith [hu.2])
  have j : s n * sin u = sin (u-edge n) := by
    simp [edge,s,sin_sub,sin_nat_mul_pi,cos_nat_mul_pi]
    ring
  have cp : 0 < C := by unfold C; positivity
  have w : 0 < C*(s n*sin u)/u := div_pos (mul_pos cp (j.symm ▸ m)) v
  rw [show C*(s n*sin u)/u = s n*(C*sin u/u) by ring,e,← mul_div_assoc,
    lt_div_iff₀ (sub_pos.mpr q)] at w
  linarith

theorem cap (n : ℕ) (x : ℝ) : s n*profile x ≤ C := by
  apply (le_abs_self _).trans
  rw [abs_mul,show |s n| = 1 by simp [s,abs_pow],one_mul]
  exact bounded x

theorem left (n : ℕ) (p : 0 < edge n) : s n*D (edge n) < 0 := by
  by_contra! l
  have j : C ≤ s n*profile (edge n) := by
    unfold D at l
    rw [← mul_div_assoc,le_div_iff₀ p,zero_mul,
      show cos (edge n) = s n from cos_nat_mul_pi n] at l
    linarith [congrArg (fun t => C*t) (sqSign n)]
  have q : edge n < edge (n+1) := by rw [nextEdge]; linarith [pi_pos]
  obtain ⟨u,hu,e⟩ := sec _ _ p.le q
  have m := l.trans_lt (rise n _ _ p le_rfl hu.1 hu.2.le)
  rw [e,← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr q)] at m
  linarith [cap n (edge (n+1))]

theorem rootAt (n : ℕ) : ∃ a ∈ Set.Ioo (edge n) (edge (n+1)), D a = 0 := by
  by_cases hn : n = 0
  · subst n; simpa [edge] using NativeSlotFirstMinimum.root
  have p : 0 < edge n := by unfold edge; positivity
  have q : edge n < edge (n+1) := by rw [nextEdge]; linarith [pi_pos]
  have r := left (n+1) (p.trans q)
  rw [nextSign,neg_mul] at r
  have c : ContinuousOn (fun x => s n * D x) (Set.Icc (edge n) (edge (n+1))) :=
    continuousOn_const.mul (fun x hx =>
      (second x (p.trans_le hx.1)).continuousAt.continuousWithinAt)
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc q.le c
    (show 0 ∈ Set.Icc (s n*D (edge n)) (s n*D (edge (n+1))) from
      ⟨(left n p).le,by linarith⟩)
  refine ⟨a,⟨lt_of_le_of_ne ha.1 ?_,lt_of_le_of_ne ha.2 ?_⟩,
    (mul_eq_zero.mp e).resolve_left (by simp [s])⟩
  · intro h; subst a; exact (left n p).ne e
  · intro h; subst a; linarith

theorem extremum (n : ℕ) :
    ∃ a ∈ Set.Ioo (edge n) (edge (n+1)), D a = 0 ∧
      (∀ x ∈ Set.Ioo (edge n) (edge (n+1)), D x = 0 → x = a) ∧
      ∀ x ∈ Set.Icc (edge n) (edge (n+1)), x ≠ a →
        s n*profile a < s n*profile x := by
  obtain ⟨a,ha,h⟩ := rootAt n
  have p : 0 ≤ edge n := by unfold edge; positivity
  have ap := p.trans_lt ha.1
  refine ⟨a,ha,h,?_,?_⟩
  · intro x hx e
    rcases lt_trichotomy x a with l|l|l
    · have j := rise n x a (p.trans_lt hx.1) hx.1.le l ha.2.le
      simp [e,h] at j
    · exact l
    · have j := rise n a x ap ha.1.le l hx.2.le
      simp [e,h] at j
  · intro x hx ne
    rcases lt_or_gt_of_ne ne with l|l
    · obtain ⟨u,hu,e⟩ := sec x a (p.trans hx.1) l
      have j := rise n u a ((p.trans hx.1).trans_lt hu.1) (hx.1.trans hu.1.le) hu.2 ha.2.le
      rw [e,h,mul_zero,← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr l)] at j
      linarith
    · obtain ⟨u,hu,e⟩ := sec a x ap.le l
      have j := rise n a u ap ha.1.le hu.1 (hu.2.le.trans hx.2)
      rw [e,h,mul_zero,← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr l)] at j
      linarith

#print axioms rise
#print axioms rootAt
#print axioms extremum
end
end NativeSlotHalfPeriods
