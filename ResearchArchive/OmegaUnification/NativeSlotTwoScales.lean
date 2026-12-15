import NativeSlotGlobal
namespace NativeSlotTwoScales
open Real NativeSlotTail NativeSlotProfileLimit NativeSlotProfileODE NativeSlotFirstMinimum
noncomputable section

def contrast (c x : ℝ) := c*profile x - profile (c*x)

theorem ordered (c : ℝ) (p : 0 < c) (q : c < 1) :
    StrictMonoOn (contrast c) (Set.Icc 0 π) := by
  intro x hx y hy l
  have cont : Continuous profile := NativeSlotProfileLimit.continuous
  have der (t : ℝ) (ht : t ∈ Set.Ioo x y) :
      HasDerivAt (contrast c) (c*D t-D (c*t)*c) t := by
    have tp := hx.1.trans_lt ht.1
    have h := ((ode t tp).const_mul c).sub
      ((ode (c*t) (mul_pos p tp)).comp t ((hasDerivAt_id' t).const_mul c))
    simp only [mul_one] at h
    exact h
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (contrast c)
    (fun t => c*D t-D (c*t)*c) l (by unfold contrast; fun_prop) der
  have up := hx.1.trans_lt hu.1
  have v := rising (c*u) u (mul_pos p up) (mul_lt_of_lt_one_left up q) (hu.2.le.trans hy.2)
  have w : 0 < c*D u-D (c*u)*c := by nlinarith
  rw [e,lt_div_iff₀ (sub_pos.mpr l)] at w
  linarith

theorem recover (c : ℝ) (p : 0 < c) (q : c < 1) (x y : ℝ)
    (hx : x ∈ Set.Icc 0 π) (hy : y ∈ Set.Icc 0 π)
    (a : profile x = profile y) (b : profile (c*x) = profile (c*y)) : x = y := by
  apply (ordered c p q).injOn hx hy
  unfold contrast
  rw [a,b]

theorem collision : ∃ x ∈ Set.Ioo 0 π, profile x = profile π ∧
    ∀ c : ℝ, 0 < c → c < 1 → profile (c*π) < profile (c*x) := by
  obtain ⟨a,ha,_,_,_,f⟩ := NativeSlotGlobal.globalMinimum
  have pa := pi_div_two_pos.trans ha.1
  have h := f π pi_pos.le ha.2.ne'
  have cp : 0 < C := by unfold C; positivity
  have r : profile π < profile 0 := by
    rw [origin]
    apply ((le_abs_self _).trans (NativeSlotDecay.decay π pi_pos)).trans_lt
    rw [div_lt_iff₀ pi_pos,mul_comm C]
    exact mul_lt_mul_of_pos_right (by linarith [pi_gt_three]) cp
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' pa.le NativeSlotProfileLimit.continuous.continuousOn
    (show profile π ∈ Set.Icc (profile a) (profile 0) from ⟨h.le,r.le⟩)
  have l := hx.2.trans_lt ha.2
  refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,l⟩,e,?_⟩
  · intro eq
    rw [← eq] at e
    exact r.ne e.symm
  intro c p q
  have v := ordered c p q ⟨hx.1,l.le⟩ ⟨pi_pos.le,le_rfl⟩ l
  unfold contrast at v
  rw [e] at v
  linarith

#print axioms recover
#print axioms collision
end
end NativeSlotTwoScales
