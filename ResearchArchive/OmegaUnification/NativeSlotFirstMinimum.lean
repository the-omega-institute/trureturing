import NativeSlotProfileIntegral
namespace NativeSlotFirstMinimum
open Real Filter NativeSlotTail NativeSlotWave NativeSlotProfile NativeSlotProfileLimit
open NativeSlotProfileODE NativeSlotProfileIntegral
open scoped Topology
noncomputable section

def D (x : ℝ) := (profile x-C*cos x)/x

theorem second (x : ℝ) (p : 0 < x) : HasDerivAt D (C*sin x/x) x := by
  have h := ((ode x p).sub ((hasDerivAt_cos x).const_mul C)).div (hasDerivAt_id' x) p.ne'
  convert h using 1
  · rfl
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem rising (x y : ℝ) (p : 0 < x) (q : x < y) (r : y ≤ π) : D x < D y := by
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope D (fun t => C*sin t/t) q
    (fun t ht => (second t (p.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => second t (p.trans ht.1))
  have v := p.trans hu.1
  have s := sin_pos_of_pos_of_lt_pi v (hu.2.trans_le r)
  have cp : 0 < C := by unfold C; positivity
  have w : 0 < C*sin u/u := by positivity
  rw [e,lt_div_iff₀ (sub_pos.mpr q)] at w
  linarith

theorem origin : profile 0 = C := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have f : F 0 = M := by funext s; simp [F,M,NativeSlotShell.mass]
  have z : G 0 = Z := tendsto_nhds_unique (NativeSlotWave.limit 0) (by rw [f]; exact converges)
  apply tendsto_nhds_unique (moving _ (fun _ => 0) 0 t tendsto_const_nhds)
  simpa only [Function.comp_def,C,V,zero_div,z,f,one_mul] using NativeSlotTail.tail.comp t

theorem falling (x y : ℝ) (p : π ≤ x) (q : x < y) (r : y ≤ 2*π) : D y < D x := by
  have xp := pi_pos.trans_le p
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope D (fun t => C*sin t/t) q
    (fun t ht => (second t (xp.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => second t (xp.trans ht.1))
  have v := xp.trans hu.1
  have s := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (p.trans_lt hu.1))
    (show u-π < π by linarith [hu.2])
  rw [sin_sub_pi] at s
  have cp : 0 < C := by unfold C; positivity
  have w : C*sin u/u < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg cp (by linarith)) v
  rw [e,div_lt_iff₀ (sub_pos.mpr q)] at w
  linarith
theorem sec (a b : ℝ) (p : 0 ≤ a) (q : a < b) :
    ∃ u ∈ Set.Ioo a b, D u = (profile b-profile a)/(b-a) :=
  exists_hasDerivAt_eq_slope profile D q NativeSlotProfileLimit.continuous.continuousOn
    (fun t ht => ode t (p.trans_lt ht.1))

theorem rightSign : 0 < D π := by
  by_contra! h
  have v : profile π ≤ -C := by
    unfold D at h
    rw [cos_pi,div_nonpos_iff] at h
    rcases h with h|h <;> linarith [pi_pos]
  obtain ⟨u,hu,e⟩ := sec π (2*π) pi_pos.le (by linarith [pi_pos])
  have s := (falling π u le_rfl hu.1 hu.2.le).trans_le h
  rw [e,div_lt_iff₀ (by linarith [pi_pos])] at s
  linarith [(abs_le.mp (bounded (2*π))).1]

theorem root : ∃ a ∈ Set.Ioo 0 π, D a = 0 := by
  obtain ⟨u,hu,e⟩ := sec 0 π le_rfl pi_pos
  rw [origin,sub_zero] at e
  have v : D u ≤ 0 := by
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (abs_le.mp (bounded π)).2) pi_pos.le
  have c : ContinuousOn D (Set.Icc u π) :=
    fun x hx => (second x (hu.1.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨a,ha,g⟩ := intermediate_value_Icc hu.2.le c
    (show 0 ∈ Set.Icc (D u) (D π) from ⟨v,rightSign.le⟩)
  refine ⟨a,⟨hu.1.trans_le ha.1,lt_of_le_of_ne ha.2 ?_⟩,g⟩
  intro h
  rw [h] at g
  exact rightSign.ne g.symm

theorem firstMinimum : ∃ a ∈ Set.Ioo 0 π, D a = 0 ∧ profile a = C*cos a ∧
    (∀ x ∈ Set.Ioo 0 π, D x = 0 → x = a) ∧
    ∀ x ∈ Set.Icc 0 π, x ≠ a → profile a < profile x := by
  obtain ⟨a,ha,h⟩ := root
  refine ⟨a,ha,h,?_,?_,?_⟩
  · unfold D at h
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right ha.1.ne')
  · intro x hx e
    rcases lt_trichotomy x a with l|l|l
    · linarith [rising x a hx.1 l ha.2.le]
    · exact l
    · linarith [rising a x ha.1 l hx.2.le]
  · intro x hx ne
    rcases lt_or_gt_of_ne ne with l|l
    · obtain ⟨u,hu,e⟩ := sec x a hx.1 l
      have s := rising u a (hx.1.trans_lt hu.1) hu.2 ha.2.le
      rw [h,e,div_lt_iff₀ (sub_pos.mpr l)] at s
      linarith
    · obtain ⟨u,hu,e⟩ := sec a x ha.1.le l
      have s := rising a u ha.1 hu.1 (hu.2.le.trans hx.2)
      rw [h,e,lt_div_iff₀ (sub_pos.mpr l)] at s
      linarith

#print axioms second
#print axioms firstMinimum
#print axioms root
end
end NativeSlotFirstMinimum
