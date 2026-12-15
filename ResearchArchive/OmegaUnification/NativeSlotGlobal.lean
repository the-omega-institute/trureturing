import NativeSlotDecay
namespace NativeSlotGlobal
open Real Filter NativeSlotTail NativeSlotProfileLimit NativeSlotProfileIntegral NativeSlotProfileODE
open NativeSlotFirstMinimum NativeSlotDecay
open scoped Topology
noncomputable section

def H (m x : ℝ) := Q (x+2*π) - (x*profile x+2*π*m)/(x+2*π)^2

theorem diff (m x : ℝ) (p : 0 < x) :
    HasDerivAt (H m) (-4*π*(profile x-m)/(x+2*π)^3) x := by
  have a := (hasDerivAt_id' x).add_const (2*π)
  have h := ((NativeSlotProfileODE.derivative (x+2*π) (by positivity)).comp x a).sub
    (((((hasDerivAt_id' x).mul (ode x p)).add_const (2*π*m))).div
      (a.pow 2) (by change (x+2*π)^2 ≠ 0; positivity))
  convert h using 1
  · rfl
  simp only [Pi.mul_apply,Pi.pow_apply,cos_add_two_pi]
  field_simp
  ring

theorem vanishH (m : ℝ) : Tendsto (H m) atTop (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => x+2*π) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have a := (NativeSlotDecay.limit.sub (tendsto_const_nhds (x := m))).div_atTop t
  have b := (tendsto_const_nhds (x := 2*π)).div_atTop t
  have v := ((vanish.comp t).sub (NativeSlotDecay.limit.div_atTop t)).add (b.mul a)
  rw [sub_zero,zero_mul,add_zero] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply,H]
  field_simp
  ring

theorem negative : profile (π/2) < 0 := by
  have p := pi_div_two_pos
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (barrier (-1))
    (fun t => -2*C*(1+ -1*sin t)/t^3) (show π/2 < π by linarith)
    (fun t ht => (derivB (-1) t (p.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => derivB (-1) t (p.trans ht.1))
  have s := sin_lt_sin_of_lt_of_le_pi_div_two (x := π-u) (y := π/2)
    (by linarith [hu.2]) le_rfl (by linarith [hu.1])
  rw [sin_pi_sub,sin_pi_div_two] at s
  have cp : 0 < C := by unfold C; positivity
  have r := p.trans hu.1
  have v : -2*C*(1+ -1*sin u)/u^3 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by positivity)
  rw [e,div_lt_iff₀ (by linarith)] at v
  have w : 0 < barrier (-1) (π/2) := by linarith [positiveB (-1) π pi_pos (by norm_num)]
  simp [barrier,Q,sin_pi_div_two] at w
  exact (div_neg_iff.mp w).resolve_left (by intro h; linarith [h.2]) |>.1

theorem attained : ∃ b : ℝ, 0 ≤ b ∧ profile b < 0 ∧ ∀ x : ℝ, 0 ≤ x → profile b ≤ profile x := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (NativeSlotDecay.limit.eventually (lt_mem_nhds negative))
  obtain ⟨b,hb,v⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc 0 (max R (π/2))).Nonempty from ⟨π/2,pi_div_two_pos.le,le_max_right _ _⟩)
    NativeSlotProfileLimit.continuous.continuousOn
  have l := v (show π/2 ∈ Set.Icc 0 (max R (π/2)) from ⟨pi_div_two_pos.le,le_max_right _ _⟩)
  refine ⟨b,hb.1,lt_of_le_of_lt l negative,fun x hx => ?_⟩
  rcases le_total x (max R (π/2)) with h|h
  · exact v ⟨hx,h⟩
  exact le_trans l (le_of_lt (hR x ((le_max_left _ _).trans h)))

theorem compareH (m x y : ℝ) (p : 0 ≤ x) (q : x < y) :
    ∃ u ∈ Set.Ioo x y, -4*π*(profile u-m)/(u+2*π)^3 = (H m y-H m x)/(y-x) := by
  apply exists_hasDerivAt_eq_slope (H m) (fun t => -4*π*(profile t-m)/(t+2*π)^3) q
  · intro t ht
    have tp := p.trans ht.1
    have c := NativeSlotProfileLimit.continuous
    apply ContinuousAt.continuousWithinAt
    unfold H Q
    fun_prop (disch := positivity)
  exact fun t ht => diff m t (p.trans_lt ht.1)

theorem strictH (m x : ℝ) (p : 0 ≤ x) (n : m < 0)
    (h : ∀ t : ℝ, 0 ≤ t → m ≤ profile t) : 0 < H m x := by
  have anti : ∀ a b : ℝ, 0 ≤ a → a < b → H m b ≤ H m a := by
    intro a b ha hb
    obtain ⟨u,hu,e⟩ := compareH m a b ha hb
    have up := ha.trans_lt hu.1
    have l := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (show -4*π ≤ 0 by linarith [pi_pos])
        (sub_nonneg.mpr (h u up.le))) (show 0 ≤ (u+2*π)^3 by positivity)
    rw [e,div_le_iff₀ (sub_pos.mpr hb)] at l
    linarith
  obtain ⟨R,hR⟩ := eventually_atTop.1 (NativeSlotDecay.limit.eventually (lt_mem_nhds n))
  let y := max x R + 1
  have xy : x < y := by dsimp [y]; linarith [le_max_left x R]
  have yp := p.trans_lt xy
  have z : 0 ≤ H m (y+1) := by
    apply le_of_tendsto (vanishH m)
    filter_upwards [eventually_gt_atTop (y+1)] with b hb
    exact anti _ b (by positivity) hb
  obtain ⟨u,hu,e⟩ := compareH m y (y+1) yp.le (by linarith)
  have up := yp.trans hu.1
  have r : m < profile u := hR u (by dsimp [y] at hu; linarith [hu.1,le_max_right x R])
  have l := div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (show -4*π < 0 by linarith [pi_pos]) (sub_pos.mpr r))
    (show 0 < (u+2*π)^3 by positivity)
  rw [e,div_lt_iff₀ (by linarith)] at l
  linarith [anti x y p xy]

theorem locate (b : ℝ) (n : profile b < 0)
    (h : ∀ t : ℝ, 0 ≤ t → profile b ≤ profile t) : b ≤ π := by
  by_contra! l
  rcases lt_or_ge b (2*π) with r|r
  · obtain ⟨u,hu,e⟩ := sec π b pi_pos.le l
    obtain ⟨v,hv,f⟩ := sec b (2*π) (pi_pos.trans l).le r
    have w := falling u v hu.1.le (hu.2.trans hv.1) hv.2.le
    rw [e,f] at w
    exact (not_lt_of_ge (le_trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h π pi_pos.le)) (sub_pos.mpr l).le)
      (div_nonneg (sub_nonneg.mpr (h (2*π) (by positivity))) (sub_pos.mpr r).le))) w
  have p := sub_nonneg.mpr r
  have v := strictH _ _ p n h
  have bp := pi_pos.trans l
  unfold H Q at v
  rw [sub_add_cancel] at v
  field_simp at v
  nlinarith [mul_nonneg p (sub_nonneg.mpr (h _ p))]

theorem globalMinimum : ∃ a ∈ Set.Ioo (π/2) π, D a = 0 ∧ profile a = C*cos a ∧
    profile a < 0 ∧ ∀ x : ℝ, 0 ≤ x → x ≠ a → profile a < profile x := by
  obtain ⟨a,ha,d,e,_,f⟩ := firstMinimum
  obtain ⟨b,hb,n,h⟩ := attained
  have eq : b = a := by
    by_contra ne
    exact (h a ha.1.le).not_gt (f b ⟨hb,locate b n h⟩ ne)
  subst b
  refine ⟨a,⟨?_,ha.2⟩,d,e,n,?_⟩
  · by_contra! l
    have c := cos_nonneg_of_neg_pi_div_two_le_of_le
      (show -(π/2) ≤ a by linarith [ha.1,pi_pos]) l
    exact n.not_ge (e.symm ▸ mul_nonneg (show 0 ≤ C by unfold C; positivity) c)
  intro x hx ne
  apply lt_of_le_of_ne (h x hx)
  intro g
  have r := locate x (g ▸ n) (by rw [← g]; exact h)
  exact (f x ⟨hx,r⟩ ne).ne g

#print axioms globalMinimum
#print axioms strictH
end
end NativeSlotGlobal
