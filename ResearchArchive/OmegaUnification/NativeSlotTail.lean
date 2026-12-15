import NativeSlotShell
namespace NativeSlotTail
open Real Filter NativeSlotShell
open scoped Topology
noncomputable section

def M := mass 0
def C : ℝ := 1/(2*π)
def f (c T : ℝ) := M T + c*(log T/T)

theorem mono : Monotone M := by
  intro x y h
  unfold M mass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ρ hr
    simp only [Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq] at hr ⊢
    exact ⟨hr.1,hr.2.1,hr.2.2.trans h⟩
  · intros; positivity

theorem add (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) : M y = M x + mass x y := by
  classical
  have e : (Zeta23.zerosIn_finite 0 y).toFinset =
      (Zeta23.zerosIn_finite 0 x).toFinset ∪ (Zeta23.zerosIn_finite x y).toFinset := by
    ext ρ
    simp only [Finset.mem_union,Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p,q,r⟩
      exact (le_or_gt ρ.im x).imp (fun t => ⟨p,q,t⟩) (fun t => ⟨p,t,r⟩)
    · rintro (⟨p,q,r⟩|⟨p,q,r⟩)
      · exact ⟨p,q,r.trans hy⟩
      · exact ⟨p,hx.trans_lt q,r⟩
  unfold M mass
  rw [e,Finset.sum_union]
  apply Finset.disjoint_left.mpr
  intro ρ a b
  simp only [Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq] at a b
  exact (not_lt.mpr a.2.2) b.2.1

def shift (b c T : ℝ) := c*(log T/T - log (b*T)/(b*T))*T/log T

theorem shiftLim (b c : ℝ) (p : 0 < b) :
    Tendsto (shift b c) atTop (𝓝 (c*((b-1)/b))) := by
  have h := ((tendsto_const_nhds (x := log b)).div_atTop Real.tendsto_log_atTop)
  have t := (((h.const_sub (b-1)).div_const b).const_mul c)
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 1] with T ht
  have := log_pos ht
  have d := zero_lt_one.trans ht
  unfold shift
  rw [log_mul p.ne' d.ne']
  field_simp
  ring

theorem steps (c d : ℝ) (hc : c < C) (hd : C < d) :
    ∃ b : ℝ, 1 < b ∧ ∀ᶠ T in atTop, f c T ≤ f c (b*T) ∧ f d (b*T) ≤ f d T := by
  have i : Tendsto (fun b : ℝ => b) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have h := i.const_mul c
  have g := i.const_mul C
  rw [mul_one] at h g
  have e : ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b := self_mem_nhdsWithin
  obtain ⟨b,p,q,r⟩ := (e.and
    ((h.eventually (gt_mem_nhds hc)).and (g.eventually (gt_mem_nhds hd)))).exists
  change 1 < b at p
  change c*b < C at q
  change C*b < d at r
  have bp := zero_lt_one.trans p
  have l : c*((b-1)/b) < (b-1)/(2*π)/b^2 := by
    unfold C at q
    field_simp at q ⊢
    nlinarith [mul_lt_mul_of_pos_left q (sub_pos.mpr p)]
  have u : (b-1)/(2*π)/(1:ℝ)^2 < d*((b-1)/b) := by
    unfold C at r
    field_simp at r ⊢
    nlinarith [mul_lt_mul_of_pos_left r (sub_pos.mpr p)]
  refine ⟨b,p,?_⟩
  filter_upwards [(shiftLim b c bp).eventually_lt (edgeLimit b b p.le bp) l,
    (edgeLimit b 1 p.le one_pos).eventually_lt (shiftLim b d bp) u,
    eventually_gt_atTop 1] with T hl hu ht
  have s := sandwich b T ht
  have t := zero_lt_one.trans ht
  have v := (div_lt_div_iff_of_pos_right (log_pos ht)).mp (show shift b c T <
    mass T (b*T)*T/log T from hl.trans_le s.1)
  have w := (div_lt_div_iff_of_pos_right (log_pos ht)).mp (show mass T (b*T)*T/log T <
    shift b d T from s.2.trans_lt hu)
  unfold f
  rw [add T _ t.le (le_mul_of_one_le_left t.le p.le)]
  constructor <;> linarith [(mul_lt_mul_iff_left₀ t).mp v,(mul_lt_mul_iff_left₀ t).mp w]


theorem iterate (c d : ℝ) (hc : c < C) (hd : C < d) :
    ∀ᶠ T in atTop, 1 < T ∧ ∃ x : ℕ → ℝ, Tendsto x atTop atTop ∧
      ∀ n, f c T ≤ f c (x n) ∧ f d (x n) ≤ f d T := by
  obtain ⟨b,hb,h⟩ := steps c d hc hd
  obtain ⟨U,u⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop U] with T t r
  have p := zero_lt_one.trans t
  refine ⟨t,fun n => b^n*T,(tendsto_pow_atTop_atTop_of_one_lt hb).atTop_mul_const p,?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have v := u (b^n*T) (r.trans (le_mul_of_one_le_left p.le (one_le_pow₀ hb.le)))
    dsimp only
    rw [pow_succ',mul_assoc]
    exact ⟨ih.1.trans v.1,v.2.trans ih.2⟩

def Z := ⨆ T, M T

theorem converges : Tendsto M atTop (𝓝 Z) := by
  have p : 0 < C := by unfold C; positivity
  obtain ⟨T,_,x,h,v⟩ := (iterate 0 (C+1) p (by linarith)).exists
  apply tendsto_atTop_ciSup mono
  refine ⟨f (C+1) T, ?_⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨n,a,b⟩ := ((h.eventually (eventually_ge_atTop y)).and
    (h.eventually (eventually_gt_atTop 1))).exists
  have l : 0 < log (x n) := log_pos b
  have q : 0 < x n := zero_lt_one.trans b
  exact (mono a).trans ((le_add_of_nonneg_right
    (show 0 ≤ (C+1)*(log (x n)/x n) by positivity)).trans (v n).2)

theorem trap (c d : ℝ) (hc : c < C) (hd : C < d) :
    ∀ᶠ T in atTop, c ≤ (Z-M T)*T/log T ∧ (Z-M T)*T/log T ≤ d := by
  filter_upwards [iterate c d hc hd] with T h
  obtain ⟨t,x,hx,v⟩ := h
  have lim (a : ℝ) : Tendsto (fun n => f a (x n)) atTop (𝓝 Z) := by
    have u := converges.add (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul a)
    rw [mul_zero,add_zero] at u
    exact u.comp hx
  have l := ge_of_tendsto (lim c) (Eventually.of_forall fun n => (v n).1)
  have u := le_of_tendsto (lim d) (Eventually.of_forall fun n => (v n).2)
  have p := zero_lt_one.trans t
  have q := log_pos t
  unfold f at l u
  field_simp at l u ⊢
  constructor <;> linarith

theorem tail : Tendsto (fun T => (Z-M T)*T/log T) atTop (𝓝 (1/(2*π))) := by
  change Tendsto _ _ (𝓝 C)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c,h,k⟩ := exists_between ha
    exact (trap c (C+1) k (by linarith)).mono fun _ t => h.trans_le t.1
  · intro a ha
    obtain ⟨d,h,k⟩ := exists_between ha
    exact (trap (C-1) d (by linarith) h).mono fun _ t => t.2.trans_lt k

#print axioms tail
#print axioms converges

end
end NativeSlotTail
