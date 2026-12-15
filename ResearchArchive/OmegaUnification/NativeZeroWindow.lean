import D5.S3.Weil.ZeroData.CumulativeRiemannVonMangoldt

namespace NativeZeroWindow
open Filter Real
open scoped Topology
open D5.S3.Weil.ZeroData.CumulativeRiemannVonMangoldt
open D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness

noncomputable def count (T : ℝ) : ℝ := Zeta23.zetaZeroConfig.N 0 T

theorem rescaled (a : ℝ) (ha : 0 < a) :
    Tendsto (fun T => count (a*T)/(T*log T)) atTop (𝓝 (a/(2*π))) := by
  have h := cumulative_count_asymptotic.comp (tendsto_id.const_mul_atTop ha)
  have hz : Tendsto (fun T : ℝ => log a / log T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (log a)
  have t := (h.mul_const a).mul (hz.const_add 1)
  rw [add_zero,mul_one,one_div,inv_mul_eq_div] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_gt_atTop (1/a)] with T ht hu
  have hp : 0 < T := by linarith
  have he : 1 < a*T := by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hu
  have hl := Real.log_pos ht
  have hm := Real.log_pos he
  change count (a*T)/(a*T*log (a*T))*a*(1+log a/log T) = _
  field_simp
  rw [Real.log_mul ha.ne' hp.ne']
  ring

theorem window (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun T => (count (b*T)-count (a*T))/(T*log T)) atTop
      (𝓝 ((b-a)/(2*π))) := by
  simpa only [sub_div] using (rescaled b hb).sub (rescaled a ha)

open scoped Classical
noncomputable def points (u v : ℝ) : Finset ℂ :=
  (Zeta23.zetaZeroConfig.finite_window u v).toFinset

noncomputable def mass (u v : ℝ) : ℝ :=
  ∑ z ∈ points u v, (Zeta23.zetaZeroConfig.mult z : ℝ) / (1/4+z.im^2)

theorem mass_bounds (u v : ℝ) (hu : 0 ≤ u) :
    let n := ∑ z ∈ points u v, (Zeta23.zetaZeroConfig.mult z : ℝ)
    n/(1/4+v^2) ≤ mass u v ∧ mass u v ≤ n/(1/4+u^2) := by
  have h (z : ℂ) (hz : z ∈ points u v) : u < z.im ∧ z.im ≤ v :=
    ((Zeta23.zetaZeroConfig.finite_window u v).mem_toFinset.mp hz).2
  have hs (d : ℝ) : (∑ z ∈ points u v, (Zeta23.zetaZeroConfig.mult z : ℝ))/d =
      ∑ z ∈ points u v, (Zeta23.zetaZeroConfig.mult z : ℝ)/d := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  dsimp only [mass]
  rw [hs,hs]
  constructor
  · apply Finset.sum_le_sum
    intro z hz
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add le_rfl (pow_le_pow_left₀ (hu.trans (h z hz).1.le) (h z hz).2 2))
  · apply Finset.sum_le_sum
    intro z hz
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add le_rfl (pow_le_pow_left₀ hu (h z hz).1.le 2))

#print axioms mass_bounds
theorem split_sum (u v w : ℝ) (hu : u ≤ v) (hv : v ≤ w) (f : ℂ → ℝ) :
    ∑ z ∈ points u w, f z = (∑ z ∈ points u v, f z) + ∑ z ∈ points v w, f z := by
  have mem (x y : ℝ) (z : ℂ) : z ∈ points x y ↔
      z ∈ Zeta23.zetaZeroConfig.carrier ∧ x < z.im ∧ z.im ≤ y :=
    (Zeta23.zetaZeroConfig.finite_window x y).mem_toFinset
  have eq : points u w = points u v ∪ points v w := by
    ext z
    rw [Finset.mem_union,mem,mem,mem]
    constructor
    · rintro ⟨h,a,b⟩
      rcases le_or_gt z.im v with c|c
      · exact Or.inl ⟨h,a,c⟩
      · exact Or.inr ⟨h,c,b⟩
    · rintro (⟨h,a,b⟩|⟨h,a,b⟩)
      · exact ⟨h,a,b.trans hv⟩
      · exact ⟨h,hu.trans_lt a,b⟩
  rw [eq,Finset.sum_union]
  exact Finset.disjoint_left.mpr fun z h k =>
    (not_lt.mpr ((mem _ _ z).mp h).2.2) ((mem _ _ z).mp k).2.1

theorem origin (v : ℝ) :
    count v = ∑ z ∈ points 0 v, (Zeta23.zetaZeroConfig.mult z : ℝ) := by
  unfold count Zeta23.ZeroConfig.N Zeta23.ZeroConfig.window
  rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zetaZeroConfig.finite_window 0 v),
    Nat.cast_sum]
  rfl

theorem mult_eq (u v : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) :
    (∑ z ∈ points u v, (Zeta23.zetaZeroConfig.mult z : ℝ)) = count v-count u := by
  rw [origin,origin,split_sum 0 u v hu hv,add_sub_cancel_left]

#print axioms mult_eq
noncomputable def edge (a b c T : ℝ) :=
  (count (b*T)-count (a*T))/(1/4+(c*T)^2) * (T/log T)

theorem edge_limit (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (edge a b c) atTop (𝓝 ((b-a)/(2*π)/c^2)) := by
  have hz : Tendsto (fun T : ℝ => (1/4)/T^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hd := hz.add_const (c^2)
  rw [zero_add] at hd
  apply ((window a b ha hb).div hd (by positivity)).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have hp : 0 < T := by linarith
  have hl := Real.log_pos ht
  unfold edge
  simp only [Pi.div_apply]
  field_simp

theorem edge_bounds (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∀ᶠ T in atTop, edge a b b T ≤ mass (a*T) (b*T) * (T/log T) ∧
      mass (a*T) (b*T) * (T/log T) ≤ edge a b a T := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have hp : 0 < T := by linarith
  have hm := mass_bounds (a*T) (b*T) (by positivity)
  dsimp only at hm
  rw [mult_eq _ _ (by positivity) (mul_le_mul_of_nonneg_right hab hp.le)] at hm
  have h := div_nonneg hp.le (Real.log_pos ht).le
  exact ⟨mul_le_mul_of_nonneg_right hm.1 h,mul_le_mul_of_nonneg_right hm.2 h⟩

#print axioms edge_limit
#print axioms edge_bounds
noncomputable def target (a b : ℝ) := (1/a-1/b)/(2*π)
noncomputable def scaledMass (a b T : ℝ) := mass (a*T) (b*T) * (T/log T)

theorem local_bound (a b δ : ℝ) (ha : 0 < a) (hab : a < b)
    (hg : b-a < δ*a) :
    ∀ᶠ T in atTop, |scaledMass a b T-target a b| < δ*target a b := by
  have hb := ha.trans hab
  have hp : 0 < target a b := div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt ha hab)) (by positivity)
  have hd : 0 < δ := pos_of_mul_pos_left ((sub_pos.mpr hab).trans hg) ha.le
  have lo : target a b - δ*target a b < (b-a)/(2*π)/b^2 := by
    rw [show (b-a)/(2*π)/b^2 = (a/b)*target a b by unfold target; field_simp]
    rw [← one_sub_mul]
    apply mul_lt_mul_of_pos_right _ hp
    rw [lt_div_iff₀ hb]
    linarith [mul_lt_mul_of_pos_left hab hd]
  have hi : (b-a)/(2*π)/a^2 < target a b + δ*target a b := by
    rw [show (b-a)/(2*π)/a^2 = (b/a)*target a b by unfold target; field_simp]
    rw [← one_add_mul]
    apply mul_lt_mul_of_pos_right _ hp
    rw [div_lt_iff₀ ha]
    linarith
  filter_upwards [edge_bounds a b ha hab.le,(tendsto_order.mp (edge_limit a b b ha hb hb)).1 _ lo,
    (tendsto_order.mp (edge_limit a b a ha hb ha)).2 _ hi] with T h l u
  unfold scaledMass
  rw [abs_lt]
  constructor <;> linarith [h.1,h.2]

#print axioms local_bound
theorem refine_bound (δ : ℝ) (hd : 0 < δ) (n : ℕ) (a b : ℝ)
    (ha : 0 < a) (hab : a < b) (hg : b-a < 2^n*(δ*a)) :
    ∀ᶠ T in atTop, |scaledMass a b T-target a b| < δ*target a b := by
  induction n generalizing a b with
  | zero => exact local_bound a b δ ha hab (by simpa using hg)
  | succ n ih =>
    let m := (a+b)/2
    have h1 : a < m := by unfold m; linarith
    have h2 : m < b := by unfold m; linarith
    rw [pow_succ] at hg
    have l : m-a < 2^n*(δ*a) := by unfold m; linarith
    have r : b-m < 2^n*(δ*m) := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1.le hd.le)
        (by positivity : (0:ℝ) ≤ 2^n)
      unfold m at *
      linarith
    filter_upwards [ih a m ha h1 l,ih m b (ha.trans h1) h2 r,
      eventually_gt_atTop (0:ℝ)] with T hl hr ht
    have hm : scaledMass a b T = scaledMass a m T + scaledMass m b T := by
      unfold scaledMass mass
      rw [split_sum _ (m*T) _ (mul_le_mul_of_nonneg_right h1.le ht.le)
        (mul_le_mul_of_nonneg_right h2.le ht.le),add_mul]
    have he : target a b = target a m + target m b := by unfold target; ring
    rw [hm,he,add_sub_add_comm,mul_add]
    exact (abs_add_le _ _).trans_lt (add_lt_add hl hr)

#print axioms refine_bound
theorem mass_limit (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    Tendsto (scaledMass a b) atTop (𝓝 (target a b)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < target a b := div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt ha hab)) (by positivity)
  let δ := ε / target a b
  have hd : 0 < δ := div_pos he hp
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((b-a)/(δ*a)) (by norm_num : (1:ℝ) < 2)
  have hg := (div_lt_iff₀ (mul_pos hd ha)).mp hn
  filter_upwards [refine_bound δ hd n a b ha hab hg] with T h
  rw [Real.dist_eq]
  simpa only [δ,div_mul_cancel₀ _ hp.ne'] using h

#print axioms mass_limit
noncomputable def H (T : ℝ) := log (2*T)/T
noncomputable def tail (T : ℝ) := sSup {x | ∃ U : ℝ, T ≤ U ∧ x = mass T U}

theorem H_drop (T : ℝ) (ht : 0 < T) : H T - H (2*T) = log T/(2*T) := by
  unfold H
  rw [log_mul (by norm_num) (by positivity : 2*T ≠ 0), log_mul (by norm_num) ht.ne']
  ring

theorem step_upper (c : ℝ) (hc : 1/(2*π) < c) :
    ∀ᶠ T in atTop, mass T (2*T) ≤ c*(H T - H (2*T)) := by
  have h : target 1 2 < c/2 := by unfold target; ring_nf at *; linarith
  filter_upwards [(tendsto_order.mp (mass_limit 1 2 (by norm_num) (by norm_num))).2 _ h,
    eventually_gt_atTop (1:ℝ)] with T he ht
  have hp : 0 < T := by linarith
  have hl := log_pos ht
  rw [H_drop T hp]
  simp only [scaledMass,one_mul] at he
  field_simp at he ⊢
  linarith

theorem mass_mono (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    mass a b ≤ mass a c := by
  unfold mass
  rw [split_sum a b c hab hbc]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

#print axioms step_upper
theorem tail_upper (c : ℝ) (hc : 1/(2*π) < c) :
    ∀ᶠ T in atTop, tail T ≤ c*H T ∧ ∀ U ≥ T, mass T U ≤ tail T := by
  obtain ⟨X,hX⟩ := eventually_atTop.1 (step_upper c hc)
  filter_upwards [eventually_ge_atTop X,eventually_gt_atTop (1:ℝ)] with T hx ht
  have hp : 0 < T := by linarith
  have hpow (n : ℕ) : T ≤ 2^n*T := le_mul_of_one_le_left hp.le (one_le_pow₀ (by norm_num))
  have he (n : ℕ) : mass T (2^n*T) ≤ c*(H T-H (2^n*T)) := by
    induction n with
    | zero =>
      have h : points T T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hh := ((Zeta23.zetaZeroConfig.finite_window T T).mem_toFinset.mp hz).2
        exact hh.1.not_ge hh.2
      simp [mass,h]
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      have hs := hX _ (hx.trans (hpow n))
      have eq : mass T (2*(2^n*T)) = mass T (2^n*T) + mass (2^n*T) (2*(2^n*T)) :=
        split_sum _ _ _ (hpow n) (by linarith [hpow n]) _
      rw [eq]
      linarith
  let S := {x | ∃ U : ℝ, T ≤ U ∧ x = mass T U}
  have hu : ∀ x ∈ S, x ≤ c*H T := by
    rintro _ ⟨U,hU,rfl⟩
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (U/T) (by norm_num : (1:ℝ) < 2)
    have hh : 0 ≤ H (2^n*T) := div_nonneg (log_nonneg (by linarith [hpow n])) (by positivity)
    apply (mass_mono T U _ hU ((div_lt_iff₀ hp).mp hn).le).trans
    exact (he n).trans (mul_le_mul_of_nonneg_left (sub_le_self _ hh)
      (le_trans (by positivity) hc.le))
  exact ⟨csSup_le (show S.Nonempty from ⟨_,T,le_rfl,rfl⟩) hu,
    fun U hU => le_csSup (show BddAbove S from ⟨_,hu⟩) ⟨U,hU,rfl⟩⟩

#print axioms tail_upper
theorem tail_limit :
    Tendsto (fun T => tail T * (T/log T)) atTop (𝓝 (1/(2*π))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hlim : Tendsto (target 1) atTop (𝓝 (1/(2*π))) := by
      unfold target
      simpa [one_div] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub 1).div_const (2*π)
    obtain ⟨b,hb,h⟩ := ((eventually_gt_atTop (1:ℝ)).and ((tendsto_order.mp hlim).1 a ha)).exists
    filter_upwards [(tendsto_order.mp (mass_limit 1 b zero_lt_one hb)).1 a h,
      tail_upper (1/(2*π)+1) (by linarith),eventually_gt_atTop (1:ℝ)] with T hl hu ht
    simp only [scaledMass,one_mul] at hl
    exact hl.trans_le (mul_le_mul_of_nonneg_right
      (hu.2 _ (le_mul_of_one_le_left (by linarith) hb.le))
      (div_nonneg (by linarith) (log_pos ht).le))
  · intro b hb
    obtain ⟨c,hc,hcb⟩ := exists_between hb
    have hz : Tendsto (fun T : ℝ => log 2/log T) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (log 2)
    have hl := (hz.const_add 1).const_mul c
    rw [add_zero,mul_one] at hl
    filter_upwards [tail_upper c hc,(tendsto_order.mp hl).2 b hcb,
      eventually_gt_atTop (1:ℝ)] with T hu he ht
    have hp : 0 < T := by linarith
    have hlog := log_pos ht
    apply (mul_le_mul_of_nonneg_right hu.1 (div_nonneg hp.le hlog.le)).trans_lt
    rw [H,log_mul (by norm_num) hp.ne']
    convert he using 1
    field_simp
    ring

#print axioms tail_limit
theorem scaled_tail (a Z : ℝ) (ha : 0 < a) (hZ : 0 < Z) :
    Tendsto (fun T : ℝ => tail (a*T) / Z * (T/log (T^2))) atTop
      (𝓝 (1/(4*π*Z*a))) := by
  have h := tail_limit.comp (tendsto_id.const_mul_atTop ha)
  have hz : Tendsto (fun T : ℝ => log a/log T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (log a)
  have ht := (h.mul (hz.const_add 1)).div_const (2*Z*a)
  rw [add_zero,mul_one,show 1/(2*π)/(2*Z*a) = 1/(4*π*Z*a) by field_simp; ring] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_gt_atTop (1/a)] with T hT hA
  have hp : 0 < T := by linarith
  have hm : 1 < a*T := by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hA
  have h₁ := log_pos hT
  have h₂ := log_pos hm
  change tail (a*T) * (a*T/log (a*T)) * (1+log a/log T) / (2*Z*a) = _
  rw [log_pow,Nat.cast_ofNat]
  field_simp
  rw [log_mul ha.ne' hp.ne']
  ring

theorem threshold_tail (d Z : ℝ) (hd : 0 < d) (hZ : 0 < Z) :
    Tendsto (fun B : ℝ => tail (√(B/d)) / Z * (√B/log B)) atTop
      (𝓝 (√d/(4*π*Z))) := by
  have ht := (scaled_tail (1/√d) Z (by positivity) hZ).comp Real.tendsto_sqrt_atTop
  rw [show 1/(4*π*Z*(1/√d)) = √d/(4*π*Z) by field_simp] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hb
  simp only [Function.comp_apply,Real.sq_sqrt hb.le]
  rw [Real.sqrt_div hb.le,one_div,inv_mul_eq_div]

#print axioms scaled_tail
#print axioms threshold_tail
#print axioms window
end NativeZeroWindow
