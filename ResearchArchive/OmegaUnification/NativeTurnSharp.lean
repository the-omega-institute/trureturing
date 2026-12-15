import NativeConcrete

namespace NativeWords
open NativeFourAxis Real
noncomputable section

theorem arc_rigid (t y z r s : ℝ)
    (hc : y^2+z^2 = r^2+s^2) (hx : ‖vec t y z‖ ≤ 1/1024)
    (ha : compatible (triple t y z) (triple t r s) 0) : r = y ∧ s = z := by
  have hy : ‖vec t r s‖ = ‖vec t y z‖ := by
    have eq : ‖vec t r s‖^2 = ‖vec t y z‖^2 := by rw [vec_sq,vec_sq]; linarith
    nlinarith [norm_nonneg (vec t y z), norm_nonneg (vec t r s)]
  let u := (y-r)/2
  let v := (z-s)/2
  have hv : compatible (volumes 0 u v) (fun i => -volumes 0 (-u) (-v) i) (0^3+(0:ℝ)^3) := by
    refine ⟨0,0,volumes 0 u v,fun i => ?_⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> simp [volumes,cubic] <;> ring_nf <;> simp
  have h := concrete_joint t y z r s 0 u v (-u) (-v) 0 0
    ‖vec 0 (y-r) (z-s)‖ (-(2/√3)) le_rfl (by norm_num) (by simp)
    (by unfold u v; exact le_of_eq (by ring))
    (by rw [neg_sq, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; norm_num)
    (by rw [vec_sq]; ring)
    (fun w hw p hp => outer_bound w hw p hp t y z r s hx hy) ha hv
  unfold u v at h
  constructor <;> nlinarith [sq_nonneg (y-r),sq_nonneg (z-s)]

theorem diagonal_ok (t : ℝ) (ht : 0 ≤ t) :
    ambiguity t t t (scaleFactor t t t*t) := by
  let x := scaleFactor t t t*t
  have hp : 0 ≤ x^3 := by unfold x scaleFactor; positivity
  refine ⟨t,t,rfl,⟨0,0,triple t t t,by intro i; simp⟩,?_⟩
  change compatible (volumes x x x) (fun i => -volumes x x x i) (x^3+x^3)
  refine ⟨2*x^3,-(2*x^3),fun _ => 0,fun i => ?_⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp only [volumes,cubic] <;> constructor <;> constructor <;> linarith

theorem axis_lower (t u b : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hx : ‖vec t u 0‖ ≤ 1/1024) (h : ambiguity t u 0 b) :
    scaleFactor t u 0 * u ≤ b := by
  obtain ⟨r,s,hc,ha,hv⟩ := h
  obtain ⟨hr,hs⟩ := arc_rigid t u 0 r s hc hx ha
  rw [hr,hs] at hv
  have hp : 0 ≤ (scaleFactor t u 0 * t)^3+b^3 := by unfold scaleFactor; positivity
  obtain ⟨l,hl⟩ := (common_reading _ _ _ hp).mp hv
  have h0 := hl 0
  have h3 := hl 3
  simp only [volumes,cubic,mul_zero] at h0 h3
  apply cube_cap
  linarith

theorem sharp_turn (t c : ℝ) (ht : 0 < t) (hu : t ≤ 1/2048)
    (hc : 0 ≤ c) (hs : c < √2) :
    let b := scaleFactor t t t*t
    t^2+t^2 = (√2*t)^2+(0:ℝ)^2 ∧ ‖vec t t t‖ ≤ 1/1024 ∧
      ambiguity t t t b ∧ ¬ ambiguity t (√2*t) 0 (c*b) := by
  intro b
  have eq : t^2+t^2 = (√2*t)^2+(0:ℝ)^2 := by
    rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have h : 3*t^2 ≤ (1/1024:ℝ)^2 := by nlinarith
  have hx : ‖vec t (√2*t) 0‖ ≤ 1/1024 := by
    nlinarith [vec_sq t (√2*t) 0]
  refine ⟨eq,by nlinarith [vec_sq t t t], diagonal_ok t ht.le, ?_⟩
  have bp : 0 < b := by unfold b scaleFactor; positivity
  intro ha
  have hh := axis_lower _ _ _ ht.le (mul_nonneg hc bp.le) hx ha
  have he : scaleFactor t (√2*t) 0 = scaleFactor t t t := by
    unfold scaleFactor
    rw [add_assoc (1+t^2), ← eq, ← add_assoc]
  rw [he, mul_left_comm] at hh
  exact (mul_lt_mul_of_pos_right hs bp).not_ge hh

theorem volume_pairs (x y z e : ℝ) (he : 0 ≤ e) :
    compatible (volumes x y z) (fun i => -volumes x y z i) e ↔
    |x^3| + |y^3| ≤ e ∧ |x^3| + |z^3| ≤ e ∧ |y^3| + |z^3| ≤ e := by
  rw [common_reading _ _ _ he]
  constructor
  · rintro ⟨l,h⟩
    have a := h 0
    have b := h 1
    have c := h 2
    have d := h 3
    simp only [volumes,cubic] at a b c d
    have cap (u v : ℝ) (h1 : u+v ≤ e) (h2 : u-v ≤ e)
        (h3 : v-u ≤ e) (h4 : -u-v ≤ e) : |u|+|v| ≤ e := by
      rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv <;>
        simp only [abs_of_nonneg, abs_of_nonpos, *] <;> linarith
    refine ⟨cap _ _ ?_ ?_ ?_ ?_,cap _ _ ?_ ?_ ?_ ?_,cap _ _ ?_ ?_ ?_ ?_⟩ <;> linarith
  · rintro ⟨hxy,hxz,hyz⟩
    let F := fun i => volumes x y z i - -volumes x y z i
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
    refine ⟨F j, fun i => ⟨hj i (Finset.mem_univ i), ?_⟩⟩
    have cap (u v : ℝ) (h : |u|+|v| ≤ e) :
        u+v ≤ e ∧ u-v ≤ e ∧ v-u ≤ e ∧ -u-v ≤ e := by
      have a := le_abs_self u
      have b := neg_le_abs u
      have c := le_abs_self v
      have d := neg_le_abs v
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    have a := cap _ _ hxy
    have b := cap _ _ hxz
    have c := cap _ _ hyz
    change F i ≤ F j + 4*e
    have cases4 (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl <;>
      simp only [F,volumes,cubic] <;> linarith

#print axioms volume_pairs
def budgetCube (t y z : ℝ) : ℝ :=
  let a := scaleFactor t y z
  let Y := |(a*y)^3|
  let Z := |(a*z)^3|
  max (max Y Z) (Y+Z-(a*t)^3)

theorem exact_budget (t y z b : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hx : ‖vec t y z‖ ≤ 1/1024) :
    ambiguity t y z b ↔ budgetCube t y z ≤ b^3 := by
  let a := scaleFactor t y z
  have hp : 0 ≤ (a*t)^3 := by unfold a scaleFactor; positivity
  have h := volume_pairs (a*t) (a*y) (a*z) ((a*t)^3+b^3) (by positivity)
  rw [abs_of_nonneg hp] at h
  change ambiguity t y z b ↔ max (max |(a*y)^3| |(a*z)^3|)
    (|(a*y)^3| + |(a*z)^3| - (a*t)^3) ≤ b^3
  rw [max_le_iff,max_le_iff]
  constructor
  · rintro ⟨r,s,hc,ha,hv⟩
    obtain ⟨hr,hs⟩ := arc_rigid t y z r s hc hx ha
    rw [hr,hs] at hv
    obtain ⟨h1,h2,h3⟩ := h.mp hv
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨y,z,rfl,⟨0,0,triple t y z,by intro i; simp⟩,
      h.mpr ⟨by linarith,by linarith,by linarith⟩⟩

theorem quarter_cube (t y z : ℝ) : budgetCube t (-z) y = budgetCube t y z := by
  have h : scaleFactor t (-z) y = scaleFactor t y z := by
    unfold scaleFactor
    rw [neg_sq, add_right_comm (1+t^2)]
  unfold budgetCube
  simp only [h, mul_neg, abs_pow, abs_neg]
  rw [max_comm (|scaleFactor t y z * z|^3), add_comm (|scaleFactor t y z * z|^3)]

theorem quarter_ambiguity (t y z b : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hx : ‖vec t y z‖ ≤ 1/1024) :
    ambiguity t (-z) y b ↔ ambiguity t y z b := by
  have hr : ‖vec t (-z) y‖ ≤ 1/1024 := by
    nlinarith [vec_sq t (-z) y, vec_sq t y z, norm_nonneg (vec t y z)]
  rw [exact_budget _ _ _ _ ht hb hr, exact_budget _ _ _ _ ht hb hx, quarter_cube]

theorem one_two_quarters (t y z b : ℝ) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hx : ‖vec t y z‖ ≤ 1/1024) :
    ambiguity t (-z) y b ↔ ambiguity t (-y) (-z) b := by
  have hr : ‖vec t (-z) y‖ ≤ 1/1024 := by
    nlinarith [vec_sq t (-z) y, vec_sq t y z, norm_nonneg (vec t y z)]
  exact (quarter_ambiguity t (-z) y b ht hb hr).symm

#print axioms one_two_quarters
#print axioms exact_budget
#print axioms quarter_cube
#print axioms quarter_ambiguity
open scoped Quaternion RealInnerProductSpace

def axialRotor (α : ℝ) : ℍ := ⟨cos (α/2), sin (α/2), 0, 0⟩

theorem axial_unit (α : ℝ) : ‖axialRotor α‖ = 1 := by
  have h : ‖axialRotor α‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Quaternion.inner_def]
    simp [axialRotor, ← pow_two, cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (axialRotor α)]

theorem axial_action (t y z α : ℝ) :
    axialRotor α * vec t y z * star (axialRotor α) =
      vec t (y*cos α-z*sin α) (y*sin α+z*cos α) := by
  have hc : cos α = cos (α/2)^2 - sin (α/2)^2 := by
    conv_lhs => rw [show α = α/2+α/2 by ring, cos_add]
    ring
  have hs : sin α = 2*sin (α/2)*cos (α/2) := by
    conv_lhs => rw [show α = α/2+α/2 by ring, sin_add]
    ring
  ext <;> simp [axialRotor, vec, hc, hs] <;>
    nlinarith [congrArg (fun u : ℝ => u*t) (cos_sq_add_sin_sq (α/2))]

def phaseState (t r α : ℝ) := vec t (r*cos α) (r*sin α)

theorem axial_flow (t r α β : ℝ) :
    axialRotor β * phaseState t r α * star (axialRotor β) = phaseState t r (α+β) := by
  unfold phaseState
  rw [axial_action, cos_add, sin_add]
  congr 1 <;> ring

theorem quarter_clock (t r α ω Δ τ : ℝ) (h : ω*Δ = π/2) :
    budgetCube t (r*cos (α+ω*(τ+Δ))) (r*sin (α+ω*(τ+Δ))) =
    budgetCube t (r*cos (α+ω*τ)) (r*sin (α+ω*τ)) := by
  rw [mul_add, h, ← add_assoc, cos_add_pi_div_two, sin_add_pi_div_two, mul_neg, quarter_cube]

#print axioms axial_unit
#print axioms axial_action
#print axioms axial_flow
#print axioms quarter_clock
theorem phase_chord (t r α β : ℝ) :
    ‖phaseState t r (α+β) - phaseState t r α‖^2 = 2*r^2*(1-cos β) := by
  have he : phaseState t r (α+β) - phaseState t r α =
      vec 0 (r*cos (α+β)-r*cos α) (r*sin (α+β)-r*sin α) := by
    ext <;> simp [phaseState,vec]
  rw [he, vec_sq]
  have h := cos_sub (α+β) α
  rw [add_sub_cancel_left] at h
  linear_combination r^2 * cos_sq_add_sin_sq (α+β) + r^2 * cos_sq_add_sin_sq α + 2*r^2 * h

theorem time_separation (t r α ω Δ τ : ℝ) (h : ω*Δ = π/2) :
    ‖phaseState t r (α+ω*(τ+Δ)) - phaseState t r (α+ω*τ)‖^2 = 2*r^2 ∧
    ‖phaseState t r (α+ω*(τ+2*Δ)) - phaseState t r (α+ω*τ)‖^2 = 4*r^2 := by
  rw [show α+ω*(τ+Δ) = α+ω*τ+π/2 by linarith,
      show α+ω*(τ+2*Δ) = α+ω*τ+π by linarith, phase_chord,phase_chord,
      cos_pi_div_two,cos_pi]
  constructor <;> ring

#print axioms phase_chord
#print axioms time_separation
def phaseBudget (t r α : ℝ) := budgetCube t (r*cos α) (r*sin α)

theorem interior_drop (t r α : ℝ) (ht : 0 ≤ t) (hr : 0 < r)
    (ha : 0 < α) (hb : α < π/2) :
    phaseBudget t r α < phaseBudget t r 0 := by
  let y := r*cos α
  let z := r*sin α
  let a := scaleFactor t r 0
  have hy : 0 < y := mul_pos hr (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hb⟩)
  have hz : 0 < z := mul_pos hr (sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos]))
  have hp : 0 < a := by unfold a scaleFactor; positivity
  have he : y^2+z^2 = r^2 := by
    unfold y z
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  have hs : scaleFactor t y z = a := by
    unfold a scaleFactor
    rw [add_assoc (1+t^2),he]
    ring_nf
  have hy' : y < r := by nlinarith [sq_pos_of_pos hz]
  have hz' : z < r := by nlinarith [sq_pos_of_pos hy]
  have h : y^3+z^3 < r^3 := by
    nlinarith [mul_lt_mul_of_pos_right hy' (sq_pos_of_pos hy),
      mul_lt_mul_of_pos_right hz' (sq_pos_of_pos hz), congrArg (fun q => q*r) he]
  have h' : (a*y)^3 + (a*z)^3 < (a*r)^3 := by
    rw [mul_pow a y, mul_pow a z, mul_pow a r, ← mul_add]
    exact mul_lt_mul_of_pos_left h (pow_pos hp 3)
  unfold phaseBudget
  rw [cos_zero,sin_zero,mul_one,mul_zero]
  change budgetCube t y z < budgetCube t r 0
  unfold budgetCube
  rw [hs]
  apply lt_of_lt_of_le _ (le_trans (le_max_left _ _) (le_max_left _ _))
  change max (max |(a*y)^3| |(a*z)^3|) (|(a*y)^3|+|(a*z)^3|-(a*t)^3) < |(a*r)^3|
  rw [abs_of_pos (by positivity : 0 < (a*y)^3),abs_of_pos (by positivity : 0 < (a*z)^3),
    abs_of_pos (by positivity : 0 < (a*r)^3),max_lt_iff,max_lt_iff]
  have h1 : 0 ≤ (a*y)^3 := by positivity
  have h2 : 0 ≤ (a*z)^3 := by positivity
  have h3 : 0 ≤ (a*t)^3 := by positivity
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

#print axioms interior_drop
theorem phase_min_period (t r : ℝ) (ht : 0 ≤ t) (hr : 0 < r) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic (phaseBudget t r) p} (π/2) := by
  constructor
  · refine ⟨by positivity,fun α => ?_⟩
    unfold phaseBudget
    rw [cos_add_pi_div_two, sin_add_pi_div_two, mul_neg, quarter_cube]
  · rintro p ⟨hp,h⟩
    by_contra! hlt
    exact (interior_drop t r p ht hr hp hlt).ne (by simpa using h 0)

theorem flat_zero (t p : ℝ) : Function.Periodic (phaseBudget t 0) p := by
  intro α
  simp [phaseBudget]

#print axioms phase_min_period
#print axioms flat_zero
theorem clock_min_period (t r α ω : ℝ) (ht : 0 ≤ t) (hr : 0 < r) (hw : 0 < ω) :
    IsLeast {p : ℝ | 0 < p ∧ Function.Periodic
      (fun τ : ℝ => phaseBudget t r (α+ω*τ)) p} ((π/2)/ω) := by
  constructor
  · refine ⟨by positivity, fun τ => ?_⟩
    exact quarter_clock t r α ω _ τ (mul_div_cancel₀ _ hw.ne')
  · rintro p ⟨hp,h⟩
    rw [div_le_iff₀ hw, mul_comm p]
    apply (phase_min_period t r ht hr).2
    refine ⟨mul_pos hw hp, fun x => ?_⟩
    have eq : α + ω*((x-α)/ω) = x := by rw [mul_div_cancel₀ _ hw.ne']; ring
    have he := h ((x-α)/ω)
    change phaseBudget t r (α+ω*((x-α)/ω+p)) = phaseBudget t r (α+ω*((x-α)/ω)) at he
    rw [mul_add, ← add_assoc, eq] at he
    exact he

#print axioms clock_min_period
def sortedCost (q a b : ℝ) := max (a^3) (a^3+b^3-q)

theorem sorted_increases (q a b c d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hba : b ≤ a) (hac : a < c) (he : a^2+b^2 = c^2+d^2) :
    sortedCost q a b < sortedCost q c d := by
  have ha := hb.trans hba
  have hc := ha.trans_lt hac
  have h1 : 0 < (c-a)^2*(2*c+a) :=
    mul_pos (pow_pos (sub_pos.mpr hac) _) (by linarith)
  have h2 : 0 ≤ (b-d)^2*(b+2*d) := by positivity
  have h3 := mul_nonneg (sub_nonneg.mpr hba)
    (show 0 ≤ b^2-d^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hac.le) (show 0 ≤ c+a by linarith)])
  have h4 := congrArg (fun x => a*x) he
  have hs : a^3+b^3 < c^3+d^3 := by nlinarith only [h1,h2,h3,h4]
  exact max_lt (lt_of_lt_of_le (pow_lt_pow_left₀ hac ha (by decide : 3 ≠ 0)) (le_max_left _ _))
    (lt_of_lt_of_le (sub_lt_sub_right hs q) (le_max_right _ _))

theorem sorted_equal (q a b c d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hba : b ≤ a) (hdc : d ≤ c) (he : a^2+b^2 = c^2+d^2) :
    sortedCost q a b = sortedCost q c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have ac : a = c := le_antisymm
      (le_of_not_gt fun h' => (sorted_increases q c d a b hd hb hdc h' he.symm).ne h.symm)
      (le_of_not_gt fun h' => (sorted_increases q a b c d hb hd hba h' he).ne h)
    exact ⟨ac, by rw [ac] at he; nlinarith⟩
  · rintro ⟨rfl,rfl⟩
    rfl

#print axioms sorted_increases
#print axioms sorted_equal
theorem sorted_form (t y z : ℝ) :
    let a := scaleFactor t y z
    budgetCube t y z = sortedCost ((a*t)^3)
      (a * max |y| |z|) (a * min |y| |z|) := by
  intro a
  have hp : 0 ≤ a := by unfold a scaleFactor; positivity
  change max (max |(a*y)^3| |(a*z)^3|) (|(a*y)^3|+|(a*z)^3|-(a*t)^3) = _
  simp only [abs_pow,abs_mul,abs_of_nonneg hp,sortedCost]
  rcases le_total |y| |z| with h|h
  · rw [max_eq_right h,min_eq_left h,max_eq_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h hp) 3),add_comm]
  · rw [max_eq_left h,min_eq_right h,max_eq_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h hp) 3)]

theorem sorted_sq (y z : ℝ) :
    (max |y| |z|)^2 + (min |y| |z|)^2 = y^2+z^2 := by
  rcases le_total |y| |z| with h|h
  · rw [max_eq_right h,min_eq_left h,sq_abs,sq_abs,add_comm]
  · rw [max_eq_left h,min_eq_right h,sq_abs,sq_abs]

theorem budget_class (t y z u v : ℝ) (he : y^2+z^2 = u^2+v^2) :
    budgetCube t y z = budgetCube t u v ↔
      (|y| = |u| ∧ |z| = |v|) ∨ (|y| = |v| ∧ |z| = |u|) := by
  have h : scaleFactor t u v = scaleFactor t y z := by
    unfold scaleFactor
    rw [add_assoc (1+t^2),add_assoc (1+t^2),he]
  let a := scaleFactor t y z
  have ha : 0 < a := by unfold a scaleFactor; positivity
  have hs : (a * max |y| |z|)^2 + (a * min |y| |z|)^2 =
      (a * max |u| |v|)^2 + (a * min |u| |v|)^2 := by
    simp only [mul_pow, ← mul_add, sorted_sq, he]
  simp only [sorted_form,h]
  rw [sorted_equal _ _ _ _ _ (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left min_le_max ha.le)
    (mul_le_mul_of_nonneg_left min_le_max ha.le) hs,
    mul_right_inj' ha.ne',mul_right_inj' ha.ne']
  grind

#print axioms budget_class
theorem ambiguity_class (t y z u v : ℝ) (ht : 0 ≤ t)
    (he : y^2+z^2 = u^2+v^2) (hx : ‖vec t y z‖ ≤ 1/1024) :
    (∀ b : ℝ, 0 ≤ b → (ambiguity t y z b ↔ ambiguity t u v b)) ↔
      (|y| = |u| ∧ |z| = |v|) ∨ (|y| = |v| ∧ |z| = |u|) := by
  have hu : ‖vec t u v‖ ≤ 1/1024 := by
    nlinarith [vec_sq t y z, vec_sq t u v, norm_nonneg (vec t y z)]
  rw [← budget_class t y z u v he]
  have root (p q : ℝ) : ∃ b : ℝ, 0 ≤ b ∧ b^3 = budgetCube t p q := by
    have hp : 0 ≤ budgetCube t p q := by
      unfold budgetCube
      exact le_max_of_le_left (le_max_of_le_left (abs_nonneg _))
    exact ⟨_,Real.rpow_nonneg hp _, Real.rpow_inv_natCast_pow hp (by decide : 3 ≠ 0)⟩
  constructor
  · intro h
    have h' (b : ℝ) (hb : 0 ≤ b) : budgetCube t y z ≤ b^3 ↔ budgetCube t u v ≤ b^3 := by
      rw [← exact_budget _ _ _ _ ht hb hx, ← exact_budget _ _ _ _ ht hb hu]
      exact h b hb
    obtain ⟨a,ha,ea⟩ := root y z
    obtain ⟨b,hb,eb⟩ := root u v
    exact le_antisymm (((h' b hb).mpr eb.ge).trans eb.le) (((h' a ha).mp ea.ge).trans ea.le)
  · intro h b hb
    rw [exact_budget _ _ _ _ ht hb hx, exact_budget _ _ _ _ ht hb hu,h]

#print axioms ambiguity_class
theorem budget_cos_four (t r α β : ℝ) (hr : r ≠ 0)
    (he : phaseBudget t r α = phaseBudget t r β) : cos (4*α) = cos (4*β) := by
  have eq (x : ℝ) : (r*cos x)^2+(r*sin x)^2 = r^2 := by
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  have h := (budget_class t _ _ _ _ ((eq α).trans (eq β).symm)).mp he
  have cancel (u v : ℝ) (hu : |r*u| = |r*v|) : u^2 = v^2 := by
    have hs := congrArg (fun x : ℝ => x^2) hu
    simp only [sq_abs,mul_pow] at hs
    exact mul_left_cancel₀ (pow_ne_zero 2 hr) hs
  rw [show 4*α = 2*(2*α) by ring,show 4*β = 2*(2*β) by ring,
    cos_two_mul,cos_two_mul (2*β)]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [cos_two_mul α,cos_two_mul β,cancel _ _ h1]
  · have hc : cos (2*α) = -cos (2*β) := by
      rw [cos_two_mul,cos_two_mul]
      linarith [cancel _ _ h1,sin_sq_add_cos_sq β]
    rw [hc,neg_sq]

#print axioms budget_cos_four
theorem paired_budget (t r α β δ : ℝ) (hr : r ≠ 0) (hd : sin (4*δ) ≠ 0) :
    (phaseBudget t r α = phaseBudget t r β ∧
      phaseBudget t r (α+δ) = phaseBudget t r (β+δ)) ↔
      ∃ n : ℤ, α = β + (n:ℝ)*(π/2) := by
  constructor
  · rintro ⟨h,k⟩
    have hc := budget_cos_four t r α β hr h
    have hk := budget_cos_four t r _ _ hr k
    rw [mul_add, mul_add, cos_add, cos_add, hc] at hk
    have hs : sin (4*α) = sin (4*β) := mul_right_cancel₀ hd (by linarith)
    have he : cos (4*α-4*β) = 1 := by
      rw [cos_sub,hc,hs,← pow_two,← pow_two,cos_sq_add_sin_sq]
    obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp he
    exact ⟨n,by linarith⟩
  · rintro ⟨n,rfl⟩
    have hp : Function.Periodic (phaseBudget t r) (π/2) := by
      intro x
      unfold phaseBudget
      rw [cos_add_pi_div_two,sin_add_pi_div_two,mul_neg,quarter_cube]
    have h (x : ℝ) : phaseBudget t r (x+(n:ℝ)*(π/2)) = phaseBudget t r x := by
      simpa only [zsmul_eq_mul] using hp.zsmul n x
    rw [add_right_comm β ((n:ℝ)*(π/2)) δ]
    exact ⟨h β,h (β+δ)⟩

theorem eighth_pair (t r α β : ℝ) (hr : r ≠ 0) :
    (phaseBudget t r α = phaseBudget t r β ∧
      phaseBudget t r (α+π/8) = phaseBudget t r (β+π/8)) ↔
      ∃ n : ℤ, α = β + (n:ℝ)*(π/2) :=
  paired_budget t r α β _ hr (by rw [show 4*(π/8) = π/2 by ring,sin_pi_div_two]; norm_num)

#print axioms paired_budget
#print axioms eighth_pair
theorem phase_reflect (t r x : ℝ) : phaseBudget t r (-x) = phaseBudget t r x := by
  simp [phaseBudget, budgetCube, scaleFactor, cos_neg, sin_neg, mul_neg, abs_pow]

theorem blind_pair (t r δ : ℝ) (hd : sin (4*δ) = 0) :
    phaseBudget t r (π/8) = phaseBudget t r (-(π/8)) ∧
    phaseBudget t r (π/8+δ) = phaseBudget t r (-(π/8)+δ) ∧
    ¬ ∃ n : ℤ, π/8 = -(π/8) + (n:ℝ)*(π/2) := by
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hd
  have hp : Function.Periodic (phaseBudget t r) (π/2) := by
    intro x
    unfold phaseBudget
    rw [cos_add_pi_div_two,sin_add_pi_div_two,mul_neg,quarter_cube]
  refine ⟨(phase_reflect _ _ _).symm,?_,?_⟩
  · rw [show π/8+δ = -(-(π/8)+δ) + n • (π/2) by rw [zsmul_eq_mul]; linarith,
      hp.zsmul n,phase_reflect]
  · rintro ⟨m,hm⟩
    have h : (2*(m:ℝ)-1)*π = 0 := by linarith
    have h' := (mul_eq_zero.mp h).resolve_right pi_pos.ne'
    have h'' : (2:ℤ)*m = 1 := by exact_mod_cast (sub_eq_zero.mp h')
    omega

theorem pair_complete_iff (t r δ : ℝ) (hr : r ≠ 0) :
    (∀ α β : ℝ, phaseBudget t r α = phaseBudget t r β →
      phaseBudget t r (α+δ) = phaseBudget t r (β+δ) →
      ∃ n : ℤ, α = β + (n:ℝ)*(π/2)) ↔ sin (4*δ) ≠ 0 := by
  constructor
  · intro h hd
    obtain ⟨a,b,c⟩ := blind_pair t r δ hd
    exact c (h _ _ a b)
  · exact fun hd α β a b => (paired_budget t r α β δ hr hd).mp ⟨a,b⟩

#print axioms phase_reflect
#print axioms blind_pair
#print axioms pair_complete_iff
def phaseDistanceSq (α β : ℝ) := 4*sin (2*(α-β))^2

def pairDistanceSq (α β δ : ℝ) :=
  (cos (4*α)-cos (4*β))^2 + (cos (4*(α+δ))-cos (4*(β+δ)))^2

theorem pair_distance (α β δ : ℝ) :
    pairDistanceSq α β δ =
      phaseDistanceSq α β * (1-cos (4*δ)*cos (4*(α+β+δ))) := by
  have aux (x y : ℝ) :
      sin x^2 + sin y^2 = 1 - cos (x-y)*cos (x+y) := by
    rw [cos_sub,cos_add]
    linear_combination (cos y^2)*(sin_sq_add_cos_sq x) +
      (1-sin x^2)*(sin_sq_add_cos_sq y)
  have h := aux (2*(α+β+2*δ)) (2*(α+β))
  rw [show 2*(α+β+2*δ)-2*(α+β) = 4*δ by ring,
    show 2*(α+β+2*δ)+2*(α+β) = 4*(α+β+δ) by ring] at h
  unfold pairDistanceSq phaseDistanceSq
  rw [← h, cos_sub_cos, cos_sub_cos,
    show (4*α+4*β)/2 = 2*(α+β) by ring,
    show (4*α-4*β)/2 = 2*(α-β) by ring,
    show (4*(α+δ)+4*(β+δ))/2 = 2*(α+β+2*δ) by ring,
    show (4*(α+δ)-4*(β+δ))/2 = 2*(α-β) by ring]
  ring

theorem pair_sensitivity (α β δ : ℝ) :
    phaseDistanceSq α β * (1-|cos (4*δ)|) ≤ pairDistanceSq α β δ ∧
    pairDistanceSq α β δ ≤ phaseDistanceSq α β * (1+|cos (4*δ)|) := by
  have ha := abs_le.mp (show |cos (4*δ)*cos (4*(α+β+δ))| ≤ |cos (4*δ)| by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  have hp : 0 ≤ phaseDistanceSq α β := by unfold phaseDistanceSq; positivity
  rw [pair_distance]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hp,
    mul_le_mul_of_nonneg_left (by linarith) hp⟩

#print axioms pair_distance
#print axioms pair_sensitivity
theorem attain_pair (δ u : ℝ) :
    ∃ α β : ℝ, phaseDistanceSq α β = 4 ∧
      pairDistanceSq α β δ = 4*(1-cos (4*δ)*cos u) := by
  let α := u/8 - δ/2 + π/8
  let β := u/8 - δ/2 - π/8
  have he : phaseDistanceSq α β = 4 := by
    rw [phaseDistanceSq, show 2*(α-β) = π/2 by unfold α β; ring, sin_pi_div_two]
    norm_num
  exact ⟨α,β,he,by rw [pair_distance, he,
    show 4*(α+β+δ) = u by unfold α β; ring]⟩

theorem optimal_pair_bounds (δ : ℝ) :
    (∃ α β : ℝ, phaseDistanceSq α β = 4 ∧
      pairDistanceSq α β δ = 4*(1-|cos (4*δ)|)) ∧
    (∃ α β : ℝ, phaseDistanceSq α β = 4 ∧
      pairDistanceSq α β δ = 4*(1+|cos (4*δ)|)) := by
  have a := attain_pair δ 0
  have b := attain_pair δ π
  simp only [cos_zero, mul_one] at a
  simp only [cos_pi,mul_neg_one,sub_neg_eq_add] at b
  rcases le_total 0 (cos (4*δ)) with h|h
  · rw [abs_of_nonneg h]
    exact ⟨a,b⟩
  · rw [abs_of_nonpos h,sub_neg_eq_add,← sub_eq_add_neg]
    exact ⟨b,a⟩

theorem pair_isometry (δ : ℝ) :
    (∀ α β, pairDistanceSq α β δ = phaseDistanceSq α β) ↔ cos (4*δ) = 0 := by
  constructor
  · intro h
    obtain ⟨α,β,hp,he⟩ := attain_pair δ 0
    rw [cos_zero,mul_one,h,hp] at he
    linarith
  · intro h α β
    simp [pair_distance,h]

theorem eighth_isometry (α β : ℝ) :
    pairDistanceSq α β (π/8) = phaseDistanceSq α β :=
  (pair_isometry _).mpr (by rw [show 4*(π/8) = π/2 by ring,cos_pi_div_two]) α β

#print axioms attain_pair
#print axioms optimal_pair_bounds
#print axioms pair_isometry
#print axioms eighth_isometry
theorem sum_control (s t : ℝ) (hs : 1 ≤ s) (hu : s ≤ 2)
    (ht : 1 ≤ t) (hv : t ≤ s) :
    2*((s^2-1)^2-(t^2-1)^2) ≤ 16*((3*t-t^3)/2-(3*s-s^3)/2) := by
  have ha : 0 ≤ s^2+t^2-2 := by nlinarith
  have hb : (s+t)*(s^2+t^2-2) ≤ 4*(s^2+s*t+t^2-3) := by
    have h := mul_le_mul_of_nonneg_right (show s+t ≤ 4 by linarith) ha
    nlinarith [show 1 ≤ s*t by nlinarith]
  linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hv)]

theorem cost_control (q a b c d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hba : b ≤ a) (hdc : d ≤ c) (hac : a ≤ c)
    (he : a^2+b^2 = 1) (hf : c^2+d^2 = 1) :
    8*((a*b)^2-(c*d)^2) ≤ 16*(sortedCost q c d - sortedCost q a b) := by
  have ha := hb.trans hba
  have hc := hd.trans hdc
  have hdb : d ≤ b := by nlinarith [pow_le_pow_left₀ ha hac 2]
  have hp : c*d ≤ a*b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hba),
      mul_nonneg (sub_nonneg.mpr hdb) (sub_nonneg.mpr hdc)]
  have hv : c+d ≤ a+b := by nlinarith
  have h := sum_control (a+b) (c+d) (by nlinarith [mul_nonneg ha hb])
    (by nlinarith [sq_nonneg (a-b)]) (by nlinarith [mul_nonneg hc hd]) hv
  have eq (x y : ℝ) (h : x^2+y^2 = 1) :
      (x+y)^2-1 = 2*(x*y) ∧ (3*(x+y)-(x+y)^3)/2 = x^3+y^3 := by
    constructor
    · linarith
    · linear_combination -(3/2)*(x+y)*h
  rw [(eq a b he).1,(eq c d hf).1,(eq a b he).2,(eq c d hf).2] at h
  unfold sortedCost
  have h1 := le_max_left (c^3) (c^3+d^3-q)
  have h2 := le_max_right (c^3) (c^3+d^3-q)
  rcases le_total (a^3) (a^3+b^3-q) with hl|hl
  · rw [max_eq_right hl]
    linarith
  · rw [max_eq_left hl]
    linarith [pow_le_pow_left₀ hd hdb 3]

#print axioms cost_control
def major (α : ℝ) := max |cos α| |sin α|
def minor (α : ℝ) := min |cos α| |sin α|

theorem major_minor (α : ℝ) :
    0 ≤ minor α ∧ minor α ≤ major α ∧ major α ^ 2 + minor α ^ 2 = 1 ∧
    cos (4*α) = 1-8*(major α * minor α)^2 := by
  have h : major α * minor α = |cos α| * |sin α| := by
    unfold major minor
    rcases le_total |cos α| |sin α| with h|h
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    rw [max_eq_left h,min_eq_right h]
  refine ⟨le_min (abs_nonneg _) (abs_nonneg _),min_le_max,
    (sorted_sq _ _).trans (cos_sq_add_sin_sq α),?_⟩
  rw [h,mul_pow,sq_abs,sq_abs,show 4*α = 2*(2*α) by ring,
    cos_two_mul,cos_two_mul,show sin α^2 = 1-cos α^2 by linarith [sin_sq_add_cos_sq α]]
  ring

theorem normalized_cost (t r α : ℝ) (hr : 0 < r) :
    phaseBudget t r α = (scaleFactor t r 0*r)^3 *
      sortedCost ((t/r)^3) (major α) (minor α) := by
  have hs : scaleFactor t (r*cos α) (r*sin α) = scaleFactor t r 0 := by
    unfold scaleFactor
    rw [add_assoc (1+t^2),mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
    simp
  let a := scaleFactor t r 0
  have hp : 0 ≤ (a*r)^3 := by unfold a scaleFactor; positivity
  unfold phaseBudget
  simp only [sorted_form,hs,abs_mul,abs_of_pos hr]
  rw [← mul_max_of_nonneg _ _ hr.le, ← mul_min_of_nonneg _ _ hr.le]
  change sortedCost ((a*t)^3) (a*(r*major α)) (a*(r*minor α)) = _
  unfold sortedCost
  rw [mul_max_of_nonneg _ _ hp, ← mul_assoc a r, ← mul_assoc a r]
  congr 1
  · ring
  · field_simp

#print axioms normalized_cost
theorem sorted_distance (q α β : ℝ) :
    |cos (4*α)-cos (4*β)| ≤ 16 * |sortedCost q (major α) (minor α) -
      sortedCost q (major β) (minor β)| := by
  have aux (u v : ℝ) (h : major u ≤ major v) :
      |cos (4*v)-cos (4*u)| ≤ 16 * |sortedCost q (major v) (minor v) -
        sortedCost q (major u) (minor u)| := by
    obtain ⟨a,b,c,d⟩ := major_minor u
    obtain ⟨e,f,g,i⟩ := major_minor v
    have p := cost_control q _ _ _ _ a e b f h c g
    have he : minor v ≤ minor u := by nlinarith [pow_le_pow_left₀ (a.trans b) h 2]
    have hp : major v * minor v ≤ major u * minor u := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b),
        mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr f)]
    have h2 := pow_le_pow_left₀ (mul_nonneg (e.trans f) e) hp 2
    rw [i,d,abs_of_nonneg (by linarith : 0 ≤ 1-8*(major v*minor v)^2 -
      (1-8*(major u*minor u)^2))]
    linarith [le_abs_self (sortedCost q (major v) (minor v) - sortedCost q (major u) (minor u))]
  rcases le_total (major β) (major α) with h|h
  · exact aux β α h
  · rw [abs_sub_comm,abs_sub_comm (sortedCost _ _ _)]
    exact aux α β h

theorem budget_inverse (t r α β : ℝ) (hr : 0 < r) :
    (scaleFactor t r 0*r)^3 * |cos (4*α)-cos (4*β)| ≤
      16*|phaseBudget t r α-phaseBudget t r β| := by
  have h : 0 ≤ (scaleFactor t r 0*r)^3 := by unfold scaleFactor; positivity
  rw [normalized_cost _ _ _ hr, normalized_cost _ _ _ hr, ← mul_sub, abs_mul, abs_of_nonneg h,
    mul_left_comm (16:ℝ)]
  exact mul_le_mul_of_nonneg_left (sorted_distance _ _ _) h

#print axioms budget_inverse
theorem noisy_coordinate (t r α β x ε : ℝ) (hr : 0 < r)
    (ha : |phaseBudget t r α - x| ≤ ε) (hb : |phaseBudget t r β - x| ≤ ε) :
    (scaleFactor t r 0*r)^6 * (cos (4*α)-cos (4*β))^2 ≤ (32*ε)^2 := by
  have h := budget_inverse t r α β hr
  have h1 : |phaseBudget t r α-phaseBudget t r β| ≤ 2*ε := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  have h2 := pow_le_pow_left₀ (by unfold scaleFactor; positivity)
    (show (scaleFactor t r 0*r)^3 * |cos (4*α)-cos (4*β)| ≤ 32*ε by linarith) 2
  rw [mul_pow,sq_abs,← pow_mul] at h2
  exact h2

theorem noisy_eighth_pair (t r α β x y ε : ℝ) (hr : 0 < r)
    (ha : |phaseBudget t r α - x| ≤ ε) (hb : |phaseBudget t r β - x| ≤ ε)
    (hc : |phaseBudget t r (α+π/8) - y| ≤ ε)
    (hd : |phaseBudget t r (β+π/8) - y| ≤ ε) :
    phaseDistanceSq α β ≤ 2048*ε^2/(scaleFactor t r 0*r)^6 := by
  rw [le_div_iff₀ (by unfold scaleFactor; positivity), mul_comm, ← eighth_isometry,
    pairDistanceSq, mul_add]
  linarith only [noisy_coordinate _ _ _ _ _ _ hr ha hb,
    noisy_coordinate _ _ _ _ _ _ hr hc hd]

#print axioms noisy_coordinate
#print axioms noisy_eighth_pair
theorem budget_range (t r α : ℝ) (ht : 0 ≤ t) (hr : 0 < r) :
    let ρ := scaleFactor t r 0*r
    ρ^3/3 ≤ phaseBudget t r α ∧ phaseBudget t r α ≤ ρ^3 := by
  intro ρ
  have hp : 0 ≤ ρ^3 := by unfold ρ scaleFactor; positivity
  obtain ⟨hb,hba,he,_⟩ := major_minor α
  have ha := hb.trans hba
  have h1 : major α ≤ 1 := by nlinarith [sq_nonneg (minor α)]
  have h2 : 2/3 ≤ major α := by nlinarith [pow_le_pow_left₀ hb hba 2]
  have h3 : 1/3 ≤ major α ^ 3 := by
    have hu : 1/2 ≤ major α ^ 2 := by nlinarith [pow_le_pow_left₀ hb hba 2]
    nlinarith [mul_le_mul hu h2 (by norm_num) (sq_nonneg _)]
  have h4 : major α ^ 3 ≤ major α ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (major α))]
  have h5 : minor α ^ 3 ≤ minor α ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (hba.trans h1) (sq_nonneg (minor α))]
  rw [normalized_cost _ _ _ hr]
  constructor
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (h3.trans (le_max_left _ _)) hp
  · apply mul_le_of_le_one_right hp
    unfold sortedCost
    rw [max_le_iff]
    have hq : 0 ≤ (t/r)^3 := by positivity
    constructor <;> linarith [sq_nonneg (minor α)]

theorem common_noise (t r : ℝ) (ht : 0 ≤ t) (hr : 0 < r) :
    let ρ := scaleFactor t r 0*r
    ∀ α, |phaseBudget t r α - 2*ρ^3/3| ≤ ρ^3/3 := by
  intro ρ α
  have h : ρ^3/3 ≤ phaseBudget t r α ∧ phaseBudget t r α ≤ ρ^3 :=
    budget_range t r α ht hr
  rw [abs_le]
  constructor <;> linarith

#print axioms budget_range
#print axioms common_noise
def recoveryBound (t r δ K : ℝ) : Prop :=
  ∀ α β x y ε : ℝ, 0 ≤ ε →
    |phaseBudget t r α - x| ≤ ε → |phaseBudget t r β - x| ≤ ε →
    |phaseBudget t r (α+δ) - y| ≤ ε → |phaseBudget t r (β+δ) - y| ≤ ε →
    phaseDistanceSq α β ≤ K * ε^2

theorem recovery_lower (t r δ K : ℝ) (ht : 0 ≤ t) (hr : 0 < r)
    (h : recoveryBound t r δ K) :
    36 ≤ K * (scaleFactor t r 0*r)^6 := by
  let ρ := scaleFactor t r 0*r
  have hp : 0 < ρ := by unfold ρ scaleFactor; positivity
  have hm (α : ℝ) : |phaseBudget t r α - 2*ρ^3/3| ≤ ρ^3/3 := common_noise t r ht hr α
  have hu := h (π/4) 0 _ _ (ρ^3/3) (by positivity) (hm _) (hm _) (hm _) (hm _)
  rw [phaseDistanceSq,show 2*(π/4-0) = π/2 by ring,sin_pi_div_two] at hu
  change 36 ≤ K * ρ^6
  linarith only [hu]

theorem recovery_upper (t r : ℝ) (hr : 0 < r) :
    recoveryBound t r (π/8) (2048/(scaleFactor t r 0*r)^6) := by
  intro α β x y ε _ ha hb hc hd
  rw [div_mul_eq_mul_div]
  exact noisy_eighth_pair t r α β x y ε hr ha hb hc hd

#print axioms recovery_lower
#print axioms recovery_upper
theorem diagonal_minimum (t r α : ℝ) (hr : 0 < r) :
    phaseBudget t r (π/4) ≤ phaseBudget t r α := by
  obtain ⟨hb,hba,he,_⟩ := major_minor α
  obtain ⟨hd,hdc,hf,_⟩ := major_minor (π/4)
  have h : minor (π/4) = major (π/4) := by
    simp [minor,major,cos_pi_div_four,sin_pi_div_four]
  have hu : major (π/4) ≤ major α := by
    nlinarith [pow_le_pow_left₀ hb hba 2]
  rw [normalized_cost _ _ _ hr,normalized_cost _ _ _ hr]
  apply mul_le_mul_of_nonneg_left _ (by unfold scaleFactor; positivity)
  rcases hu.eq_or_lt with hu|hu
  · exact ((sorted_equal _ _ _ _ _ hd hb hdc hba (hf.trans he.symm)).mpr
      ⟨hu,by rw [hu] at hf; nlinarith⟩).le
  · exact (sorted_increases _ _ _ _ _ hd hb hdc hu (hf.trans he.symm)).le

theorem axis_maximum (t r : ℝ) (ht : 0 ≤ t) (hr : 0 < r) :
    phaseBudget t r 0 = (scaleFactor t r 0*r)^3 := by
  have hq : 0 ≤ (t/r)^3 := by positivity
  rw [normalized_cost _ _ _ hr]
  simp [major,minor,sortedCost,
    max_eq_left (show 1-(t/r)^3 ≤ 1 by linarith)]

def spread (t r : ℝ) := phaseBudget t r 0 - phaseBudget t r (π/4)

theorem common_noise_iff (t r ε : ℝ) (ht : 0 ≤ t) (hr : 0 < r) :
    (∃ x : ℝ, ∀ α, |phaseBudget t r α - x| ≤ ε) ↔ spread t r / 2 ≤ ε := by
  unfold spread
  constructor
  · rintro ⟨x,h⟩
    linarith [(abs_le.mp (h 0)).2,(abs_le.mp (h (π/4))).1]
  · intro h
    refine ⟨(phaseBudget t r 0 + phaseBudget t r (π/4))/2, fun α => ?_⟩
    have ha := (budget_range t r α ht hr).2
    rw [← axis_maximum t r ht hr] at ha
    rw [abs_le]
    constructor <;> linarith [diagonal_minimum t r α hr]

#print axioms diagonal_minimum
#print axioms axis_maximum
#print axioms common_noise_iff
theorem spread_formula (t r : ℝ) (ht : 0 ≤ t) (hr : 0 < r) :
    spread t r = (scaleFactor t r 0*r)^3 *
      (1 - max (√2/4) (√2/2-(t/r)^3)) := by
  have hc : (√2/2)^3 = √2/4 := by
    rw [div_pow, pow_succ, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [spread,axis_maximum t r ht hr,normalized_cost t r _ hr]
  have h : 0 ≤ √2/2 := by positivity
  simp only [major,minor,cos_pi_div_four,sin_pi_div_four,abs_of_nonneg h,max_self,min_self,
    sortedCost,hc,show √2/4+√2/4 = √2/2 by ring]
  ring

theorem recovery_spread_lower (t r δ K : ℝ) (ht : 0 ≤ t) (hr : 0 < r)
    (h : recoveryBound t r δ K) : 16 ≤ K * (spread t r)^2 := by
  obtain ⟨x,hx⟩ := (common_noise_iff t r (spread t r/2) ht hr).mpr le_rfl
  have hp := (abs_nonneg _).trans (hx 0)
  have hu := h (π/4) 0 x x _ hp (hx _) (hx _) (hx _) (hx _)
  rw [phaseDistanceSq,show 2*(π/4-0) = π/2 by ring,sin_pi_div_two] at hu
  linarith only [hu]

#print axioms spread_formula
#print axioms recovery_spread_lower
#print axioms axis_lower
#print axioms sharp_turn
#print axioms arc_rigid
#print axioms diagonal_ok
end
end NativeWords
