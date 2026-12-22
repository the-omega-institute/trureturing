/- GID: D5/S3/Geometry/Metric/SmarandacheSkewSphereLocus
   generality: G
   mirror-B: D5/B/S3/Geometry/Metric/SmarandacheSkewSphereLocus
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exact skew-line locus for Smarandache Open Problem 9.2 in any real three-dimensional inner-product space. -/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Metric

namespace SmarandacheSkewSphereLocus

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The internal ratio point with first distance equal to k times the second. -/
def ratioPoint (k : ℝ) (p q : E) : E :=
  p + (k / (1 + k)) • (q - p)

/-- Three displacements are independent exactly when the line through the anchor
in direction u and the axis through the origin in direction e share no plane. -/
def Skew (e a u : E) : Prop :=
  ∀ x y z : ℝ, x • e + y • a + z • u = 0 → x = 0 ∧ y = 0 ∧ z = 0

private theorem Skew.direction_ne {e a u : E} (h : Skew e a u) : u ≠ 0 := by
  intro hzero
  exact one_ne_zero (h 0 0 1 (by simp [hzero])).2.2

private theorem Skew.offAxis {e a u : E} (h : Skew e a u) (s : ℝ) :
    ¬ ∃ t : ℝ, a + s • u = t • e := by
  rintro ⟨t, ht⟩
  have hrel : (-t) • e + (1 : ℝ) • a + s • u = 0 := by
    rw [neg_smul, one_smul]
    rw [neg_add_eq_sub, sub_add_eq_add_sub, ht, sub_self]
  exact one_ne_zero (h (-t) 1 s hrel).2.1

omit [InnerProductSpace ℝ E] in
private theorem same_dist_iff_sq {a b c : E} :
    dist a c = dist b c ↔ ‖a - c‖ ^ 2 = ‖b - c‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm]
  constructor
  · intro h
    rw [h]
  · intro h
    nlinarith [norm_nonneg (a-c), norm_nonneg (b-c)]

private theorem norm_add_sq (a u : E) (t : ℝ) :
    ‖a + t • u‖ ^ 2 = ‖a‖ ^ 2 + 2 * t * ⟪a, u⟫ + t^2 * ‖u‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u a]
  ring

private theorem ratio_on_line (k : ℝ) (hk : 0 < k) (a u : E) (s t : ℝ) :
    ratioPoint k (a+s•u) (a+t•u) = a + ((s+k*t)/(1+k)) • u := by
  unfold ratioPoint
  have h : (a + t • u) - (a + s • u) = (t-s) • u := by module
  rw [h, smul_smul, add_assoc, ← add_smul]
  congr 2
  field_simp [show 1+k ≠ 0 by linarith]
  ring

/-- A line parameter at a sphere through a is either zero or the second root. -/
private theorem second_root_iff {a u c : E} {t : ℝ} (ht : t ≠ 0) (hu : u ≠ 0) :
    dist (a + t • u) c = dist a c ↔ t = -2 * ⟪a-c,u⟫ / ‖u‖^2 := by
  rw [same_dist_iff_sq, show a + t • u - c = (a-c) + t • u by abel, norm_add_sq]
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  rw [eq_div_iff hn, ← sub_eq_zero]
  constructor
  · intro h
    have h' : t * (t * ‖u‖^2 - (-2 * ⟪a-c,u⟫)) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left ht)
  · intro h
    linear_combination t * h

private theorem pair_of_roots {e a u : E} {l m k : ℝ}
    (hl : l = -(k*m)) (hk : 0 < k) (hu : u ≠ 0) :
    let s := -2 * ⟪a-l•e,u⟫ / ‖u‖^2
    let t := -2 * ⟪a-m•e,u⟫ / ‖u‖^2
    (s+k*t)/(1+k) = -2 * ⟪a,u⟫ / ‖u‖^2 := by
  dsimp
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hl]
  field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hu), show 1+k ≠ 0 by linarith]
  ring

private theorem reflection_sq (a u : E) (hu : u ≠ 0) :
    ‖a + (-2 * ⟪a,u⟫ / ‖u‖^2) • u‖^2 = ‖a‖^2 := by
  rw [norm_add_sq]
  field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)]
  ring

private theorem axis_height {e a b : E} {l m : ℝ} (hlm : l ≠ m)
    (hl : dist a (l • e) = dist b (l • e))
    (hm : dist a (m • e) = dist b (m • e)) :
    ‖a‖ = ‖b‖ ∧ ⟪a,e⟫ = ⟪b,e⟫ := by
  simp only [same_dist_iff_sq, sub_eq_add_neg, ← neg_smul, norm_add_sq] at hl hm
  have hh : (m-l)*(⟪a,e⟫ - ⟪b,e⟫) = 0 := by
    linear_combination (hl-hm)/2
  have hi : ⟪a,e⟫ = ⟪b,e⟫ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hlm.symm))
  rw [hi] at hl
  exact ⟨by nlinarith [norm_nonneg a, norm_nonneg b], hi⟩

private theorem same_sphere {e a b : E} (l : ℝ)
    (hn : ‖a‖ = ‖b‖) (hh : ⟪a,e⟫ = ⟪b,e⟫) :
    dist a (l • e) = dist b (l • e) := by
  simp [same_dist_iff_sq, sub_eq_add_neg, ← neg_smul, norm_add_sq, hn, hh]

/-- The strict line construction in coordinates translated by the ratio center.
The input anchor b lies on both prescribed spheres. -/
private def CenteredLocus (e b : E) (l m k : ℝ) (x : E) : Prop :=
  ∃ a u : E, ∃ s t : ℝ,
    Skew e a u ∧ s ≠ 0 ∧ t ≠ 0 ∧ s ≠ t ∧
    dist a (l • e) = dist b (l • e) ∧ dist a (m • e) = dist b (m • e) ∧
    dist (a + s • u) (l • e) = dist b (l • e) ∧
    dist (a + t • u) (m • e) = dist b (m • e) ∧
    x = ratioPoint k (a + s • u) (a + t • u)

private theorem centered_forward {e b x : E} {l m k : ℝ}
    (hl : l = -(k*m)) (hlm : l ≠ m) (hk : 0 < k) :
    CenteredLocus e b l m k x → ‖x‖ = ‖b‖ ∧ (¬ ∃ z : ℝ, x = z • e) := by
  rintro ⟨a,u,s,t,hsk,hs,ht,_,hal,ham,hsl,htm,rfl⟩
  have hu := hsk.direction_ne
  have hroots := pair_of_roots (e := e) (a := a) hl hk hu
  have hl' := (second_root_iff hs hu).mp (hsl.trans hal.symm)
  have hm' := (second_root_iff ht hu).mp (htm.trans ham.symm)
  rw [ratio_on_line k hk, hl', hm', hroots]
  refine ⟨?_, hsk.offAxis _⟩
  have ha := reflection_sq a u hu
  rw [(axis_height hlm hal ham).1] at ha
  nlinarith [norm_nonneg b, norm_nonneg (a + (-2 * ⟪a,u⟫ / ‖u‖^2) • u)]

/-- The two second roots are distinct when the direction has an axial component. -/
private theorem centered_witness {e b x a u : E} {l m k s : ℝ}
    (hl : l = -(k*m)) (hlm : l ≠ m) (hk : 0 < k)
    (hsk : Skew e a u) (hn : ‖a‖ = ‖b‖) (hh : ⟪a,e⟫ = ⟪b,e⟫)
    (he : ⟪e,u⟫ ≠ 0) (hl' : ⟪a-l•e,u⟫ ≠ 0) (hm' : ⟪a-m•e,u⟫ ≠ 0)
    (hx : x = a + s • u) (hs : s * ‖u‖^2 = -2 * ⟪a,u⟫) :
    CenteredLocus e b l m k x := by
  let t₁ := -2 * ⟪a-l•e,u⟫ / ‖u‖^2
  let t₂ := -2 * ⟪a-m•e,u⟫ / ‖u‖^2
  have hu := hsk.direction_ne
  have hq := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have h₁ : t₁ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hl') hq
  have h₂ : t₂ ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hm') hq
  have h₁₂ : t₁ ≠ t₂ := by
    intro ht
    have ht' : -2 * ⟪a-l•e,u⟫ = -2 * ⟪a-m•e,u⟫ :=
      (div_left_inj' hq).mp ht
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at ht'
    have hd : (l-m) * ⟪e,u⟫ = 0 := by linear_combination ht'/2
    exact he ((mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hlm))
  have hal := same_sphere l hn hh
  have ham := same_sphere m hn hh
  refine ⟨a,u,t₁,t₂,hsk,h₁,h₂,h₁₂,hal,ham,?_,?_,?_⟩
  · exact ((second_root_iff h₁ hu).mpr rfl).trans hal
  · exact ((second_root_iff h₂ hu).mpr rfl).trans ham
  · rw [ratio_on_line k hk, pair_of_roots hl hk hu, ← (eq_div_iff hq).mpr hs]
    exact hx

private theorem ortho_unit [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3) (e x : E) :
    ∃ w : E, ‖w‖ = 1 ∧ ⟪e,w⟫ = 0 ∧ ⟪x,w⟫ = 0 := by
  let K : Submodule ℝ E := Submodule.span ℝ (Set.range ![e,x])
  have hne : K ≠ ⊤ := by
    intro ht
    have hK := finrank_le_of_span_eq_top (v := ![e,x]) ht
    simp [hE] at hK
  have hwne : Kᗮ ≠ ⊥ := fun h => hne (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨v,hv,hvz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hwne
  have he : e ∈ K := Submodule.subset_span (Set.mem_range_self (0 : Fin 2))
  have hx : x ∈ K := Submodule.subset_span (Set.mem_range_self (1 : Fin 2))
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hvz
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hvz))]
    exact inv_mul_cancel₀ hnorm
  · rw [real_inner_smul_right, (Submodule.mem_orthogonal K v).mp hv e he, mul_zero]
  · rw [real_inner_smul_right, (Submodule.mem_orthogonal K v).mp hv x hx, mul_zero]

private theorem unit_projection {e : E} (he : ‖e‖ = 1) (x : E) :
    let p := x - ⟪x,e⟫ • e
    ⟪p,e⟫ = 0 ∧ ‖p‖^2 = ‖x‖^2 - ⟪x,e⟫^2 := by
  dsimp
  constructor
  · simp [inner_sub_left, real_inner_smul_left, he]
  · rw [sub_eq_add_neg, ← neg_smul, norm_add_sq, he]
    ring

private theorem skew_of_plane {e x w a : E} {h q r : ℝ}
    (he : ‖e‖ = 1) (hx : ¬ ∃ z : ℝ, x = z • e)
    (hw : ‖w‖ = 1) (hew : ⟪e,w⟫ = 0) (hxw : ⟪x,w⟫ = 0) (hr : r ≠ 0)
    (ha : a = h • e + q • x + r • w) :
    Skew e a (x-a) := by
  intro α β γ hrel
  have ha_w : ⟪a,w⟫ = r := by
    simp [ha, inner_add_left, real_inner_smul_left, hew, hxw, hw]
  have h := congrArg (fun p : E => ⟪p,w⟫) hrel
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, ha_w, hew, hxw,
    inner_zero_left] at h
  have hbγ : β = γ := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (β-γ)*r = 0 by linear_combination h)).resolve_right hr)
  subst β
  have hh : α • e + γ • x = 0 := by
    convert hrel using 1
    module
  have hg : γ = 0 := by
    by_contra hz
    apply hx
    refine ⟨-α / γ, ?_⟩
    have hh' := congrArg (fun p : E => γ⁻¹ • p) hh
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hz, one_smul, smul_zero] at hh'
    calc
      x = -(γ⁻¹ * α) • e := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hh'
      _ = (-α / γ) • e := by congr 1; ring
  subst γ
  simp only [zero_smul, add_zero] at hh
  exact ⟨(smul_eq_zero.mp hh).resolve_right (by intro hz; simp [hz] at he), rfl, rfl⟩

private theorem skew_circle_dir {e x w : E} {q : ℝ}
    (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (hew : ⟪e,w⟫ = 0) (hxw : ⟪x,w⟫ = 0)
    (hx : ¬ ∃ z : ℝ, x = z • e) :
    Skew e x (e + q • (x-⟪x,e⟫•e) + w) := by
  intro α β γ hrel
  have h := congrArg (fun p : E => ⟪p,w⟫) hrel
  have hg : γ = 0 := by
    simpa [inner_add_left, inner_sub_left, real_inner_smul_left, hew, hxw, hw] using h
  subst γ
  rw [zero_smul, add_zero] at hrel
  have hb : β = 0 := by
    by_contra hz
    apply hx
    refine ⟨-α / β, ?_⟩
    have hh := congrArg (fun p : E => β⁻¹ • p) hrel
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hz, one_smul, smul_zero] at hh
    rw [neg_div, div_eq_mul_inv, mul_comm, neg_smul]
    exact eq_neg_of_add_eq_zero_right hh
  subst β
  simp only [zero_smul, add_zero] at hrel
  exact ⟨(smul_eq_zero.mp hrel).resolve_right (by intro hz; simp [hz] at he), rfl, rfl⟩

private theorem centered_reverse_on_circle [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3)
    {e b x : E} {l m k : ℝ} (hl : l = -(k*m)) (hlm : l ≠ m) (hm : 0 < m) (hk : 0 < k)
    (he : ‖e‖ = 1) (hn : ‖x‖ = ‖b‖) (hh : ⟪x,e⟫ = ⟪b,e⟫)
    (hx : ¬ ∃ z : ℝ, x = z • e) :
    CenteredLocus e b l m k x := by
  obtain ⟨w,hw,hew,hxw⟩ := ortho_unit hE e x
  let p := x - ⟪x,e⟫ • e
  have hf := unit_projection he x
  have hpe : ⟪p,e⟫ = 0 := hf.1
  have hpn : p ≠ 0 := fun h => hx ⟨⟪x,e⟫, sub_eq_zero.mp h⟩
  have hpq : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hpn)
  have hep : ⟪e,p⟫ = 0 := (real_inner_comm _ _).trans hpe
  have hxp : ⟪x,p⟫ = ‖p‖^2 := by
    conv_lhs => rw [show x = p + ⟪x,e⟫ • e by dsimp [p]; abel]
    simp [inner_add_left, real_inner_smul_left, hep]
  let q := -⟪x,e⟫ / ‖p‖^2
  let u := e + q • p + w
  have hxu : ⟪x,u⟫ = 0 := by
    simp only [u, inner_add_right, real_inner_smul_right, hxp, hxw, add_zero]
    dsimp [q]
    field_simp [hpq]
    ring
  have heu : ⟪e,u⟫ = 1 := by
    simp [u, inner_add_right, real_inner_smul_right, hep, hew, he]
  have hsk : Skew e x u := skew_circle_dir he hw hew hxw hx
  refine centered_witness hl hlm hk hsk hn hh (by simp [heu]) ?_ ?_
    (s := 0) (by simp) (by simp [hxu])
  · rw [inner_sub_left, real_inner_smul_left, hxu, heu, hl]
    exact by simpa using mul_ne_zero (ne_of_gt hk) (ne_of_gt hm)
  · rw [inner_sub_left, real_inner_smul_left, hxu, heu]
    simpa using ne_of_gt hm


private theorem select_untangent {d a b c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    ∃ q : ℝ, (q = 0 ∨ q = d ∨ q = -d) ∧ a + q*c ≠ 0 ∧ b + q*c ≠ 0 := by
  have hdc := mul_pos hd hc
  by_contra! h
  have hzero := h 0 (Or.inl rfl)
  have hplus := h d (Or.inr (Or.inl rfl))
  have hminus := h (-d) (Or.inr (Or.inr rfl))
  by_cases ha : a = 0
  · have hap : a+d*c ≠ 0 := by linarith
    have ham : a+(-d)*c ≠ 0 := by linarith
    have hbp := hplus hap
    have hbm := hminus ham
    linarith
  · have hb : b = 0 := by simpa using hzero (by simpa using ha)
    have hbp : b+d*c ≠ 0 := by linarith
    have hbm : b+(-d)*c ≠ 0 := by linarith
    have hap : a+d*c = 0 := by by_contra hz; exact hbp (hplus hz)
    have ham : a+(-d)*c = 0 := by by_contra hz; exact hbm (hminus hz)
    linarith

private theorem centered_reverse_off_circle [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 3)
    {e b x : E} {l m k : ℝ} (hl : l = -(k*m)) (hlm : l ≠ m) (hk : 0 < k)
    (he : ‖e‖ = 1) (hn : ‖x‖ = ‖b‖) (hh : ⟪x,e⟫ ≠ ⟪b,e⟫)
    (hb : ¬ ∃ z : ℝ, b = z • e) (hx : ¬ ∃ z : ℝ, x = z • e) :
    CenteredLocus e b l m k x := by
  obtain ⟨w,hw,hew,hxw⟩ := ortho_unit hE e x
  let p := x - ⟪x,e⟫ • e
  let h := ⟪b,e⟫
  let r := ‖b - h • e‖
  have hr : 0 < r := norm_pos_iff.mpr (fun hz => hb ⟨h, sub_eq_zero.mp hz⟩)
  have hp : 0 < ‖p‖ := norm_pos_iff.mpr (fun hz => hx ⟨⟪x,e⟫, sub_eq_zero.mp hz⟩)
  have hpe : ⟪p,e⟫ = 0 := (unit_projection he x).1
  have hpw : ⟪p,w⟫ = 0 := by simp [p, inner_sub_left, real_inner_smul_left, hew, hxw]
  have hxp : ⟪p,x⟫ = ‖p‖^2 := by
    calc
      ⟪p,x⟫ = ⟪p,p + ⟪x,e⟫ • e⟫ := by
        congr 1
        dsimp [p]
        abel
      _ = _ := by simp [inner_add_right, real_inner_smul_right, hpe]
  have hbq : ‖b‖ ^ 2 = h^2 + r^2 := by
    have hbq' := (unit_projection he b).2
    dsimp [h, r]
    linarith only [hbq']
  let d := r / (2 * ‖p‖)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨q,hq,hlq,hmq⟩ := select_untangent
    (a := h*⟪e,x⟫ - ‖b‖^2 - l*(⟪e,x⟫-h))
    (b := h*⟪e,x⟫ - ‖b‖^2 - m*(⟪e,x⟫-h)) hd (sq_pos_of_pos hp)
  have hsmall : 0 < r^2 - q^2 * ‖p‖^2 := by
    have hhalf : d * ‖p‖ = r/2 := by dsimp [d]; field_simp [ne_of_gt hp]
    have hdq : d^2 * ‖p‖^2 = (r/2)^2 := by
      rw [← mul_pow, hhalf]
    rcases hq with rfl | rfl | rfl
    · simpa using sq_pos_of_pos hr
    · rw [hdq]; nlinarith [sq_pos_of_pos hr]
    · rw [neg_sq, hdq]; nlinarith [sq_pos_of_pos hr]
  let v := Real.sqrt (r^2-q^2*‖p‖^2)
  let a := h • e + q • p + v • w
  have hv : 0 < v := Real.sqrt_pos.mpr hsmall
  have hva : v^2 = r^2-q^2*‖p‖^2 := Real.sq_sqrt hsmall.le
  have hae : ⟪a,e⟫ = h := by
    have hwe := (real_inner_comm e w).trans hew
    simp [a, inner_add_left, real_inner_smul_left, he, hpe, hwe]
  have hax : ⟪a,x⟫ = h*⟪e,x⟫ + q*‖p‖^2 := by
    have hwx := (real_inner_comm x w).trans hxw
    simp [a, inner_add_left, real_inner_smul_left, hxp, hwx]
  have ha2 : ‖a‖^2 = ‖b‖^2 := by
    have hep := (real_inner_comm p e).trans hpe
    simp only [a, norm_add_sq, inner_add_left, real_inner_smul_left, hew, hpw, hep,
      mul_zero, add_zero, norm_smul, Real.norm_eq_abs, he, hw, one_pow, mul_one, sq_abs]
    linarith only [hva, hbq]
  have han : ‖a‖ = ‖b‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
  let u := x-a
  have hes : ⟪e,u⟫ = ⟪e,x⟫-h := by
    rw [show u = x-a by rfl, inner_sub_right, real_inner_comm a e, hae]
  have hne : ⟪e,u⟫ ≠ 0 := by
    rw [hes, real_inner_comm x e]
    exact sub_ne_zero.mpr hh
  have hsk : Skew e a u := by
    apply skew_of_plane he hx hw hew hxw (ne_of_gt hv) (h := h-q*⟪x,e⟫) (q := q)
    dsimp [a,p]
    module
  have hdots (t : ℝ) :
      ⟪a-t•e,u⟫ = h*⟪e,x⟫ - ‖b‖^2 - t*(⟪e,x⟫-h) + q*‖p‖^2 := by
    rw [inner_sub_left, real_inner_smul_left, hes, show u = x-a by rfl, inner_sub_right,
      hax, real_inner_self_eq_norm_sq, ha2]
    ring
  refine centered_witness hl hlm hk hsk han hae hne ?_ ?_ (s := 1) ?_ ?_
  · rwa [hdots]
  · rwa [hdots]
  · simp [u]
  · have hx' : x = a + (1:ℝ) • u := by simp [u]
    have hs := norm_add_sq a u (1 : ℝ)
    change ‖a + (1:ℝ) • u‖ ^ 2 = _ at hs
    rw [← hx', hn, ha2] at hs
    linarith only [hs]

private theorem centered_locus_iff [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3)
    {e b : E} {l m k : ℝ} (hl : l = -(k*m)) (hm : 0 < m) (hk : 0 < k)
    (he : ‖e‖ = 1) (hb : ¬ ∃ z : ℝ, b = z • e) (x : E) :
    CenteredLocus e b l m k x ↔ ‖x‖ = ‖b‖ ∧ (¬ ∃ z : ℝ, x = z • e) := by
  have hlm : l ≠ m := ne_of_lt (by rw [hl]; linarith [mul_pos hk hm])
  refine ⟨centered_forward hl hlm hk, ?_⟩
  rintro ⟨hn,hx⟩
  by_cases hh : ⟪x,e⟫ = ⟪b,e⟫
  · exact centered_reverse_on_circle hE hl hlm hm hk he hn hh hx
  · exact centered_reverse_off_circle hE hl hlm hk he hn hh hb hx

/-- The oriented unit vector from the first sphere center to the second. -/
def axisUnit (c₁ c₂ : E) : E := ‖c₂ - c₁‖⁻¹ • (c₂ - c₁)

private theorem axisUnit_norm {c₁ c₂ : E} (hc : c₁ ≠ c₂) : ‖axisUnit c₁ c₂‖ = 1 := by
  have hd : 0 < ‖c₂-c₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc.symm)
  rw [axisUnit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd),
    inv_mul_cancel₀ hd.ne']

private theorem ratio_shift (k : ℝ) (p q o : E) :
    ratioPoint k p q - o = ratioPoint k (p-o) (q-o) := by
  unfold ratioPoint
  rw [show q - o - (p - o) = q-p by abel]
  abel

private theorem translated_skew {e a u : E} {d f : ℝ} (hd : d ≠ 0) :
    Skew (d • e) (a + f • e) u ↔ Skew e a u := by
  constructor
  · intro hs x y z h
    have hrel : ((x-y*f)/d) • (d • e) + y • (a+f•e) + z • u = 0 := by
      rw [smul_smul, div_mul_cancel₀ _ hd, smul_add, smul_smul, sub_smul]
      calc
        x • e - (y*f) • e + (y • a + (y*f) • e) + z • u =
          x • e + y • a + z • u := by abel
        _ = 0 := h
    obtain ⟨h₁,h₂,h₃⟩ := hs _ _ _ hrel
    subst y
    simpa [hd] using And.intro h₁ h₃
  · intro hs x y z h
    have hrel : (x*d+y*f) • e + y • a + z • u = 0 := by
      rw [smul_smul, smul_add, smul_smul] at h
      rw [add_smul]
      calc
        (x*d) • e + (y*f) • e + y • a + z • u =
          (x*d) • e + (y • a + (y*f) • e) + z • u := by abel
        _ = 0 := h
    obtain ⟨h₁,h₂,h₃⟩ := hs _ _ _ hrel
    subst y
    simpa [hd] using And.intro h₁ h₃

/-- A point constructed using a line skew to the axis and distinct second
intersections on the two surfaces. -/
def InLocus (c₁ c₂ : E) (r₁ r₂ k : ℝ) (x : E) : Prop :=
  ∃ a u : E, ∃ s t : ℝ,
    Skew (c₂-c₁) (a-c₁) u ∧ s ≠ 0 ∧ t ≠ 0 ∧ s ≠ t ∧
    a ∈ sphere c₁ r₁ ∧ a ∈ sphere c₂ r₂ ∧
    a+s•u ∈ sphere c₁ r₁ ∧ a+t•u ∈ sphere c₂ r₂ ∧
    x = ratioPoint k (a+s•u) (a+t•u)

private theorem centered_iff {c₁ c₂ b x : E} {r₁ r₂ k d l m : ℝ} {e : E}
    (hd : d ≠ 0) (hdir : c₂-c₁ = d • e)
    (hb₁ : b ∈ sphere c₁ r₁) (hb₂ : b ∈ sphere c₂ r₂)
    (hl : c₁-ratioPoint k c₁ c₂ = l • e) (hm : c₂-ratioPoint k c₁ c₂ = m • e) :
    InLocus c₁ c₂ r₁ r₂ k x ↔
      CenteredLocus e (b-ratioPoint k c₁ c₂) l m k (x-ratioPoint k c₁ c₂) := by
  let o := ratioPoint k c₁ c₂
  have hdist₁ (p : E) : dist (p-o) (l • e) = dist p c₁ := by
    rw [← hl, dist_eq_norm, dist_eq_norm, show p-o-(c₁-o) = p-c₁ by abel]
  have hdist₂ (p : E) : dist (p-o) (m • e) = dist p c₂ := by
    rw [← hm, dist_eq_norm, dist_eq_norm, show p-o-(c₂-o) = p-c₂ by abel]
  have hline (a u : E) (t : ℝ) : (a-o)+t•u = (a+t•u)-o := by abel
  have hskew (a u : E) : Skew (c₂-c₁) (a-c₁) u ↔ Skew e (a-o) u := by
    rw [hdir, show a-c₁ = (a-o)+(-l)•e by rw [neg_smul, ← hl]; abel]
    exact translated_skew hd
  have hratio (a u : E) (s t : ℝ) :
      x-o = ratioPoint k ((a-o)+s•u) ((a-o)+t•u) ↔
        x = ratioPoint k (a+s•u) (a+t•u) := by
    rw [hline, hline, ← ratio_shift]
    exact sub_left_inj
  have hr₁ : dist b c₁ = r₁ := hb₁
  have hr₂ : dist b c₂ = r₂ := hb₂
  have hform (a u : E) (s t : ℝ) :
      (Skew (c₂-c₁) (a-c₁) u ∧ s ≠ 0 ∧ t ≠ 0 ∧ s ≠ t ∧
        a ∈ sphere c₁ r₁ ∧ a ∈ sphere c₂ r₂ ∧
        a+s•u ∈ sphere c₁ r₁ ∧ a+t•u ∈ sphere c₂ r₂ ∧
        x = ratioPoint k (a+s•u) (a+t•u)) ↔
      (Skew e (a-o) u ∧ s ≠ 0 ∧ t ≠ 0 ∧ s ≠ t ∧
        dist (a-o) (l•e) = dist (b-o) (l•e) ∧
        dist (a-o) (m•e) = dist (b-o) (m•e) ∧
        dist ((a-o)+s•u) (l•e) = dist (b-o) (l•e) ∧
        dist ((a-o)+t•u) (m•e) = dist (b-o) (m•e) ∧
        x-o = ratioPoint k ((a-o)+s•u) ((a-o)+t•u)) := by
    rw [← hskew, hratio]
    simp only [hline, hdist₁, hdist₂, hr₁, hr₂, mem_sphere]
  constructor
  · rintro ⟨a,u,s,t,h⟩
    exact ⟨a-o,u,s,t,(hform a u s t).mp h⟩
  · rintro ⟨a,u,s,t,h⟩
    refine ⟨a+o,u,s,t,(hform (a+o) u s t).mpr ?_⟩
    simpa only [add_sub_cancel_right] using h

private theorem axial_iff_poles {e y : E} {R : ℝ} (he : ‖e‖ = 1) (hR : ‖y‖ = R) :
    (¬ ∃ z : ℝ, y = z • e) ↔ y ≠ R • e ∧ y ≠ (-R) • e := by
  constructor
  · intro h
    exact ⟨fun hy => h ⟨_,hy⟩, fun hy => h ⟨_,hy⟩⟩
  · rintro ⟨hp,hm⟩ ⟨z,hz⟩
    have habs : |z| = R := by simpa [hz, norm_smul, Real.norm_eq_abs, he] using hR
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h] at habs
      exact hp (habs ▸ hz)
    · rw [abs_of_nonpos h] at habs
      have h' : z = -R := by linarith
      exact hm (h' ▸ hz)

private theorem common_off_axis {e a b : E} {l m : ℝ} (he : ‖e‖ = 1)
    (hlm : l ≠ m) (hne : a ≠ b)
    (hl : dist a (l•e) = dist b (l•e)) (hm : dist a (m•e) = dist b (m•e)) :
    ¬ ∃ z : ℝ, b = z • e := by
  rintro ⟨z, rfl⟩
  obtain ⟨hn, hh⟩ := axis_height hlm hl hm
  have ha : ⟪a,e⟫ = z := by simp [real_inner_smul_left, he] at hh; exact hh
  have ha' := (unit_projection he a).2
  simp only [ha] at ha'
  rw [hn, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs, sub_self] at ha'
  have hz : ‖a - z • e‖ = 0 := by nlinarith
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp hz))

/-- Smarandache Open Problem 9.2, skew-line case. Two distinct common points
certify the nondegenerate intersection circle. -/
theorem result [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3)
    (c₁ c₂ b b' : E) (r₁ r₂ k : ℝ) (hc : c₁ ≠ c₂) (hk : 0 < k)
    (hb₁ : b ∈ sphere c₁ r₁) (hb₂ : b ∈ sphere c₂ r₂)
    (hb'₁ : b' ∈ sphere c₁ r₁) (hb'₂ : b' ∈ sphere c₂ r₂)
    (hb : b' ≠ b) (x : E) :
    let o := ratioPoint k c₁ c₂
    let R := dist b o
    let e := axisUnit c₁ c₂
    InLocus c₁ c₂ r₁ r₂ k x ↔ x ∈ sphere o R ∧ x ≠ o + R • e ∧ x ≠ o - R • e := by
  dsimp only
  let o := ratioPoint k c₁ c₂
  let d := ‖c₂-c₁‖
  let e := axisUnit c₁ c₂
  let m := d/(1+k)
  let l := -(k*m)
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hc.symm)
  have hdir : c₂-c₁ = d • e := by
    rw [show e = d⁻¹ • (c₂-c₁) by rfl, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hm : 0 < m := div_pos hd (by linarith)
  have hl : c₁-o = l • e := by
    have h : c₁-o = -(k/(1+k)) • (c₂-c₁) := by
      dsimp [o,ratioPoint]
      module
    rw [h, hdir, smul_smul]
    congr 1
    dsimp [l,m]
    ring
  have hm' : c₂-o = m • e := by
    have h : c₂-o = (c₂-c₁)+(c₁-o) := by abel
    rw [h, hdir, hl, ← add_smul]
    congr 1
    dsimp [l,m]
    field_simp [show 1+k ≠ 0 by linarith]
    ring
  have hlm : l ≠ m := ne_of_lt (by dsimp [l]; linarith [mul_pos hk hm])
  have he : ‖e‖ = 1 := axisUnit_norm hc
  have hbne : b'-o ≠ b-o := fun h => hb (sub_left_inj.mp h)
  have hboff := common_off_axis he hlm hbne
    (by simpa [← hl, dist_eq_norm, show b'-o-(c₁-o) = b'-c₁ by abel,
        show b-o-(c₁-o) = b-c₁ by abel] using
      (show dist b' c₁ = dist b c₁ from hb'₁.trans hb₁.symm))
    (by simpa [← hm', dist_eq_norm, show b'-o-(c₂-o) = b'-c₂ by abel,
        show b-o-(c₂-o) = b-c₂ by abel] using
      (show dist b' c₂ = dist b c₂ from hb'₂.trans hb₂.symm))
  rw [centered_iff hd.ne' hdir hb₁ hb₂ hl hm', centered_locus_iff hE rfl hm hk he hboff,
    mem_sphere, dist_eq_norm, dist_eq_norm]
  refine and_congr_right fun hn => ?_
  rw [axial_iff_poles he hn]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun h => h₁ (by rw [h]; abel), fun h => h₂ (by rw [h, neg_smul]; abel)⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun h => h₁ (by rw [← sub_add_cancel x o, h]; abel),
      fun h => h₂ (by rw [← sub_add_cancel x o, h, neg_smul]; abel)⟩

end
end SmarandacheSkewSphereLocus
