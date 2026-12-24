/- GID: D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Analytic
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Analytic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict and weak cone comparisons for the intermediate-run certificate cases. -/

import D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.RunTrace

set_option autoImplicit false
open TribonacciEdgeRunBounds
namespace TribonacciEdgeCone
private theorem right_root_witness (a b c d : ℝ) (hb : 0 < b) (hc : 0 < c) :
    let r := positiveRoot a b c d
    0 < r-d ∧ a*(r-d)+b*c=r*(r-d) ∧ c*(r-d)+d*c=r*c := by
  have hs : positiveRoot d b c a = positiveRoot a b c d := by
    unfold positiveRoot
    rw [show (d-a)^2=(a-d)^2 by ring]
    ring
  have he := root_left_witness d b c a hb hc
  dsimp only at he ⊢
  rw [hs] at he
  exact ⟨he.1,by linarith [he.2],by ring⟩

private theorem right_root_interior (C a b c d : ℝ) (hC : 1 < C) (hb : 0 < b) (hc : 0 < c)
    (hl : a*(1/C)+b > (1/C)*(c*(1/C)+d))
    (hu : a*C+b < C*(c*C+d)) :
    let r := positiveRoot a b c d
    inInterior C (r-d,c) := by
  let r := positiveRoot a b c d
  obtain ⟨hp,he,_⟩ := right_root_witness a b c d hb hc
  change 0 < r-d at hp
  change a*(r-d)+b*c=r*(r-d) at he
  let z := (r-d)/c
  have hz : 0 < z := div_pos hp hc
  have hzmul : c*z=r-d := by dsimp [z]; field_simp
  have h0 : c*z^2+(d-a)*z-b=0 := by
    have hz0 : (c*z^2+(d-a)*z-b)*c = (0 : ℝ)*c := by
      calc
        (c*z^2+(d-a)*z-b)*c = (c*z)*(c*z)+(d-a)*(c*z)-b*c := by ring
        _ = _ := by rw [hzmul]; nlinarith [he]
    exact mul_right_cancel₀ hc.ne' hz0
  have hfactor (x : ℝ) : c*x^2+(d-a)*x-b = (x-z)*(c*x+b/z) := by
    have hlin : c*z + (d-a)=b/z := (eq_div_iff hz.ne').mpr (by nlinarith [h0])
    rw [← hlin]
    nlinarith [h0]
  have hC0 : 0 < C := by linarith
  have hL : 1/C < z := by
    have hneg : (1/C-z)*(c*(1/C)+b/z)<0 := by rw [← hfactor]; nlinarith
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hn)
      (add_nonneg (mul_nonneg hc.le (div_nonneg zero_le_one hC0.le)) (div_nonneg hb.le hz.le)))) hneg
  have hU : z < C := by
    have hpos : 0 < (C-z)*(c*C+b/z) := by rw [← hfactor]; nlinarith
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn)
      (add_nonneg (mul_nonneg hc.le hC0.le) (div_nonneg hb.le hz.le)))) hpos
  change inInterior C (r-d,c)
  simp only [inInterior]
  exact ⟨hp,hc,by nlinarith [mul_lt_mul_of_pos_left hU hc],
    by have hL' := (div_lt_iff₀ hC0).mp hL
       nlinarith [mul_lt_mul_of_pos_left hL' hc]⟩

end TribonacciEdgeCone

namespace TribonacciEdgeCone

private theorem interior_inCone {C : ℝ} {z : ℝ × ℝ} (h : inInterior C z) : inCone C z :=
  ⟨h.1,h.2.1,h.2.2.1.le,h.2.2.2.le⟩

private theorem runA_cone_closed (C u : ℝ) (hC : 1 < C) (hu : 0 ≤ u) (hu' : u < 1)
    (z : ℝ × ℝ) (hz : inCone C z) : inCone C (runA C u z) := by
  rcases hu.eq_or_lt with h|h
  · subst u
    rcases hz with ⟨hx,hy,_,_⟩
    have hC' : 0 < C := by linarith
    simp [runA,inCone,hy,mul_pos hC' hy]
    nlinarith [mul_nonneg (show 0 ≤ C*C-1 by nlinarith) hy.le]
  · exact (runA_cone C u hC h hu' z hz).1

private theorem runB_cone_closed (C u : ℝ) (hC : 1 < C) (hu : 0 ≤ u) (hu' : u < 1)
    (z : ℝ × ℝ) (hz : inCone C z) : inCone C (runB C u z) := by
  have hs := runA_cone_closed C u hC hu hu' (z.2,z.1) ⟨hz.2.1,hz.1,hz.2.2.2,hz.2.2.1⟩
  exact ⟨hs.2.1,hs.1,hs.2.2.2,hs.2.2.1⟩

private theorem weak_reversed_parameters (C u v : ℝ) (h : v ≤ u) (z : ℝ × ℝ)
    (hz : inCone C z) :
    nondecreasing (runA C u z) (runA C v z) ∧
      nondecreasing (runB C u z) (runB C v z) := by
  rcases hz with ⟨_,_,hx,hy⟩
  have ha := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx)
  have hb := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)
  exact ⟨⟨by dsimp [runA]; nlinarith,le_rfl⟩,
    ⟨le_rfl,by dsimp [runB]; nlinarith⟩⟩

private theorem runA_order (C u : ℝ) (hC : 0 ≤ C) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (z w : ℝ × ℝ) (h : nondecreasing z w) :
    nondecreasing (runA C u z) (runA C u w) :=
  ⟨add_le_add (mul_le_mul_of_nonneg_left h.1 hu)
    (mul_le_mul_of_nonneg_left h.2 (mul_nonneg hC (sub_nonneg.mpr hu'))),h.2⟩
private theorem runB_order (C u : ℝ) (hC : 0 ≤ C) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (z w : ℝ × ℝ) (h : nondecreasing z w) :
    nondecreasing (runB C u z) (runB C u w) :=
  ⟨h.1,add_le_add (mul_le_mul_of_nonneg_left h.2 hu)
    (mul_le_mul_of_nonneg_left h.1 (mul_nonneg hC (sub_nonneg.mpr hu')))⟩
end TribonacciEdgeCone

namespace TribonacciEdgeMany
open TribonacciEdgeCone

private theorem pair_app (C u v : ℝ) (z : ℝ × ℝ) :
    (pair C u v).app z = runA C u (runB C v z) := by
  apply Prod.ext <;> simp [Mat.app,pair,runA,runB] <;> ring

private theorem weak_pair_parameters (C u v u' v' : ℝ) (hC : 1 < C)
    (hu' : 0 ≤ u') (hu : u' ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv' : v' ≤ v) (hv1 : v < 1)
    (z : ℝ × ℝ) (hz : inCone C z) :
    nondecreasing ((pair C u v).app z) ((pair C u' v').app z) := by
  simp only [pair_app]
  have hb := (weak_reversed_parameters C v v' hv' z hz).2
  have ha := (weak_reversed_parameters C u u' hu _ (runB_cone_closed C v hC hv0 hv1 z hz)).1
  have hb' := runA_order C u' (by linarith) hu' (by linarith) _ _ hb
  exact ⟨ha.1.trans hb'.1,ha.2.trans hb'.2⟩

private theorem strict_then_weak {x y z : ℝ × ℝ} (h : strictSome x y) (hh : nondecreasing y z) :
    strictSome x z :=
  ⟨⟨h.1.1.trans hh.1,h.1.2.trans hh.2⟩,
    h.2.elim (fun a => Or.inl (a.trans_le hh.1)) (fun b => Or.inr (b.trans_le hh.2))⟩

private theorem strict_pair_parameters (C u v u' v' : ℝ) (hC : 1 < C)
    (hu' : 0 < u') (hu : u' ≤ u) (hu1 : u < 1)
    (hv' : 0 < v') (hv : v' ≤ v) (hv1 : v < 1)
    (hlt : u' < u ∨ v' < v) (z : ℝ × ℝ) (hz : inInterior C z) :
    strictSome ((pair C u v).app z) ((pair C u' v').app z) := by
  simp only [pair_app]
  have hbV := (runB_cone C v hC (hv'.trans_le hv) hv1 z (interior_inCone hz)).2.2 hz.2.2.2
  rcases hlt with ha|hb
  · apply strict_then_weak (z := runA C u' (runB C v' z))
      ((reversed_run_parameters C u u' ha _ hbV).1)
    exact runA_order C u' (by linarith) hu'.le (by linarith) _ _
      (weak_reversed_parameters C v v' hv z (interior_inCone hz)).2
  · have hs := (reversed_run_parameters C v v' hb z hz).2
    have hs' := runA_preserves_strict_order C u (by linarith) (hu'.trans_le hu) hu1.le _ _ hs
    have hV' := (runB_cone C v' hC hv' (hv.trans_lt hv1) z (interior_inCone hz)).1
    exact strict_then_weak hs' (weak_reversed_parameters C u u' hu _ hV').1

end TribonacciEdgeMany

namespace TribonacciEdgeMany
open TribonacciEdgeCone TribonacciEdgeRunBounds

noncomputable def Mat.root (m : Mat) : ℝ := positiveRoot m.a m.b m.c m.d

private theorem strict_root_of_action (C : ℝ) (hC : 1 < C) (m n : Mat)
    (hm : m.pos) (hn : n.pos)
    (hmi : ∀ v, inCone C v → inInterior C (m.app v))
    (horder : ∀ v, inInterior C v → strictSome (m.app v) (n.app v)) :
    m.root < n.root := by
  have hc0 : 0 < C := by linarith
  have hlc : inCone C (1/C,1) := by
    have hmul : (1/C)*C=1 := div_mul_cancel₀ 1 hc0.ne'
    have hC2 : 1 ≤ C*C := by nlinarith
    refine ⟨div_pos zero_lt_one hc0, by norm_num, ?_, ?_⟩
    · simpa using (div_le_iff₀ hc0).mpr hC2
    · simpa [mul_comm C] using hmul.ge
  have huc : inCone C (C,1) := by
    refine ⟨hc0,by norm_num,by simp,?_⟩
    simp
    nlinarith
  have hl := (hmi (1/C,1) hlc).2.2.2
  have hu := (hmi (C,1) huc).2.2.1
  simp only [Mat.app, mul_one] at hl hu
  have hl' := mul_lt_mul_of_pos_left hl (div_pos zero_lt_one hc0)
  rw [← _root_.mul_assoc,div_mul_cancel₀ 1 hc0.ne',one_mul] at hl'
  have he := right_root_interior C m.a m.b m.c m.d hC hm.2.1 hm.2.2.1 hl' hu
  change inInterior C (m.root-m.d,m.c) at he
  rcases right_root_witness m.a m.b m.c m.d hm.2.1 hm.2.2.1 with ⟨_,ha,hb⟩
  let v := (m.root-m.d,m.c)
  have hev : m.app v = scale m.root v := Prod.ext ha hb
  have hs := horder v he
  rw [hev] at hs
  exact (root_compare _ _ _ _ v.1 v.2 m.root hn.2.1 hn.2.2.1 he.1 he.2.1).2.2 hs

private theorem weak_root_upper_of_action (m : Mat) (hm : m.nonneg) (x y k : ℝ)
    (hx : 0 < x) (hy : 0 < y)
    (h : nondecreasing (m.app (x,y)) (scale k (x,y))) : m.root ≤ k := by
  have h₁ : m.b*y ≤ (k-m.a)*x := by
    have h₁ := h.1
    change m.a*x+m.b*y ≤ k*x at h₁
    linarith
  have h₂ : m.c*x ≤ (k-m.d)*y := by
    have h₂ := h.2
    change m.c*x+m.d*y ≤ k*y at h₂
    linarith
  have ha : 0 ≤ k-m.a := nonneg_of_mul_nonneg_left
    ((mul_nonneg hm.2.1 hy.le).trans h₁) hx
  have hd : 0 ≤ k-m.d := nonneg_of_mul_nonneg_left
    ((mul_nonneg hm.2.2.1 hx.le).trans h₂) hy
  have hmul := mul_le_mul h₁ h₂ (mul_nonneg hm.2.2.1 hx.le) (mul_nonneg ha hx.le)
  have hpol : m.b*m.c ≤ (k-m.a)*(k-m.d) := by
    apply le_of_mul_le_mul_right _ (mul_pos hx hy)
    calc
      (m.b*m.c)*(x*y) = (m.b*y)*(m.c*x) := by ring
      _ ≤ _ := hmul.trans_eq (by ring)
  let D := (m.a-m.d)^2+4*m.b*m.c
  let q := Real.sqrt D
  have hD : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hm.2.1) hm.2.2.1)
  have hq : q^2=D := Real.sq_sqrt hD
  have hqb : q ≤ 2*k-(m.a+m.d) := by
    by_contra! hn
    have hs : 0 < q+(2*k-(m.a+m.d)) := by linarith
    have hg : 0 < (q-(2*k-(m.a+m.d)))*(q+(2*k-(m.a+m.d))) :=
      mul_pos (sub_pos.mpr hn) hs
    dsimp [D] at hq
    nlinarith
  change (m.a+m.d+q)/2 ≤ k
  linarith

private theorem weak_root_lower_of_action (m : Mat) (hm : m.nonneg) (x y k : ℝ)
    (hx : 0 < x) (hy : 0 < y)
    (h : nondecreasing (scale k (x,y)) (m.app (x,y))) : k ≤ m.root := by
  let D := (m.a-m.d)^2+4*m.b*m.c
  let q := Real.sqrt D
  have hD : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hm.2.1) hm.2.2.1)
  have hq : q^2=D := Real.sq_sqrt hD
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hAbs : |m.a-m.d| ≤ q := by
    rw [abs_le]
    constructor <;> by_contra! hh
    · have hs : 0 < (m.d-m.a-q)*(m.d-m.a+q) :=
        mul_pos (by linarith) (by linarith)
      dsimp [D] at hq
      nlinarith [mul_nonneg hm.2.1 hm.2.2.1]
    · have hs : 0 < (m.a-m.d-q)*(m.a-m.d+q) :=
        mul_pos (by linarith) (by linarith)
      dsimp [D] at hq
      nlinarith [mul_nonneg hm.2.1 hm.2.2.1]
  have hab := abs_le.mp hAbs
  change k ≤ (m.a+m.d+q)/2
  by_cases ha : k ≤ m.a
  · linarith [hab.2]
  by_cases hd : k ≤ m.d
  · linarith [hab.1]
  have h₁ : (k-m.a)*x ≤ m.b*y := by
    have h₁ := h.1
    change k*x ≤ m.a*x+m.b*y at h₁
    linarith
  have h₂ : (k-m.d)*y ≤ m.c*x := by
    have h₂ := h.2
    change k*y ≤ m.c*x+m.d*y at h₂
    linarith
  have hmul := mul_le_mul h₁ h₂
      (mul_nonneg (sub_nonneg.mpr (le_of_not_ge hd)) hy.le) (mul_nonneg hm.2.1 hy.le)
  have hpol : (k-m.a)*(k-m.d) ≤ m.b*m.c := by
    apply le_of_mul_le_mul_right _ (mul_pos hx hy)
    calc
      ((k-m.a)*(k-m.d))*(x*y) = ((k-m.a)*x)*((k-m.d)*y) := by ring
      _ ≤ _ := hmul.trans_eq (by ring)
  by_contra! hn
  have hs : 0 < (2*k-(m.a+m.d)-q)*(2*k-(m.a+m.d)+q) :=
    mul_pos (by linarith) (by linarith)
  dsimp [D] at hq
  nlinarith

end TribonacciEdgeMany

namespace TribonacciEdgeMany
open TribonacciEdgeCone

def ParamBox (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1
def FiniteBox (p : ℝ × ℝ) : Prop := 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1
def Fits (p q : ℝ × ℝ) : Prop := q.1 ≤ p.1 ∧ q.2 ≤ p.2
def pm (C : ℝ) (ps : List (ℝ × ℝ)) : Mat :=
  pairs (ps.map (fun p => pair C p.1 p.2))

private theorem app_id (v : ℝ × ℝ) : Mat.one.app v = v := by
  apply Prod.ext <;> simp [Mat.app,Mat.one]
private theorem pm_nil (C : ℝ) : pm C [] = Mat.one := rfl
theorem pm_cons (C : ℝ) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) :
    pm C (p::ps) = (pair C p.1 p.2).mul (pm C ps) := rfl

private theorem interior_tail (C : ℝ) (hC : 1 < C) (ps : List (ℝ × ℝ))
    (hp : ∀ p ∈ ps, FiniteBox p) (z : ℝ × ℝ) (hz : inInterior C z) :
    inInterior C ((pm C ps).app z) := by
  induction ps with
  | nil => simpa only [pm_nil,app_id] using hz
  | cons p ps ih =>
    simp only [pm_cons,mul_app,pair_app]
    obtain ⟨hu,hu',hv,hv'⟩ := hp p (by simp)
    have h := ih (fun q hq => hp q (by simp [hq]))
    exact (alternating_pair_interior C p.1 p.2 hC hu hu' hv hv' _ (interior_inCone h)).1

private theorem positive_product (C : ℝ) (hC : 1 < C) (ps : List (ℝ × ℝ))
    (hne : ps ≠ []) (hp : ∀ p ∈ ps, FiniteBox p) : (pm C ps).pos := by
  apply list_pos
  · intro h
    apply hne
    exact List.eq_nil_of_length_eq_zero (by simpa using congrArg List.length h)
  · intro m hm
    obtain ⟨p,hq,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hu,hu',hv,hv'⟩ := hp p hq
    exact pair_pos C p.1 p.2 (by linarith) hu hu' hv hv'

private theorem product_maps_inside (C : ℝ) (hC : 1 < C) (ps : List (ℝ × ℝ))
    (hne : ps ≠ []) (hp : ∀ p ∈ ps, FiniteBox p) (z : ℝ × ℝ) (hz : inCone C z) :
    inInterior C ((pm C ps).app z) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    simp only [pm_cons,mul_app,pair_app]
    obtain ⟨hu,hu',hv,hv'⟩ := hp p (by simp)
    apply (alternating_pair_interior C p.1 p.2 hC hu hu' hv hv' _ ?_).1
    by_cases he : ps = []
    · simpa [he,pm_nil,app_id] using hz
    · exact interior_inCone (ih he (fun q hq => hp q (by simp [hq])))

private theorem pair_nonneg_box (C : ℝ) (hC : 1 < C) (p : ℝ × ℝ) (hp : ParamBox p) :
    (pair C p.1 p.2).nonneg := by
  rcases hp with ⟨a,b,c,d⟩
  have hC' : 0 ≤ C := by linarith
  have hb := sub_nonneg.mpr b.le
  have hd := sub_nonneg.mpr d.le
  exact ⟨add_nonneg a (mul_nonneg (mul_nonneg (sq_nonneg C) hb) hd),
    mul_nonneg (mul_nonneg hC' hb) c,mul_nonneg hC' hd,c⟩

private theorem pair_fbox (p : ℝ × ℝ) (hp : FiniteBox p) : ParamBox p :=
  ⟨hp.1.le,hp.2.1,hp.2.2.1.le,hp.2.2.2⟩

private theorem closed_tail (C : ℝ) (hC : 1 < C) (ps : List (ℝ × ℝ))
    (hp : ∀ p ∈ ps, ParamBox p) (z : ℝ × ℝ) (hz : inCone C z) :
    inCone C ((pm C ps).app z) := by
  induction ps with
  | nil => simpa only [pm_nil,app_id] using hz
  | cons p ps ih =>
    simp only [pm_cons,mul_app,pair_app]
    obtain ⟨hu,hu',hv,hv'⟩ := hp p (by simp)
    exact runA_cone_closed C p.1 hC hu hu' _
      (runB_cone_closed C p.2 hC hv hv' _ (ih (fun q hq => hp q (by simp [hq]))))

private theorem weak_products (C : ℝ) (hC : 1 < C) (ps qs : List (ℝ × ℝ))
    (h : List.Forall₂ Fits ps qs) (hp : ∀ p ∈ ps, ParamBox p)
    (hq : ∀ q ∈ qs, ParamBox q) (z : ℝ × ℝ) (hz : inCone C z) :
    nondecreasing ((pm C ps).app z) ((pm C qs).app z) := by
  induction h with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | @cons p q ps qs hfit htail ih =>
    have hp0 := hp p (by simp)
    have hq0 := hq q (by simp)
    have hpt : ∀ b ∈ ps, ParamBox b := fun b hb => hp b (by simp [hb])
    have hqt : ∀ b ∈ qs, ParamBox b := fun b hb => hq b (by simp [hb])
    simp only [pm_cons,mul_app]
    have h₁ := weak_pair_parameters C p.1 p.2 q.1 q.2 hC hq0.1 hfit.1 hp0.2.1
      hp0.2.2.1 hfit.2 hp0.2.2.2 _ (closed_tail C hC ps hpt z hz)
    have h₂ := ordered (pair C q.1 q.2) (pair_nonneg_box C hC q hq0) _ _
      (ih hpt hqt)
    exact ⟨h₁.1.trans h₂.1,h₁.2.trans h₂.2⟩

private theorem pair_preserves_strict (C : ℝ) (hC : 1 < C) (q : ℝ × ℝ) (h : FiniteBox q)
    (v w : ℝ × ℝ) (hv : strictSome v w) : strictSome ((pair C q.1 q.2).app v) ((pair C q.1 q.2).app w) := by
  simp only [pair_app]
  exact runA_preserves_strict_order C q.1 (by linarith) h.1 h.2.1.le _ _
    (runB_preserves_strict_order C q.2 (by linarith) h.2.2.1 h.2.2.2.le _ _ hv)

private theorem strict_products (C : ℝ) (hC : 1 < C) (ps qs : List (ℝ × ℝ))
    (h : List.Forall₂ Fits ps qs) (hp : ∀ p ∈ ps, FiniteBox p)
    (hq : ∀ q ∈ qs, FiniteBox q) (hne : ps ≠ qs)
    (z : ℝ × ℝ) (hz : inInterior C z) :
    strictSome ((pm C ps).app z) ((pm C qs).app z) := by
  induction h with
  | nil => contradiction
  | @cons p q ps qs hfit htail ih =>
    have hp0 := hp p (by simp)
    have hq0 := hq q (by simp)
    have hpt : ∀ b ∈ ps, FiniteBox b := fun b hb => hp b (by simp [hb])
    have hqt : ∀ b ∈ qs, FiniteBox b := fun b hb => hq b (by simp [hb])
    simp only [pm_cons,mul_app]
    by_cases he : p = q
    · subst q
      exact pair_preserves_strict C hC p hp0 _ _
        (ih hpt hqt (fun hh => hne (by rw [hh])))
    · have hl : q.1 < p.1 ∨ q.2 < p.2 := by
        by_contra! h
        exact he (Prod.ext (hfit.1.antisymm h.1).symm (hfit.2.antisymm h.2).symm)
      have h₁ := strict_pair_parameters C p.1 p.2 q.1 q.2 hC hq0.1 hfit.1 hp0.2.1
        hq0.2.2.1 hfit.2 hp0.2.2.2 hl _ (interior_tail C hC ps hpt z hz)
      have h₂ := ordered (pair C q.1 q.2) (pair_nonneg_box C hC q (pair_fbox q hq0)) _ _
        (weak_products C hC ps qs htail (fun b hb => pair_fbox b (hpt b hb))
          (fun b hb => pair_fbox b (hqt b hb)) z (interior_inCone hz))
      exact strict_then_weak h₁ h₂

private theorem mul_nonnegative (m n : Mat) (hm : m.nonneg) (hn : n.nonneg) :
    (m.mul n).nonneg := by
  rcases hm with ⟨a,b,c,d⟩
  rcases hn with ⟨e,f,g,h⟩
  exact ⟨add_nonneg (mul_nonneg a e) (mul_nonneg b g),
    add_nonneg (mul_nonneg a f) (mul_nonneg b h),
    add_nonneg (mul_nonneg c e) (mul_nonneg d g),
    add_nonneg (mul_nonneg c f) (mul_nonneg d h)⟩

theorem nonnegative_products (C : ℝ) (hC : 1 < C) (ps : List (ℝ × ℝ))
    (hp : ∀ p ∈ ps, ParamBox p) : (pm C ps).nonneg := by
  induction ps with
  | nil => simp [pm_nil,Mat.one,Mat.nonneg]
  | cons p ps ih =>
    rw [pm_cons]
    exact mul_nonnegative _ _ (pair_nonneg_box C hC p (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

private theorem root_interior_vector (C : ℝ) (hC : 1 < C) (m : Mat)
    (hm : m.pos) (hmi : ∀ v, inCone C v → inInterior C (m.app v)) :
    ∃ v, inInterior C v ∧ m.app v = scale m.root v := by
  have hc0 : 0 < C := by linarith
  have hlc : inCone C (1/C,1) := by
    have hmul : (1/C)*C=1 := div_mul_cancel₀ 1 hc0.ne'
    have hC2 : 1 ≤ C*C := by nlinarith
    refine ⟨div_pos zero_lt_one hc0, by norm_num, ?_, ?_⟩
    · simpa using (div_le_iff₀ hc0).mpr hC2
    · simpa [mul_comm C] using hmul.ge
  have huc : inCone C (C,1) := by
    refine ⟨hc0,by norm_num,by simp,?_⟩
    simp
    nlinarith
  have hl := (hmi (1/C,1) hlc).2.2.2
  have hu := (hmi (C,1) huc).2.2.1
  simp only [Mat.app, mul_one] at hl hu
  have hl' := mul_lt_mul_of_pos_left hl (div_pos zero_lt_one hc0)
  rw [← _root_.mul_assoc,div_mul_cancel₀ 1 hc0.ne',one_mul] at hl'
  rcases right_root_witness m.a m.b m.c m.d hm.2.1 hm.2.2.1 with ⟨_,ha,hb⟩
  exact ⟨(m.root-m.d,m.c),right_root_interior C m.a m.b m.c m.d hC hm.2.1 hm.2.2.1 hl' hu,
    Prod.ext ha hb⟩

theorem weak_root_products (C : ℝ) (hC : 1 < C) (ps qs : List (ℝ × ℝ)) (hne : ps ≠ [])
    (h : List.Forall₂ Fits ps qs) (hp : ∀ p ∈ ps, FiniteBox p) (hq : ∀ q ∈ qs, ParamBox q) :
    (pm C ps).root ≤ (pm C qs).root := by
  obtain ⟨v,hv,he⟩ := root_interior_vector C hC _ (positive_product C hC ps hne hp)
    (product_maps_inside C hC ps hne hp)
  obtain ⟨x,y⟩ := v
  have hh := weak_products C hC ps qs h (fun p hp' => pair_fbox p (hp p hp'))
    hq (x,y) (interior_inCone hv)
  rw [he] at hh
  exact weak_root_lower_of_action _ (nonnegative_products C hC qs hq) x y _ hv.1 hv.2.1 hh

theorem strict_root_products (C : ℝ) (hC : 1 < C) (ps qs : List (ℝ × ℝ))
    (hpne : ps ≠ []) (hqne : qs ≠ [])
    (h : List.Forall₂ Fits ps qs) (hp : ∀ p ∈ ps, FiniteBox p) (hq : ∀ q ∈ qs, FiniteBox q)
    (hne : ps ≠ qs) : (pm C ps).root < (pm C qs).root :=
  strict_root_of_action C hC _ _ (positive_product C hC ps hpne hp)
    (positive_product C hC qs hqne hq) (product_maps_inside C hC ps hpne hp)
    (strict_products C hC ps qs h hp hq hne)

end TribonacciEdgeMany
