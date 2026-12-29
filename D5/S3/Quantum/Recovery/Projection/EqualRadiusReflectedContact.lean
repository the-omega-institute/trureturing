/- GID: D5/S3/Quantum/Recovery/Projection/EqualRadiusReflectedContact
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/EqualRadiusReflectedContact
   mirror-E: none(waiver:literal-reflected-contact-uniqueness)
   anchors: []
   utility: none
   digest: Literal reflected equal-radius contact determines unique consecutive and endpoint gains. -/
import D5.S3.Quantum.Recovery.Projection.ReciprocalPlanarAtomArity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace D5.S3.Quantum.Recovery.Projection.EqualRadiusReflectedContact
open D5.S3.Quantum.Recovery.Projection.ReciprocalPriceOrder
open D5.S3.Quantum.Recovery.Projection.OrderedGaugeTriangle

/-- In the angularly oriented equal-radius four-contact chart, literal
ordered route triangles force equal offsets of the two intermediate rays.
The angular endpoint/orientation reduction supplies these hypotheses. -/
theorem equal_radius_offsets_symmetric
    {t s r gamma C W0 W1 W2 W3 h0 h1 h2 h3 : ℝ}
    (ht : 0<t) (ht1 : t<1) (hs : 0<s) (hr : 0<r) (hg : 0<gamma)
    (hangle : gamma+s+r<Real.pi) (hC : t<C)
    (q01 : LiteralPricedPair t (1-(1-t)*Real.cos s) W0 W1 h0 h1)
    (q12 : LiteralPricedPair t C W1 W2 h1 h2)
    (q23 : LiteralPricedPair t (1-(1-t)*Real.cos r) W2 W3 h2 h3)
    (q02 : LiteralPricedPair t (1-(1-t)*Real.cos (gamma+r)) W0 W2 h0 h2)
    (q13 : LiteralPricedPair t (1-(1-t)*Real.cos (gamma+s)) W1 W3 h1 h3)
    (hp1 : W1≤W0) (hp2 : W2≤W1) (hp3 : W3≤W2) : s=r := by
  have e1 := ordered_route_product ht q01 q12 q02 hp1 hp2
  have e2 := ordered_route_product ht q12 q23 q13 hp2 hp3
  have hCp : 0<C := lt_trans ht hC
  have hd : 0<1-t := sub_pos.mpr ht1
  have ms : s∈Set.Icc 0 Real.pi := ⟨hs.le,by linarith only [hangle,hr,hg]⟩
  have mr : r∈Set.Icc 0 Real.pi := ⟨hr.le,by linarith only [hangle,hs,hg]⟩
  have mgs : gamma+s∈Set.Icc 0 Real.pi := ⟨by linarith only [hg,hs],by linarith only [hangle,hr]⟩
  have mgr : gamma+r∈Set.Icc 0 Real.pi := ⟨by linarith only [hg,hr],by linarith only [hangle,hs]⟩
  rcases lt_trichotomy s r with h|h|h
  · have hcos := Real.strictAntiOn_cos ms mr h
    have hcosG := Real.strictAntiOn_cos mgs mgr (by linarith only [h] : gamma+s<gamma+r)
    have h1 : 1-(1-t)*Real.cos s < 1-(1-t)*Real.cos r :=
      by nlinarith only [mul_pos hd (sub_pos.mpr hcos)]
    have h2 : 1-(1-t)*Real.cos (gamma+s) < 1-(1-t)*Real.cos (gamma+r) :=
      by nlinarith only [mul_pos hd (sub_pos.mpr hcosG)]
    have h3 := mul_lt_mul_of_pos_right h1 hCp
    have h4 := mul_lt_mul_of_pos_left h2 ht
    nlinarith only [e1,e2,h3,h4]
  · exact h
  · have hcos := Real.strictAntiOn_cos mr ms h
    have hcosG := Real.strictAntiOn_cos mgr mgs (by linarith only [h] : gamma+r<gamma+s)
    have h1 : 1-(1-t)*Real.cos r < 1-(1-t)*Real.cos s :=
      by nlinarith only [mul_pos hd (sub_pos.mpr hcos)]
    have h2 : 1-(1-t)*Real.cos (gamma+r) < 1-(1-t)*Real.cos (gamma+s) :=
      by nlinarith only [mul_pos hd (sub_pos.mpr hcosG)]
    have h3 := mul_lt_mul_of_pos_right h1 hCp
    have h4 := mul_lt_mul_of_pos_left h2 ht
    nlinarith only [e1,e2,h3,h4]

/-- Reflected coordinate chart of four actual nonzero co-supported labels
in ordered route order a,x,y,b. The angular reflection result is an
external hypothesis of this finite core, not inferred from a generic row. -/
structure ReflectedChart (t : ℝ) where
  A : ℝ
  B : ℝ
  X : ℝ
  Y : ℝ
  wa : ℝ
  wx : ℝ
  wy : ℝ
  wb : ℝ
  ha : ℝ
  hx : ℝ
  hy : ℝ
  hb : ℝ
  anorm : A^2+B^2=1-t
  xnorm : X^2+Y^2=1-t
  p1 : wx≤wa
  p2 : wy≤wx
  p3 : wb≤wy
  qax : LiteralPricedPair t (1+A*X+B*Y) wa wx ha hx
  qxy : LiteralPricedPair t (1+X^2-Y^2) wx wy hx hy
  qyb : LiteralPricedPair t (1+A*X+B*Y) wy wb hy hb
  qay : LiteralPricedPair t (1+A*X-B*Y) wa wy ha hy
  qab : LiteralPricedPair t (1+A^2-B^2) wa wb ha hb
  axStrict : t<1+A*X+B*Y
  xyStrict : t<1+X^2-Y^2

private def quad (t p : ℝ) : ℝ :=
  t*(3*t-1)*p^2+(6*t^2-4*t+2)*p-4*t*(1-t)

private theorem quad_strict (t p q : ℝ) (hp : 0<p) (hpq : p<q)
    (hq : q<2) : quad t p < quad t q := by
  have hA : -(1/12:ℝ)≤t*(3*t-1) := by nlinarith [sq_nonneg (t-1/6)]
  have hB : (4/3:ℝ)≤6*t^2-4*t+2 := by nlinarith [sq_nonneg (t-1/3)]
  have hsum : 0<p+q := by linarith
  have hsum4 : p+q<4 := by linarith
  have hprod := mul_le_mul_of_nonneg_right hA hsum.le
  have hslope : 0<(6*t^2-4*t+2)+t*(3*t-1)*(p+q) := by nlinarith only [hB,hprod,hsum4]
  have he : quad t q-quad t p=(q-p)*((6*t^2-4*t+2)+t*(3*t-1)*(p+q)) := by unfold quad; ring
  have hpos := mul_pos (sub_pos.mpr hpq) hslope
  linarith only [he,hpos]

private theorem reflected_param_equations (t u v A B X Y : ℝ)
    (ha : A^2+B^2=1-t) (hx : X^2+Y^2=1-t)
    (h1 : t*u=1+A*X+B*Y) (h2 : t*v=1+X^2-Y^2)
    (h3 : t*u*v=1+A*X-B*Y) (h4 : t*u^2*v=1+A^2-B^2) :
    t^2*(u^2*v-1)*(v-1)-(t*u*(1+v)-2)^2=0 ∧
    (2-t-t*u^2*v)*(2-t-t*v)-t^2*u^2*(1-v)^2=0 := by
  have e1 : t*(u^2*v-1)=2*A^2 := by nlinarith only [ha,h4]
  have e2 : t*(v-1)=2*X^2 := by nlinarith only [hx,h2]
  have e3 : t*u*(1+v)-2=2*A*X := by nlinarith only [h1,h3]
  have o1 : 2-t-t*u^2*v=2*B^2 := by nlinarith only [ha,h4]
  have o2 : 2-t-t*v=2*Y^2 := by nlinarith only [hx,h2]
  have o3 : t*u*(1-v)=2*B*Y := by nlinarith only [h1,h3]
  constructor
  · calc
      _ = (t*(u^2*v-1))*(t*(v-1))-(t*u*(1+v)-2)^2 := by ring
      _ = 0 := by rw [e1,e2,e3]; ring
  · calc
      _ = (2-t-t*u^2*v)*(2-t-t*v)-(t*u*(1-v))^2 := by ring
      _ = 0 := by rw [o1,o2,o3]; ring

private theorem substitution_factor (t p : ℝ) (hp : p≠0) :
    p*(t^2*((p+1)^2*(2*(1-t)/p-t)-1)*((2*(1-t)/p-t)-1)-
      (t*(p+1)*(1+(2*(1-t)/p-t))-2)^2) =
      (t*p+2*t-2)*quad t p := by
  unfold quad
  field_simp
  ring

private theorem root_relation (t u v : ℝ) (ht : 0<t) (hu : 1<u) (hv : 1<v)
    (he : t^2*(u^2*v-1)*(v-1)-(t*u*(1+v)-2)^2=0)
    (ho : (2-t-t*u^2*v)*(2-t-t*v)-t^2*u^2*(1-v)^2=0) :
    0<u-1 ∧ u-1<2 ∧ quad t (u-1)=0 ∧ (u-1)*v=2-t*(u+1) := by
  have hp : 0<u-1 := sub_pos.mpr hu
  have hs : (-2*t*(u-1))*(t*(u+1)+(u-1)*v-2)=0 := by
    calc
      _ = (t^2*(u^2*v-1)*(v-1)-(t*u*(1+v)-2)^2)+
          ((2-t-t*u^2*v)*(2-t-t*v)-t^2*u^2*(1-v)^2) := by ring
      _ = 0 := by rw [he,ho]; ring
  have hl : t*(u+1)+(u-1)*v-2=0 :=
    (mul_eq_zero.mp hs).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) ht.ne') hp.ne')
  have hpv : (u-1)*v=2-t*(u+1) := by linarith only [hl]
  have hb := mul_lt_mul_of_pos_left hv hp
  have htu : 0<t*(u+1) := by positivity
  have hp2 : u-1<2 := by linarith only [hpv,hb,htu]
  have hvE : v=2*(1-t)/(u-1)-t := by
    have hh : v+t=2*(1-t)/(u-1) := by
      apply (eq_div_iff hp.ne').mpr
      nlinarith only [hpv]
    linarith only [hh]
  have hf := substitution_factor t (u-1) hp.ne'
  have huu : u-1+1=u := by ring
  rw [huu,← hvE,he,mul_zero] at hf
  have hsign : t*(u-1)+2*t-2= -(u-1)*v := by nlinarith only [hpv]
  have hne : t*(u-1)+2*t-2≠0 := by
    rw [hsign]
    exact mul_ne_zero (neg_ne_zero.mpr hp.ne') (lt_trans zero_lt_one hv).ne'
  exact ⟨hp,hp2,(mul_eq_zero.mp hf.symm).resolve_left hne,hpv⟩

private theorem chart_parameters {t : ℝ} (ht : 0<t) (c : ReflectedChart t) :
    ∃ u v : ℝ, 0<u-1 ∧ u-1<2 ∧ quad t (u-1)=0 ∧
      (u-1)*v=2-t*(u+1) ∧ t*u=1+c.A*c.X+c.B*c.Y ∧
      t*v=1+c.X^2-c.Y^2 ∧ t*u^2*v=1+c.A^2-c.B^2 := by
  let u := (1+c.A*c.X+c.B*c.Y)/t
  let v := (1+c.X^2-c.Y^2)/t
  have h1 : t*u=1+c.A*c.X+c.B*c.Y := by dsimp [u]; field_simp
  have h2 : t*v=1+c.X^2-c.Y^2 := by dsimp [v]; field_simp
  have hu : 1<u := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [h1,c.axStrict]
  have hv : 1<v := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [h2,c.xyStrict]
  have hx := ordered_route_product ht c.qax c.qxy c.qay c.p1 c.p2
  have hy := ordered_route_product ht c.qay c.qyb c.qab (le_trans c.p2 c.p1) c.p3
  have h3 : t*u*v=1+c.A*c.X-c.B*c.Y := by
    apply mul_left_cancel₀ ht.ne'
    calc
      _ = (t*u)*(t*v) := by ring
      _ = _ := by rw [h1,h2,← hx]
  have h4 : t*u^2*v=1+c.A^2-c.B^2 := by
    apply mul_left_cancel₀ ht.ne'
    calc
      _ = (t*u*v)*(t*u) := by ring
      _ = _ := by rw [h3,h1,← hy]
  obtain ⟨he,ho⟩ := reflected_param_equations t u v c.A c.B c.X c.Y c.anorm c.xnorm h1 h2 h3 h4
  obtain ⟨hp,hp2,hroot,hrel⟩ := root_relation t u v ht hu hv he ho
  exact ⟨u,v,hp,hp2,hroot,hrel,h1,h2,h4⟩

/-- At one actual threshold any two reflected equal-radius literal
four-contact charts have identical first, middle and endpoint coefficients.
The actual ordered route products feed both determinant and uniqueness
constraints; the global angular reduction remains the separate theorem. -/
theorem literal_reflected_coefficients_unique {t : ℝ} (ht : 0<t)
    (c d : ReflectedChart t) :
    1+c.A*c.X+c.B*c.Y=1+d.A*d.X+d.B*d.Y ∧
    1+c.X^2-c.Y^2=1+d.X^2-d.Y^2 ∧
    1+c.A^2-c.B^2=1+d.A^2-d.B^2 := by
  obtain ⟨u,v,hp,hp2,hroot,hrel,h1,h2,h4⟩ := chart_parameters ht c
  obtain ⟨U,V,hP,hP2,hROOT,hREL,H1,H2,H4⟩ := chart_parameters ht d
  have hU : u=U := by
    rcases lt_trichotomy u U with h|h|h
    · have hcontra := quad_strict t (u-1) (U-1) hp (by linarith) hP2
      rw [hroot,hROOT] at hcontra
      exact (lt_irrefl _ hcontra).elim
    · exact h
    · have hcontra := quad_strict t (U-1) (u-1) hP (by linarith) hp2
      rw [hroot,hROOT] at hcontra
      exact (lt_irrefl _ hcontra).elim
  have hV : v=V := by
    apply mul_left_cancel₀ hp.ne'
    rw [hrel,hU,← hREL]
  rw [hU] at h1
  rw [hV] at h2
  rw [hU,hV] at h4
  exact ⟨h1.symm.trans H1,h2.symm.trans H2,h4.symm.trans H4⟩

private theorem chart_first_price_strict {t : ℝ} (ht : 0<t) (c : ReflectedChart t) :
    c.wx<c.wa := by
  let q := pricedContact_of_literal c.qax ht
  have h1 := price_gauge_order q ht c.p1
  by_contra hn
  have hh : c.wa≤c.wx := le_of_not_gt hn
  let r : PricedContact t (1+c.A*c.X+c.B*c.Y) c.wx c.wa c.hx c.ha :=
    { b := q.b, L := q.L, bpos := q.bpos, Wpos := q.Vpos, Vpos := q.Wpos,
      hpos := q.jpos, jpos := q.hpos, floor := q.floor,
      contact := by
        rcases q.contact with ⟨he,hg⟩|ha|hb
        · exact Or.inl ⟨he,hg.symm⟩
        · exact Or.inr (Or.inr ha)
        · exact Or.inr (Or.inl hb) }
  have h2 := price_gauge_order r ht hh
  have hc : t*(t*c.ha)=(1+c.A*c.X+c.B*c.Y)^2*c.ha := by
    calc
      _ = t*((1+c.A*c.X+c.B*c.Y)*c.hx) := by rw [h2]
      _ = (1+c.A*c.X+c.B*c.Y)*(t*c.hx) := by ring
      _ = _ := by rw [h1]; ring
  have he : t^2=(1+c.A*c.X+c.B*c.Y)^2 := by
    apply mul_right_cancel₀ q.hpos.ne'
    simpa [pow_two,mul_assoc] using hc
  have hp := mul_pos (sub_pos.mpr c.axStrict) (by linarith only [ht,c.axStrict] : 0<1+c.A*c.X+c.B*c.Y+t)
  nlinarith only [he,hp]

/-- The finite extremal step: when every occupied price label is forced
into one of the two strict intermediate positions of an actual reflected
contact chart, and each leading price is an occupied label, no finite
price assignment exists. The angular theorem supplies this surjectivity
for a regular ray grid, outside this finite core. -/
theorem finite_forced_reflected_intermediate_impossible
    {I : Type*} [Fintype I] [Nonempty I] {t : ℝ} (ht : 0<t) (W : I → ℝ)
    (forced : ∀ i : I, ∃ c : ReflectedChart t,
      (c.wx=W i ∨ c.wy=W i) ∧ ∃ j : I, c.wa=W j) : False := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset I) W Finset.univ_nonempty
  obtain ⟨c,hm,j,hj⟩ := forced i
  have hs := chart_first_price_strict ht c
  have hl := hi j (Finset.mem_univ j)
  rcases hm with hx|hy
  · linarith only [hs,hl,hx,hj]
  · linarith only [hs,hl,hy,hj,c.p2]

end D5.S3.Quantum.Recovery.Projection.EqualRadiusReflectedContact
