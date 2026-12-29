/- GID: D5/S3/Quantum/Recovery/Projection/ReciprocalPlanarAtomArity
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/ReciprocalPlanarAtomArity
   mirror-E: none(waiver:finite-planar-contact-arity)
   anchors: []
   utility: none
   digest: Planar affine projection and actual ordered contact obstruction. -/
import D5.S3.Quantum.Recovery.Projection.ReciprocalFloorAdjacency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace D5.S3.Quantum.Recovery.Projection.ReciprocalPlanarAtomArity
open D5.S3.Quantum.Recovery.Projection.ReciprocalPriceOrder
open D5.S3.Quantum.Recovery.Projection.OrderedGaugeTriangle

/-- Two independent planar dot projections determine a feature. -/
private theorem planar_projection_injective
    (a b c d x y X Y : ℝ) (hdet : a*d-b*c≠0)
    (h1 : a*x+b*y=a*X+b*Y) (h2 : c*x+d*y=c*X+d*Y) :
    x=X ∧ y=Y := by
  have he1 : (a*d-b*c)*(x-X)=0 := by
    calc
      _ = d*(a*x+b*y-(a*X+b*Y))-b*(c*x+d*y-(c*X+d*Y)) := by ring
      _ = 0 := by rw [h1,h2]; ring
  have he2 : (a*d-b*c)*(y-Y)=0 := by
    calc
      _ = a*(c*x+d*y-(c*X+d*Y))-c*(a*x+b*y-(a*X+b*Y)) := by ring
      _ = 0 := by rw [h1,h2]; ring
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp he1).resolve_left hdet),
    sub_eq_zero.mp ((mul_eq_zero.mp he2).resolve_left hdet) ⟩

/-- Two independent affine dot projections place the middle planar point
on the affine segment. The coefficients arise from ordered gauge data. -/
private theorem affine_projection_middle
    (a b c d x1 x2 y1 y2 z1 z2 s t u p q r v l : ℝ)
    (hdet : a*d-b*c≠0) (hl : t=(1-l)*s+l*u)
    (hx1 : a*x1+b*x2=p*s+q) (hy1 : a*y1+b*y2=p*t+q)
    (hz1 : a*z1+b*z2=p*u+q)
    (hx2 : c*x1+d*x2=r*s+v) (hy2 : c*y1+d*y2=r*t+v)
    (hz2 : c*z1+d*z2=r*u+v) :
    y1=(1-l)*x1+l*z1 ∧ y2=(1-l)*x2+l*z2 := by
  apply planar_projection_injective a b c d y1 y2
    ((1-l)*x1+l*z1) ((1-l)*x2+l*z2) hdet
  · calc
      _ = p*t+q := hy1
      _ = (1-l)*(a*x1+b*x2)+l*(a*z1+b*z2) := by rw [hl,hx1,hz1]; ring
      _ = _ := by ring
  · calc
      _ = r*t+v := hy2
      _ = (1-l)*(c*x1+d*x2)+l*(c*z1+d*z2) := by rw [hl,hx2,hz2]; ring
      _ = _ := by ring

/-- Exact radial support for a strict affine middle forces both adjacent
dots to its squared norm and makes the outer dot strictly smaller. -/
private theorem radial_middle_dot
    (x1 x2 y1 y2 z1 z2 l : ℝ)
    (hl : 0<l) (hl1 : l<1)
    (h1 : y1=(1-l)*x1+l*z1) (h2 : y2=(1-l)*x2+l*z2)
    (hneq : x1≠z1 ∨ x2≠z2)
    (hL : y1*x1+y2*x2≤y1^2+y2^2)
    (hR : y1*z1+y2*z2≤y1^2+y2^2) :
    y1*x1+y2*x2=y1^2+y2^2 ∧ y1*z1+y2*z2=y1^2+y2^2 ∧
      x1*z1+x2*z2<y1^2+y2^2 := by
  have hm : (1-l)*(y1*x1+y2*x2)+l*(y1*z1+y2*z2)=y1^2+y2^2 := by
    calc
      _ = y1*((1-l)*x1+l*z1)+y2*((1-l)*x2+l*z2) := by ring
      _ = _ := by rw [← h1,← h2]; ring
  have hLE : y1*x1+y2*x2=y1^2+y2^2 := by
    have hb := mul_le_mul_of_nonneg_left hR hl.le
    by_contra hn
    have hs := mul_lt_mul_of_pos_left (lt_of_le_of_ne hL hn) (sub_pos.mpr hl1)
    nlinarith only [hm,hb,hs]
  have hRE : y1*z1+y2*z2=y1^2+y2^2 := by
    have hb := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hl1.le)
    by_contra hn
    have hs := mul_lt_mul_of_pos_left (lt_of_le_of_ne hR hn) hl
    nlinarith only [hm,hb,hs]
  have hq : 0<(x1-z1)^2+(x2-z2)^2 := by
    rcases hneq with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  have e1 : x1-y1=l*(x1-z1) := by rw [h1]; ring
  have e2 : x2-y2=l*(x2-z2) := by rw [h2]; ring
  have e3 : z1-y1= -(1-l)*(x1-z1) := by rw [h1]; ring
  have e4 : z2-y2= -(1-l)*(x2-z2) := by rw [h2]; ring
  have he : (x1-y1)*(z1-y1)+(x2-y2)*(z2-y2)=
      -(l*(1-l))*((x1-z1)^2+(x2-z2)^2) := by rw [e1,e2,e3,e4]; ring
  have hp := mul_pos (mul_pos hl (sub_pos.mpr hl1)) hq
  exact ⟨hLE,hRE,by nlinarith only [hLE,hRE,he,hp]⟩

/-- A strict affine middle of an ordered actual true contact is impossible
under radial support: its outer dot is smaller, contrary to the literal
ordered route triangle product. -/
private theorem radial_middle_ordered_contact_impossible
    (x1 x2 y1 y2 z1 z2 l t A B C U V W a b c : ℝ)
    (hl : 0<l) (hl1 : l<1)
    (h1 : y1=(1-l)*x1+l*z1) (h2 : y2=(1-l)*x2+l*z2)
    (hneq : x1≠z1 ∨ x2≠z2)
    (hL : y1*x1+y2*x2≤y1^2+y2^2)
    (hR : y1*z1+y2*z2≤y1^2+y2^2)
    (ht : 0<t) (ht1 : t<1)
    (qAB : LiteralPricedPair t A U V a b)
    (qBC : LiteralPricedPair t B V W b c)
    (qAC : LiteralPricedPair t C U W a c)
    (hUV : V≤U) (hVW : W≤V)
    (hA : A=1+(y1*x1+y2*x2)) (hC : C=1+(x1*z1+x2*z2)) : False := by
  have hm := radial_middle_dot x1 x2 y1 y2 z1 z2 l hl hl1 h1 h2 hneq hL hR
  have ho := ordered_route_constraints ht ht1 qAB qBC qAC hUV hVW
  linarith [hm.1,hm.2.2,ho.1]

private theorem contact_h_le {t C U V a b : ℝ} (ht : 0<t)
    (q : LiteralPricedPair t C U V a b) (hUV : V≤U) : a≤b := by
  have he := price_gauge_order (pricedContact_of_literal q ht) ht hUV
  have hl := mul_le_mul_of_nonneg_right q.Cfloor q.hpos.le
  exact le_of_mul_le_mul_left (by linarith : t*a≤t*b) ht

private theorem actual_projection_affine
    {t C U V a b d : ℝ} (ht : 0<t)
    (q : LiteralPricedPair t C U V a b) (hUV : V≤U) (hC : C=1+d) :
    d=(t/a)*b-1 := by
  have he := price_gauge_order (pricedContact_of_literal q ht) ht hUV
  rw [hC] at he
  have hn := q.hpos.ne'
  field_simp [hn]
  nlinarith only [he]

/-- Five ordered planar features cannot lie in a true contact if the
first two projections are independent, the last three features are
distinct, and their actual radial supports hold. All affine projection
identities are derived from the literal directed route contacts. -/
theorem five_planar_contact_impossible
    (u1 u2 v1 v2 x1 x2 y1 y2 z1 z2
     t C13 C14 C15 C23 C24 C25 C34 C45 C35
     W1 W2 W3 W4 W5 h1 h2 h3 h4 h5 : ℝ)
    (ht : 0<t) (ht1 : t<1) (hdet : u1*v2-u2*v1≠0)
    (hxy : x1≠y1 ∨ x2≠y2) (hyz : y1≠z1 ∨ y2≠z2)
    (hxz : x1≠z1 ∨ x2≠z2)
    (h12 : W2≤W1) (h23 : W3≤W2) (h34 : W4≤W3) (h45 : W5≤W4)
    (q13 : LiteralPricedPair t C13 W1 W3 h1 h3)
    (q14 : LiteralPricedPair t C14 W1 W4 h1 h4)
    (q15 : LiteralPricedPair t C15 W1 W5 h1 h5)
    (q23 : LiteralPricedPair t C23 W2 W3 h2 h3)
    (q24 : LiteralPricedPair t C24 W2 W4 h2 h4)
    (q25 : LiteralPricedPair t C25 W2 W5 h2 h5)
    (q34 : LiteralPricedPair t C34 W3 W4 h3 h4)
    (q45 : LiteralPricedPair t C45 W4 W5 h4 h5)
    (q35 : LiteralPricedPair t C35 W3 W5 h3 h5)
    (e13 : C13=1+(u1*x1+u2*x2)) (e14 : C14=1+(u1*y1+u2*y2))
    (e15 : C15=1+(u1*z1+u2*z2)) (e23 : C23=1+(v1*x1+v2*x2))
    (e24 : C24=1+(v1*y1+v2*y2)) (e25 : C25=1+(v1*z1+v2*z2))
    (e34 : C34=1+(y1*x1+y2*x2)) (e35 : C35=1+(x1*z1+x2*z2))
    (radL : y1*x1+y2*x2≤y1^2+y2^2)
    (radR : y1*z1+y2*z2≤y1^2+y2^2) : False := by
  have p13 := actual_projection_affine ht q13 (le_trans h23 h12) e13
  have p14 := actual_projection_affine ht q14 (le_trans h34 (le_trans h23 h12)) e14
  have p15 := actual_projection_affine ht q15 (le_trans h45 (le_trans h34 (le_trans h23 h12))) e15
  have p23 := actual_projection_affine ht q23 h23 e23
  have p24 := actual_projection_affine ht q24 (le_trans h34 h23) e24
  have p25 := actual_projection_affine ht q25 (le_trans h45 (le_trans h34 h23)) e25
  have h3le := contact_h_le ht q34 h34
  have h4le := contact_h_le ht q45 h45
  have h3lt : h3<h4 := by
    by_contra hn
    have he : h3=h4 := le_antisymm h3le (le_of_not_gt hn)
    have hp := planar_projection_injective u1 u2 v1 v2 x1 x2 y1 y2 hdet
      (by rw [p13,p14,he]) (by rw [p23,p24,he])
    exact hxy.elim (fun h => h hp.1) (fun h => h hp.2)
  have h4lt : h4<h5 := by
    by_contra hn
    have he : h4=h5 := le_antisymm h4le (le_of_not_gt hn)
    have hp := planar_projection_injective u1 u2 v1 v2 y1 y2 z1 z2 hdet
      (by rw [p14,p15,he]) (by rw [p24,p25,he])
    exact hyz.elim (fun h => h hp.1) (fun h => h hp.2)
  let l := (h4-h3)/(h5-h3)
  have hden : 0<h5-h3 := sub_pos.mpr (lt_trans h3lt h4lt)
  have hl : 0<l := div_pos (sub_pos.mpr h3lt) hden
  have hl1 : l<1 := (div_lt_one hden).mpr (by linarith)
  have hm : h4=(1-l)*h3+l*h5 := by
    dsimp [l]
    field_simp [hden.ne']
    ring
  have hp := affine_projection_middle u1 u2 v1 v2 x1 x2 y1 y2 z1 z2
    h3 h4 h5 (t/h1) (-1) (t/h2) (-1) l hdet hm
    (by simpa only [sub_eq_add_neg] using p13) (by simpa only [sub_eq_add_neg] using p14) (by simpa only [sub_eq_add_neg] using p15)
    (by simpa only [sub_eq_add_neg] using p23) (by simpa only [sub_eq_add_neg] using p24) (by simpa only [sub_eq_add_neg] using p25)
  exact radial_middle_ordered_contact_impossible x1 x2 y1 y2 z1 z2 l
    t C34 C45 C35 W3 W4 W5 h3 h4 h5 hl hl1 hp.1 hp.2 hxz radL radR
    ht ht1 q34 q45 q35 h34 h45 e34 e35

private theorem contact_coeff_upper {t C U V h j : ℝ} (ht : 0<t)
    (q : PricedContact t C U V h j) (hh : h≤j) : t*j=C*h := by
  rcases q.contact with ⟨he,hg⟩ | ⟨_,_,_,he⟩ | ⟨hC,_,_,he⟩
  · rw [he,hg]
  · exact he
  · have hl := mul_le_mul_of_nonneg_left hh ht.le
    have hs := mul_lt_mul_of_pos_right hC q.jpos
    linarith only [he,hl,hs]

private theorem contact_coeff_lower {t C U V h j : ℝ} (ht : 0<t)
    (q : PricedContact t C U V h j) (hh : j≤h) : t*h=C*j := by
  rcases q.contact with ⟨he,hg⟩ | ⟨hC,_,_,he⟩ | ⟨_,_,_,he⟩
  · rw [he,hg]
  · have hl := mul_le_mul_of_nonneg_left hh ht.le
    have hs := mul_lt_mul_of_pos_right hC q.hpos
    linarith only [he,hl,hs]
  · exact he

/-- Two co-supported labels of equal gauge have equal symmetric cross
coefficients to any common co-supported third label. -/
private theorem equal_gauge_common_coeff {t A B U V W h j : ℝ} (ht : 0<t)
    (qA : LiteralPricedPair t A U W h j)
    (qB : LiteralPricedPair t B V W h j) : A=B := by
  rcases le_total h j with hh | hh
  · have hA := contact_coeff_upper ht (pricedContact_of_literal qA ht) hh
    have hB := contact_coeff_upper ht (pricedContact_of_literal qB ht) hh
    exact mul_right_cancel₀ qA.hpos.ne' (hA.symm.trans hB)
  · have hA := contact_coeff_lower ht (pricedContact_of_literal qA ht) hh
    have hB := contact_coeff_lower ht (pricedContact_of_literal qB ht) hh
    exact mul_right_cancel₀ qA.jpos.ne' (hA.symm.trans hB)

/-- A floor pair in a planar true contact with two other independent
features must actually be the same feature. Thus four distinct axes
cannot contain a floor pair. -/
theorem four_distinct_features_floor_impossible
    (x1 x2 y1 y2 u1 u2 v1 v2 t A B C D U V R S h j k l : ℝ)
    (ht : 0<t) (hdet : u1*v2-u2*v1≠0)
    (hxy : x1≠y1 ∨ x2≠y2)
    (qXY : LiteralPricedPair t t U V h j)
    (qXU : LiteralPricedPair t A U R h k)
    (qYU : LiteralPricedPair t B V R j k)
    (qXV : LiteralPricedPair t C U S h l)
    (qYV : LiteralPricedPair t D V S j l)
    (hA : A=1+(u1*x1+u2*x2)) (hB : B=1+(u1*y1+u2*y2))
    (hC : C=1+(v1*x1+v2*x2)) (hD : D=1+(v1*y1+v2*y2)) : False := by
  have hj : h=j := by
    rcases (pricedContact_of_literal qXY ht).contact with ⟨_,he⟩ | ⟨hh,_,_,_⟩ | ⟨hh,_,_,_⟩
    · exact he
    · exact False.elim ((lt_irrefl t) hh)
    · exact False.elim ((lt_irrefl t) hh)
  subst j
  have heU := equal_gauge_common_coeff ht qXU qYU
  have heV := equal_gauge_common_coeff ht qXV qYV
  have he := planar_projection_injective u1 u2 v1 v2 x1 x2 y1 y2 hdet
    (by linarith) (by linarith)
  exact hxy.elim (fun hne => hne he.1) (fun hne => hne he.2)

/-- Ordered literal contacts on four distinct gauge levels force a
strictly positive separated cross Gram determinant. -/
theorem ordered_cross_determinant_positive
    {t A B C D W1 W2 W3 W4 h1 h2 h3 h4 : ℝ}
    (ht : 0<t) (h12 : h1<h2) (h34 : h3<h4)
    (hW12 : W2≤W1) (hW23 : W3≤W2) (hW34 : W4≤W3)
    (q13 : LiteralPricedPair t A W1 W3 h1 h3)
    (q14 : LiteralPricedPair t B W1 W4 h1 h4)
    (q23 : LiteralPricedPair t C W2 W3 h2 h3)
    (q24 : LiteralPricedPair t D W2 W4 h2 h4) :
    0<(A-1)*(D-1)-(B-1)*(C-1) := by
  have p13 := actual_projection_affine ht q13 (le_trans hW23 hW12) (d:=A-1) (by ring)
  have p14 := actual_projection_affine ht q14 (le_trans hW34 (le_trans hW23 hW12)) (d:=B-1) (by ring)
  have p23 := actual_projection_affine ht q23 hW23 (d:=C-1) (by ring)
  have p24 := actual_projection_affine ht q24 (le_trans hW34 hW23) (d:=D-1) (by ring)
  have hdiv : t/h2<t/h1 :=
    (div_lt_div_iff_of_pos_left ht q23.hpos q13.hpos).mpr h12
  calc
    0 < (t/h1-t/h2)*(h4-h3) := mul_pos (sub_pos.mpr hdiv) (sub_pos.mpr h34)
    _ = _ := by rw [p13,p14,p23,p24]; ring

/-- Two inner coefficients at least one force the ordered outer true
contact coefficient to reach the reciprocal-floor threshold. -/
theorem ordered_triangle_high
    {t A B C U V W a b c : ℝ} (ht : 0<t)
    (qAB : LiteralPricedPair t A U V a b)
    (qBC : LiteralPricedPair t B V W b c)
    (qAC : LiteralPricedPair t C U W a c)
    (hUV : V≤U) (hVW : W≤V) (ha : 1≤A) (hb : 1≤B) :
    1/t≤C := by
  have he := ordered_route_product ht qAB qBC qAC hUV hVW
  have hp : 1≤A*B := by simpa using mul_le_mul ha hb zero_le_one (le_trans zero_le_one ha)
  exact (div_le_iff₀ ht).mpr (by simpa [mul_comm C t] using he ▸ hp)

/-- Reciprocal opposing positive dot pairs cannot both attain the
reciprocal-floor threshold. The input strict product follows from the
reciprocal magnitudes and distinct axis cosine. -/
theorem reciprocal_high_exclusive (t x y : ℝ) (ht : 0<t) (ht1 : t<1)
    (hx : 0<x) (hy : 0<y) (hprod : x*y<(1-t)^2) :
    1+x<1/t ∨ 1+y<1/t := by
  by_contra h
  have hA : 1/t≤1+x := le_of_not_gt (fun hA => h (Or.inl hA))
  have hB : 1/t≤1+y := le_of_not_gt (fun hB => h (Or.inr hB))
  have hAx := (div_le_iff₀ ht).mp hA
  have hBy := (div_le_iff₀ ht).mp hB
  have htx := mul_lt_mul_of_pos_right ht1 hx
  have hty := mul_lt_mul_of_pos_right ht1 hy
  have hdX : 1-t<x := by nlinarith only [hAx,htx]
  have hdY : 1-t<y := by nlinarith only [hBy,hty]
  have hp := mul_lt_mul hdX hdY.le (sub_pos.mpr ht1) hx.le
  nlinarith only [hp,hprod]

/-- Acute rays ordered on the same semicircle: reciprocal floor support
forces the nearer dot to be strictly larger. The cosine addition identity
is supplied in exact scalar form. -/
theorem reciprocal_acute_dot_monotone
    (delta U V W ca sa cg sg cb q : ℝ)
    (hdelta : 0<delta) (hU : 0<U) (hV : 0<V) (hW : 0<W)
    (hca : 0≤ca) (hsa : 0<sa) (hsg : 0<sg)
    (hangle : cb=ca*cg-sa*sg)
    (hfloor : -delta≤q) (hrec : V^2*q= -delta*(V*W*cg)) :
    U*W*cb<U*V*ca := by
  have hr := D5.S3.Quantum.Recovery.Projection.ReciprocalFloorAdjacency.reciprocal_radial_bound
    delta (V^2) (V*W*cg) q hdelta (by positivity) hfloor hrec
  have hWV : W*cg≤V := le_of_mul_le_mul_left (by nlinarith only [hr] : V*(W*cg)≤V*V) hV
  have hcb : cb<ca*cg := by nlinarith only [hangle,mul_pos hsa hsg]
  calc
    _ < U*W*(ca*cg) := mul_lt_mul_of_pos_left hcb (mul_pos hU hW)
    _ = (U*ca)*(W*cg) := by ring
    _ ≤ (U*ca)*V := mul_le_mul_of_nonneg_left hWV (mul_nonneg hU.le hca)
    _ = _ := by ring

/-- Obtuse rays ordered on the same semicircle: using positive absolute
cosines ca and cb, reciprocal floor support forces the farther negative
dot to be strictly smaller. -/
theorem reciprocal_obtuse_dot_monotone
    (delta U V W ca cb sb cg sg q : ℝ)
    (hdelta : 0<delta) (hU : 0<U) (hV : 0<V) (hW : 0<W)
    (hcb : 0≤cb) (hsb : 0<sb) (hsg : 0<sg)
    (hangle : ca=cb*cg-sb*sg)
    (hfloor : -delta≤q) (hrec : W^2*q= -delta*(W*V*cg)) :
    U*V*ca<U*W*cb := by
  have hr := D5.S3.Quantum.Recovery.Projection.ReciprocalFloorAdjacency.reciprocal_radial_bound
    delta (W^2) (W*V*cg) q hdelta (by positivity) hfloor hrec
  have hVW : V*cg≤W := le_of_mul_le_mul_left (by nlinarith only [hr] : W*(V*cg)≤W*W) hW
  have hca : ca<cb*cg := by nlinarith only [hangle,mul_pos hsb hsg]
  calc
    _ < U*V*(cb*cg) := mul_lt_mul_of_pos_left hca (mul_pos hU hV)
    _ = (U*cb)*(V*cg) := by ring
    _ ≤ (U*cb)*W := mul_le_mul_of_nonneg_left hVW (mul_nonneg hU.le hcb)
    _ = _ := by ring

end D5.S3.Quantum.Recovery.Projection.ReciprocalPlanarAtomArity
