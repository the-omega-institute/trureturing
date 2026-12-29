/- GID: D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/UnequalRadiusContact
   mirror-E: none(waiver:unequal-radius-literal-contact)
   anchors: []
   utility: none
   digest: Literal adjacent radial bound, small normalized triangle and reciprocal-level contact uniqueness. -/
import D5.S3.Quantum.Recovery.Projection.ReciprocalPlanarAtomArity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace D5.S3.Quantum.Recovery.Projection.UnequalRadiusContact
open D5.S3.Quantum.Recovery.Projection.ReciprocalPriceOrder
open D5.S3.Quantum.Recovery.Projection.OrderedGaugeTriangle

/-- Actual strict four-ray ordered endpoint gains and reciprocal radial
support give the normalized incident radius inequality. The angular
adjacency theorem supplies the four-ray ordered contact. -/
theorem literal_incident_radius_bound
    {t R P c A B C D W0 W1 W2 W3 h0 h1 h2 h3 : ℝ}
    (ht : 0<t) (ht1 : t<1) (hR : 0<R) (hc : 0<c) (hRad : R*c≤P)
    (hA : A<1) (hB : B<1) (hC : C<1)
    (q01 : LiteralPricedPair t A W0 W1 h0 h1)
    (q12 : LiteralPricedPair t B W1 W2 h1 h2)
    (q23 : LiteralPricedPair t C W2 W3 h2 h3)
    (q02 : LiteralPricedPair t D W0 W2 h0 h2)
    (q03 : LiteralPricedPair t (1+(1-t)*R*P*c) W0 W3 h0 h3)
    (hp1 : W1≤W0) (hp2 : W2≤W1) (hp3 : W3≤W2) :
    t^2*R^2*c^2<1+t := by
  have e1 := ordered_route_product ht q01 q12 q02 hp1 hp2
  have e2 := ordered_route_product ht q02 q23 q03 (le_trans hp2 hp1) hp3
  have he : t^2*(1+(1-t)*R*P*c)=A*B*C := by
    calc
      _ = t*(t*(1+(1-t)*R*P*c)) := by ring
      _ = t*(D*C) := by rw [e2]
      _ = (t*D)*C := by ring
      _ = _ := by rw [e1]
  have ha0 := lt_of_lt_of_le ht q01.Cfloor
  have hb0 := lt_of_lt_of_le ht q12.Cfloor
  have hc0 := lt_of_lt_of_le ht q23.Cfloor
  have hAB : A*B<1 := by
    have h := mul_lt_mul_of_pos_right hA hb0
    linarith only [h,hB]
  have hABC : A*B*C<1 := by
    have h := mul_lt_mul_of_pos_right hAB hc0
    linarith only [h,hC]
  have hd := sub_pos.mpr ht1
  have hrp : R^2*c^2≤R*P*c := by
    have h := mul_le_mul_of_nonneg_left hRad (mul_nonneg hR.le hc.le)
    nlinarith only [h]
  have hmul := mul_le_mul_of_nonneg_left hrp (mul_nonneg (sq_nonneg t) hd.le)
  have hpos : (1-t)*(t^2*R^2*c^2-(1+t))<0 := by
    nlinarith only [he,hABC,hmul]
  exact (sub_neg.mp (by
    by_contra hn
    have := mul_nonneg hd.le (le_of_not_gt hn)
    linarith only [this,hpos] : t^2*R^2*c^2-(1+t)<0))

/-- When both normalized gains to a genuine intermediate are at most
sqrt(t)/2, the actual ordered endpoint cannot have positive dot.
The small opposite-sector geometric estimate supplies these hypotheses. -/
theorem literal_small_normalized_triangle_impossible
    {t u A B E W0 W1 W2 h0 h1 h2 : ℝ}
    (ht : 0<t) (ht1 : t<1) (hu : 0<u) (hu2 : u^2=t)
    (hB : 0≤B) (hA1 : A≤u/2) (hB1 : B≤u/2) (hE : 1<E)
    (q01 : LiteralPricedPair t (t+(1-t)*A) W0 W1 h0 h1)
    (q12 : LiteralPricedPair t (t+(1-t)*B) W1 W2 h1 h2)
    (q02 : LiteralPricedPair t (t+(1-t)*E) W0 W2 h0 h2)
    (hp1 : W1≤W0) (hp2 : W2≤W1) : False := by
  have h := ordered_route_product ht q01 q12 q02 hp1 hp2
  have hd := sub_pos.mpr ht1
  have hzero : (1-t)*(t*E-t*(A+B)-(1-t)*A*B)=0 := by
    calc
      _ = t*(t+(1-t)*E)-(t+(1-t)*A)*(t+(1-t)*B) := by ring
      _ = 0 := sub_eq_zero.mpr h
  have he := (mul_eq_zero.mp hzero).resolve_left hd.ne'
  have hA2 : A*B≤t/4 := by
    have hh := mul_le_mul hA1 hB1 hB (by linarith only [hu] : 0≤u/2)
    nlinarith only [hh,hu2]
  have hsum : A+B≤u := by linarith only [hA1,hB1]
  have hprod := mul_le_mul_of_nonneg_left hA2 hd.le
  have htsum := mul_le_mul_of_nonneg_left hsum ht.le
  have hbound : t*E≤t*(u+(1-t)/4) := by nlinarith only [he,hprod,htsum]
  have hU1 : u<1 := by nlinarith only [hu2,ht1,sq_nonneg (u-1)]
  have hsmall : u+(1-t)/4<1 := by
    have hh := mul_pos (sub_pos.mpr hU1) (by linarith only [hU1] : 0<3-u)
    nlinarith only [hu2,hh]
  have hlt := mul_lt_mul_of_pos_left hsmall ht
  have hgt := mul_lt_mul_of_pos_left hE ht
  linarith only [hbound,hlt,hgt]

/-- Reflected four-contact chart with reciprocal endpoint/intermediate
squared magnitudes. The product of the two squared norms is delta^2;
the norms need not be equal. Angular and reflection selection is
supplied by the written geometric theorem. -/
structure ReciprocalLevelChart (t gamma : ℝ) where
  s : ℝ
  A : ℝ
  B : ℝ
  X : ℝ
  Y : ℝ
  w0 : ℝ
  w1 : ℝ
  w2 : ℝ
  w3 : ℝ
  h0 : ℝ
  h1 : ℝ
  h2 : ℝ
  h3 : ℝ
  hs : 0<s
  hs1 : s<Real.pi/2
  normProd : (A^2+B^2)*(X^2+Y^2)=(1-t)^2
  firstCos : 1+A*X+B*Y=1-(1-t)*Real.cos s
  crossCos : 1+A*X-B*Y=1-(1-t)*Real.cos (gamma+s)
  endCos : 1+A^2-B^2=1+(A^2+B^2)*Real.cos gamma
  q01 : LiteralPricedPair t (1+A*X+B*Y) w0 w1 h0 h1
  q12 : LiteralPricedPair t (1+X^2-Y^2) w1 w2 h1 h2
  q23 : LiteralPricedPair t (1+A*X+B*Y) w2 w3 h2 h3
  q02 : LiteralPricedPair t (1+A*X-B*Y) w0 w2 h0 h2
  q03 : LiteralPricedPair t (1+A^2-B^2) w0 w3 h0 h3
  order01 : w1≤w0
  order12 : w2≤w1
  order23 : w3≤w2
  strict01 : t<1+A*X+B*Y

private noncomputable def scalarRHS (t c : ℝ) : ℝ :=
  t*(t*((1+c)/(1-c))+(1-t)*(1+c))

private theorem scalarRHS_strict (t c d : ℝ) (ht : 0<t) (ht1 : t<1)
    (hcd : c<d) (hd : d<1) : scalarRHS t c<scalarRHS t d := by
  have hcden : 0<1-c := by linarith only [hcd,hd]
  have hdden : 0<1-d := sub_pos.mpr hd
  have hfrac : (1+c)/(1-c)<(1+d)/(1-d) :=
    (div_lt_div_iff₀ hcden hdden).mpr (by nlinarith only [hcd])
  have h1 := mul_lt_mul_of_pos_left hfrac ht
  have h2 : (1-t)*(1+c)<(1-t)*(1+d) :=
    mul_lt_mul_of_pos_left (by linarith only [hcd]) (sub_pos.mpr ht1)
  unfold scalarRHS
  exact mul_lt_mul_of_pos_left (add_lt_add h1 h2) ht

private theorem level_parity_relation (t u v A B X Y : ℝ)
    (hn : (A^2+B^2)*(X^2+Y^2)=(1-t)^2)
    (h1 : t*u=1+A*X+B*Y) (h2 : t*v=1+X^2-Y^2)
    (h3 : t*u*v=1+A*X-B*Y) (h4 : t*u^2*v=1+A^2-B^2)
    (ht : 0<t) (hu : 1<u) :
    t*(u+1)+(u-1)*v=2 := by
  let g := A^2+B^2
  let h := X^2+Y^2
  have hgh : g*h=(1-t)^2 := hn
  have e1 : g+t*u^2*v-1=2*A^2 := by dsimp [g]; nlinarith only [h4]
  have e2 : h+t*v-1=2*X^2 := by dsimp [h]; nlinarith only [h2]
  have e3 : t*u*(1+v)-2=2*A*X := by nlinarith only [h1,h3]
  have o1 : g-t*u^2*v+1=2*B^2 := by dsimp [g]; nlinarith only [h4]
  have o2 : h-t*v+1=2*Y^2 := by dsimp [h]; nlinarith only [h2]
  have o3 : t*u*(1-v)=2*B*Y := by nlinarith only [h1,h3]
  have he : (g+t*u^2*v-1)*(h+t*v-1)-(t*u*(1+v)-2)^2=0 := by
    rw [e3,e1,e2]; ring
  have ho : (g-t*u^2*v+1)*(h-t*v+1)-t^2*u^2*(1-v)^2=0 := by
    calc
      _ = (g-t*u^2*v+1)*(h-t*v+1)-(t*u*(1-v))^2 := by ring
      _ = 0 := by rw [o3,o1,o2]; ring
  have hs : (-2*t*(u-1))*(t*(u+1)+(u-1)*v-2)=0 := by
    calc
      _ = ((g+t*u^2*v-1)*(h+t*v-1)-(t*u*(1+v)-2)^2)+
          ((g-t*u^2*v+1)*(h-t*v+1)-t^2*u^2*(1-v)^2)-2*(g*h-(1-t)^2) := by ring
      _ = 0 := by rw [he,ho,hgh]; ring
  have hz := (mul_eq_zero.mp hs).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) ht.ne') (sub_ne_zero.mpr hu.ne'))
  linarith only [hz]

private theorem chart_scalar {t gamma : ℝ} (ht : 0<t) (ht1 : t<1)
    (c : ReciprocalLevelChart t gamma) :
    ∃ u v : ℝ, t*u=1-(1-t)*Real.cos c.s ∧
      v=t*(1+Real.cos c.s)/(1-Real.cos c.s) ∧
      t*u^2*v=1+(c.A^2+c.B^2)*Real.cos gamma ∧
      1-(1-t)*Real.cos (gamma+c.s)=scalarRHS t (Real.cos c.s) := by
  let u := (1+c.A*c.X+c.B*c.Y)/t
  let v := (1+c.X^2-c.Y^2)/t
  have h1 : t*u=1+c.A*c.X+c.B*c.Y := by dsimp [u]; field_simp
  have h2 : t*v=1+c.X^2-c.Y^2 := by dsimp [v]; field_simp
  have hu : 1<u := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [h1,c.strict01]
  have hx := ordered_route_product ht c.q01 c.q12 c.q02 c.order01 c.order12
  have hy := ordered_route_product ht c.q02 c.q23 c.q03 (le_trans c.order12 c.order01) c.order23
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
  have hrel := level_parity_relation t u v c.A c.B c.X c.Y c.normProd h1 h2 h3 h4 ht hu
  have hrel' : (u-1)*v=2-(t*u+t) := by nlinarith only [hrel]
  have hc := h1.trans c.firstCos
  have htemp : (1-t)*((1-Real.cos c.s)*v)=(1-t)*(t*(1+Real.cos c.s)) := by
    calc
      _ = (t*u-t)*v := by rw [hc]; ring
      _ = t*((u-1)*v) := by ring
      _ = t*(2-(t*u+t)) := by rw [hrel']
      _ = _ := by rw [hc]; ring
  have hh := mul_left_cancel₀ (sub_pos.mpr ht1).ne' htemp
  have hcs : Real.cos c.s<1 := by
    have hs : c.s∈Set.Icc 0 Real.pi := ⟨c.hs.le,by linarith only [c.hs1,Real.pi_pos]⟩
    have hz : (0:ℝ)∈Set.Icc 0 Real.pi := ⟨le_rfl,Real.pi_pos.le⟩
    simpa using Real.strictAntiOn_cos hz hs c.hs
  have hv : v=t*(1+Real.cos c.s)/(1-Real.cos c.s) := by
    apply (eq_div_iff (sub_pos.mpr hcs).ne').mpr
    simpa [mul_comm] using hh
  have hscalar : 1-(1-t)*Real.cos (gamma+c.s)=scalarRHS t (Real.cos c.s) := by
    calc
      _ = t*u*v := c.crossCos.symm.trans h3.symm
      _ = (1-(1-t)*Real.cos c.s)*(t*(1+Real.cos c.s)/(1-Real.cos c.s)) := by rw [hc,hv]
      _ = _ := by unfold scalarRHS; field_simp; ring
  exact ⟨u,v,hc,hv,h4.trans c.endCos,hscalar⟩

/-- Two actual reflected reciprocal-level four-contact charts with the
same threshold and acute endpoint angle have the same endpoint norm.
In particular the charts cannot exchange unequal reciprocal levels. -/
theorem literal_reciprocal_level_endpoint_norm_unique
    {t gamma : ℝ} (ht : 0<t) (ht1 : t<1) (hg : 0<gamma) (hg1 : gamma<Real.pi/2)
    (c d : ReciprocalLevelChart t gamma) :
    c.A^2+c.B^2=d.A^2+d.B^2 := by
  obtain ⟨u,v,h1,hv,h4,hs⟩ := chart_scalar ht ht1 c
  obtain ⟨U,V,H1,HV,H4,HS⟩ := chart_scalar ht ht1 d
  have hcs : c.s∈Set.Icc 0 Real.pi := ⟨c.hs.le,by linarith only [c.hs1,Real.pi_pos]⟩
  have hds : d.s∈Set.Icc 0 Real.pi := ⟨d.hs.le,by linarith only [d.hs1,Real.pi_pos]⟩
  have hgcs : gamma+c.s∈Set.Icc 0 Real.pi :=
    ⟨by linarith only [hg,c.hs],by linarith only [hg1,c.hs1]⟩
  have hgds : gamma+d.s∈Set.Icc 0 Real.pi :=
    ⟨by linarith only [hg,d.hs],by linarith only [hg1,d.hs1]⟩
  have hc1 : Real.cos c.s<1 := by
    simpa using Real.strictAntiOn_cos (show (0:ℝ)∈Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩) hcs c.hs
  have hd1 : Real.cos d.s<1 := by
    simpa using Real.strictAntiOn_cos (show (0:ℝ)∈Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩) hds d.hs
  have hS : c.s=d.s := by
    rcases lt_trichotomy c.s d.s with hh|hh|hh
    · have hcos := Real.strictAntiOn_cos hcs hds hh
      have hL := Real.strictAntiOn_cos hgcs hgds (by linarith only [hh] : gamma+c.s<gamma+d.s)
      have hR := scalarRHS_strict t (Real.cos d.s) (Real.cos c.s) ht ht1 hcos hc1
      rw [← hs,← HS] at hR
      nlinarith only [hR,mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hL)]
    · exact hh
    · have hcos := Real.strictAntiOn_cos hds hcs hh
      have hL := Real.strictAntiOn_cos hgds hgcs (by linarith only [hh] : gamma+d.s<gamma+c.s)
      have hR := scalarRHS_strict t (Real.cos c.s) (Real.cos d.s) ht ht1 hcos hd1
      rw [← hs,← HS] at hR
      nlinarith only [hR,mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hL)]
  have hU : u=U := mul_left_cancel₀ ht.ne' (by rw [h1,H1,hS])
  have hV : v=V := by rw [hv,HV,hS]
  have hEq : 1+(c.A^2+c.B^2)*Real.cos gamma=1+(d.A^2+d.B^2)*Real.cos gamma := by
    rw [hU,hV] at h4; exact h4.symm.trans H4
  have hpos : 0<Real.cos gamma := by
    have h := Real.strictAntiOn_cos (show gamma∈Set.Icc 0 Real.pi from ⟨hg.le,by linarith only [hg1,Real.pi_pos]⟩)
      (show Real.pi/2∈Set.Icc 0 Real.pi from ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩) hg1
    simpa using h
  apply mul_right_cancel₀ hpos.ne'
  linarith only [hEq]

end D5.S3.Quantum.Recovery.Projection.UnequalRadiusContact
