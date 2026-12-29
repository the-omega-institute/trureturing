/- GID: D5/S3/Quantum/Recovery/Projection/PhysicalTwoLevelEdge
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/PhysicalTwoLevelEdge
   mirror-E: none(waiver:physical-two-level-edge-obstruction)
   anchors: []
   utility: none
   digest: Actual source cap and literal ordered triangle exclude high edge contacts at large two-level ratio. -/
import D5.S3.Quantum.Recovery.Projection.ReciprocalPlanarAtomArity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace D5.S3.Quantum.Recovery.Projection.PhysicalTwoLevelEdge
open D5.S3.Quantum.Recovery.Projection.ReciprocalPriceOrder
open D5.S3.Quantum.Recovery.Projection.OrderedGaugeTriangle

private theorem high_edge_threshold
    {t R2 c s W0 W2 h0 h2 : ℝ}
    (ht : 0<t) (ht1 : t<1) (htHalf : (1/2:ℝ)≤t)
    (hs : 0<s) (hs2 : s^2=3) (hR : 2<R2) (hc : s/2<c)
    (q : LiteralPricedPair t (1+(1-t)*R2*c) W0 W2 h0 h2)
    (hp : W2≤W0)
    (hk : 1≤q.k) (hni : 1≤q.nI) (hnj : 1≤q.nJ)
    (hcap : q.k*q.nI*(q.M-t)+q.nJ*min q.nJ q.k*((1-t)*(1+R2))≤1) :
    s/2<t := by
  have hd := sub_pos.mpr ht1
  have hSc : 0<c := by linarith only [hs,hc]
  have hRc : s<R2*c := by
    have h := mul_lt_mul_of_pos_right hR hSc
    linarith only [h,hc]
  have hC : t<1+(1-t)*R2*c := by
    have hh := mul_pos hd (mul_pos (lt_trans (by norm_num : (0:ℝ)<2) hR) hSc)
    linarith only [ht1,hh]
  let qp := pricedContact_of_literal q ht
  have hG := price_gauge_order qp ht hp
  have hN : q.N=t := by
    rcases q.oneFloor with hm|hn
    · have hM := q.mismatchM
      rw [hm] at hM
      have hh : t^2*h0=(1+(1-t)*R2*c)^2*h0 := by
        calc
          _ = t*(t*h0) := by ring
          _ = t*((1+(1-t)*R2*c)*h2) := by rw [hM]
          _ = (1+(1-t)*R2*c)*(t*h2) := by ring
          _ = _ := by rw [hG]; ring
      have he := mul_right_cancel₀ q.hpos.ne' hh
      have hhpos := mul_pos (sub_pos.mpr hC) (add_pos (lt_trans ht hC) ht)
      nlinarith only [he,hhpos]
    · exact hn
  have hC2 : (1+(1-t)*R2*c)^2=t*q.M := by
    have hp' := q.symmetricProduct
    rw [hN] at hp'
    nlinarith only [hp']
  have hcost1 : 1≤q.k*q.nI := by
    have h := mul_le_mul hk hni zero_le_one (le_trans zero_le_one hk)
    simpa using h
  have hmin : 1≤min q.nJ q.k := le_min hnj hk
  have hcost2 : 1≤q.nJ*min q.nJ q.k := by
    have h := mul_le_mul hnj hmin zero_le_one (le_trans zero_le_one hnj)
    simpa using h
  have hB : 0≤q.M-t := sub_nonneg.mpr q.Mfloor
  have hOwn : 0≤(1-t)*(1+R2) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hcost1 hB
  have h2 := mul_le_mul_of_nonneg_right hcost2 hOwn
  have hM : q.M≤2*t-(1-t)*R2 := by linarith only [h1,h2,hcap]
  have hM2 := mul_le_mul_of_nonneg_left hM ht.le
  have hRmul := mul_lt_mul_of_pos_left hR hd
  have hRmul2 := mul_lt_mul_of_pos_left hRmul ht
  have hupper : (1+(1-t)*R2*c)^2<t*(4*t-2) := by nlinarith only [hC2,hM2,hRmul2]
  have hlow : 1+(1-t)*s < 1+(1-t)*R2*c := by
    nlinarith only [mul_lt_mul_of_pos_left hRc hd]
  by_contra hn
  have htS : t≤s/2 := le_of_not_gt hn
  have hbase : s-1/2≤1+(1-t)*s := by
    have hh := mul_le_mul_of_nonneg_right htS hs.le
    nlinarith only [hh,hs2]
  have hpbase : 0<s-1/2 := by nlinarith only [hs,hs2,sq_nonneg (s-1/2)]
  have hlt : s-1/2<1+(1-t)*R2*c := lt_of_le_of_lt hbase hlow
  have hsq : (s-1/2)^2<(1+(1-t)*R2*c)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hlt) (add_pos (lt_trans hpbase hlt) hpbase)]
  have hprod : t*(4*t-2)≤s/2*(2*s-2) :=
    mul_le_mul htS (by linarith only [htS]) (by linarith only [htHalf]) (by linarith only [hs])
  nlinarith only [hsq,hupper,hprod,hs2]

/-- A physical high endpoint edge cannot have a low intermediate whose
two normalized gains satisfy the three-ray small bound or the one-low
four-ray bound. The same actual endpoint route supplies the physical
source cap and the ordered triangle; angular geometry supplies the
explicit normalized gain bounds. -/
theorem literal_high_edge_low_triangle_impossible
    {t R2 c s A B W0 W1 W2 h0 h1 h2 : ℝ}
    (ht : 0<t) (ht1 : t<1) (htHalf : (1/2:ℝ)≤t)
    (hs : 0<s) (hs2 : s^2=3) (hR : 2<R2) (hc : s/2<c)
    (hB : 0≤B)
    (hsmall : (A≤1/4 ∧ B≤1/4) ∨ (A≤1 ∧ B≤3/2) ∨ (A≤3/2 ∧ B≤1))
    (q01 : LiteralPricedPair t (t+(1-t)*A) W0 W1 h0 h1)
    (q12 : LiteralPricedPair t (t+(1-t)*B) W1 W2 h1 h2)
    (q02 : LiteralPricedPair t (1+(1-t)*R2*c) W0 W2 h0 h2)
    (hp1 : W1≤W0) (hp2 : W2≤W1)
    (hk : 1≤q02.k) (hni : 1≤q02.nI) (hnj : 1≤q02.nJ)
    (hcap : q02.k*q02.nI*(q02.M-t)+q02.nJ*min q02.nJ q02.k*((1-t)*(1+R2))≤1) : False := by
  have hhigh := high_edge_threshold ht ht1 htHalf hs hs2 hR hc q02 (le_trans hp2 hp1) hk hni hnj hcap
  have h := ordered_route_product ht q01 q12 q02 hp1 hp2
  have hd := sub_pos.mpr ht1
  have hzero : (1-t)*(t*(1+R2*c)-t*(A+B)-(1-t)*A*B)=0 := by
    calc
      _ = t*(1+(1-t)*R2*c)-(t+(1-t)*A)*(t+(1-t)*B) := by ring
      _ = 0 := sub_eq_zero.mpr h
  have he := (mul_eq_zero.mp hzero).resolve_left hd.ne'
  have hsum : A+B≤5/2 := by
    rcases hsmall with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;> linarith only [ha,hb]
  have hprod : A*B≤3/2 := by
    rcases hsmall with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
    · have hh := mul_le_mul ha hb hB (by norm_num : (0:ℝ)≤1/4)
      linarith only [hh]
    · simpa using mul_le_mul ha hb hB zero_le_one
    · simpa using mul_le_mul ha hb hB (by norm_num : (0:ℝ)≤3/2)
  have hu := mul_le_mul_of_nonneg_left hsum ht.le
  have hv := mul_le_mul_of_nonneg_left hprod hd.le
  have hRc : s<R2*c := by
    have hSc : 0<c := by linarith only [hs,hc]
    have hm := mul_lt_mul_of_pos_right hR hSc
    linarith only [hm,hc]
  have hgt := mul_lt_mul_of_pos_left hRc ht
  have hgt2 := mul_lt_mul_of_pos_right hhigh hs
  nlinarith only [he,hu,hv,hgt,hgt2,hs2]

/-- Two low intermediates with reversed cross coefficients cannot coexist
in the actual ordered four-contact. The edge-arc directional geometry
supplies the two strict cross inequalities. -/
theorem literal_two_low_cross_order_impossible
    {t A B C D E W0 W1 W2 W3 h0 h1 h2 h3 : ℝ}
    (ht : 0<t) (hAC : A<C) (hDE : E<D)
    (q01 : LiteralPricedPair t A W0 W1 h0 h1)
    (q12 : LiteralPricedPair t B W1 W2 h1 h2)
    (q23 : LiteralPricedPair t C W2 W3 h2 h3)
    (q02 : LiteralPricedPair t D W0 W2 h0 h2)
    (q13 : LiteralPricedPair t E W1 W3 h1 h3)
    (hp1 : W1≤W0) (hp2 : W2≤W1) (hp3 : W3≤W2) : False := by
  have h1 := ordered_route_product ht q01 q12 q02 hp1 hp2
  have h2 := ordered_route_product ht q12 q23 q13 hp2 hp3
  have hpB := lt_of_lt_of_le ht q12.Cfloor
  have hlt1 := mul_lt_mul_of_pos_right hAC hpB
  have hlt2 := mul_lt_mul_of_pos_left hDE ht
  nlinarith only [h1,h2,hlt1,hlt2]

end D5.S3.Quantum.Recovery.Projection.PhysicalTwoLevelEdge
