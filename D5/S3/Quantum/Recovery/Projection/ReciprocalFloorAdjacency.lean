/- GID: D5/S3/Quantum/Recovery/Projection/ReciprocalFloorAdjacency
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/ReciprocalFloorAdjacency
   mirror-E: none(waiver:exact-floor-ray-adjacency)
   anchors: []
   utility: none
   digest: Reciprocal radial support and floor-cone adjacency obstruction. -/
import D5.S3.Quantum.Recovery.Projection.OrderedGaugeTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace D5.S3.Quantum.Recovery.Projection.ReciprocalFloorAdjacency

open D5.S3.Quantum.Recovery.Projection.ReciprocalPriceOrder
open D5.S3.Quantum.Recovery.Projection.OrderedGaugeTriangle

/-- The floor bound on the reciprocal opposite gives radial support.
Here g is the squared norm, d the original dot and q the opposite dot. -/
theorem reciprocal_radial_bound (delta g d q : ℝ)
    (hd : 0<delta) (hg : 0<g) (hfloor : -delta≤q)
    (hrec : g*q= -delta*d) : d≤g := by
  have hm := mul_le_mul_of_nonneg_left hfloor hg.le
  have hh : delta*d≤delta*g := by linarith only [hm,hrec]
  exact le_of_mul_le_mul_left hh hd

private theorem radial_cone_impossible (g h a b : ℝ)
    (hg : 0<g) (hh : 0<h) (ha : 0<a) (hb : 0<b)
    (hy : (a+b)*g≤g)
    (hx : (a+b)*g+a*h≤(a+b)^2*g+a^2*h) : False := by
  have hp : a+b≤1 := le_of_mul_le_mul_right (by simpa using hy) hg
  have hpa : a<1 := by linarith
  have hn1 : 0≤(a+b)*(1-(a+b))*g :=
    mul_nonneg (mul_nonneg (add_pos ha hb).le (sub_nonneg.mpr hp)) hg.le
  have hn2 : 0<a*(1-a)*h :=
    mul_pos (mul_pos ha (sub_pos.mpr hpa)) hh
  nlinarith only [hx,hn1,hn2]

/-- A positive conic intermediate feature between the two radial floor
rays violates reciprocal floor bounds. In orthogonal coordinates y,z,
u=y+z, g=||y||², h=||z||² and x=a*u+b*y. The two reciprocal dot identities
supply the radial support inequalities, rather than assuming them. -/
theorem reciprocal_floor_cone_impossible
    (delta g h a b qY qX : ℝ)
    (hdelta : 0<delta) (hg : 0<g) (hh : 0<h) (ha : 0<a) (hb : 0<b)
    (hYfloor : -delta≤qY) (hXfloor : -delta≤qX)
    (hYrec : g*qY= -delta*((a+b)*g))
    (hXrec : ((a+b)^2*g+a^2*h)*qX= -delta*((a+b)*g+a*h)) :
    False := by
  have hxg : 0<(a+b)^2*g+a^2*h := by positivity
  have hy := reciprocal_radial_bound delta g ((a+b)*g) qY
    hdelta hg hYfloor hYrec
  have hx := reciprocal_radial_bound delta ((a+b)^2*g+a^2*h)
    ((a+b)*g+a*h) qX hdelta hxg hXfloor hXrec
  exact radial_cone_impossible g h a b hg hh ha hb hy hx

/-- An inner true route triangle coefficient at the floor makes the
outer coefficient equal to the other inner coefficient. -/
theorem ordered_route_floor_identity
    {t A B C U V W a b c : ℝ} (ht : 0<t)
    (qAB : LiteralPricedPair t A U V a b)
    (qBC : LiteralPricedPair t B V W b c)
    (qAC : LiteralPricedPair t C U W a c)
    (hUV : V≤U) (hVW : W≤V) :
    (A=t → C=B) ∧ (B=t → C=A) := by
  have he := ordered_route_product ht qAB qBC qAC hUV hVW
  constructor
  · intro h
    rw [h] at he
    exact mul_left_cancel₀ ht.ne' he
  · intro h
    rw [h,mul_comm A t] at he
    exact mul_left_cancel₀ ht.ne' he

/-- If the outer true route triangle coefficient equals the floor then
both inner coefficients equal the floor. -/
theorem ordered_outer_floor_iff
    {t A B C U V W a b c : ℝ} (ht : 0<t) (ht1 : t<1)
    (qAB : LiteralPricedPair t A U V a b)
    (qBC : LiteralPricedPair t B V W b c)
    (qAC : LiteralPricedPair t C U W a c)
    (hUV : V≤U) (hVW : W≤V) :
    C=t ↔ A=t ∧ B=t := by
  constructor
  · intro h
    have hc := ordered_route_constraints ht ht1 qAB qBC qAC hUV hVW
    exact ⟨le_antisymm (by simpa [h] using hc.1) qAB.Cfloor,
      le_antisymm (by simpa [h] using hc.2.1) qBC.Cfloor⟩
  · intro h
    exact (ordered_route_floor_identity ht qAB qBC qAC hUV hVW).1 h.1 |>.trans h.2

end D5.S3.Quantum.Recovery.Projection.ReciprocalFloorAdjacency
