/- GID: D5/S3/Geometry/Hyperideal/CuspPacking/HoffmanPurcellDecoratedTriangle
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/CuspPacking/HoffmanPurcellDecoratedTriangle
   mirror-E: none(waiver:literal-hyperbolic-horoball-decorations)
   anchors: []
   utility: none
   digest: Shared-edge sector identity and strict local disjointness for exact hyperbolic ideal triangle horoball decorations. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.HoroballPacking
import Mathlib.Tactic.NormNum
set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.CuspPacking.HoffmanPurcellDecoratedTriangle
open ProjectiveVolume.IdealAxialHolonomy
open ProjectiveVolume.HoroballPacking

/-- Actual length parameter of an ideal-triangle corner, opposite edge c,
adjacent edges a,b, after common shrinking q. -/
noncomputable def sector (q c a b : ℝ) : ℝ := q*c/(a*b)

theorem sector_pos (q c a b : ℝ) (hq : 0<q) (hc : 0<c) (ha : 0<a) (hb : 0<b) :
    0<sector q c a b := by unfold sector; positivity

theorem shared_edge_product (q c a b : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    sector q c a b * sector q b a c=(q/a)^2 := by
  unfold sector
  field_simp [ha.ne',hb.ne',hc.ne']

/-- The product is independent of both other edge lengths, so neighboring
faces with the same shared length have exactly equal horocycle gap. -/
theorem adjacent_product_eq (q a b c d e : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (he : 0<e) :
    sector q c a b * sector q b a c=sector q e a d * sector q d a e := by
  rw [shared_edge_product q c a b ha hb hc,shared_edge_product q e a d ha hd he]

theorem strict_edge_product (q c a b : ℝ) (hq : 0<q) (hq1 : q<1)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) :
    sector q c a b * sector q b a c<1 := by
  rw [shared_edge_product q c a b (by linarith) (by linarith) (by linarith)]
  have hp : 0<q/a := by positivity
  have hl : q/a<1 := (div_lt_iff₀ (show 0<a by linarith)).mpr (by linarith)
  nlinarith only [mul_self_lt_mul_self hp.le hl]

/-- Local disjointness on the actual positive Lorentz unit sheet. The ideal
triangle vertices are infinity, (0,0), (1,0). The geometry is not an assumed
pairwise predicate: each cutoff is applied to the existing depth function. -/
theorem triangle_pairwise_disjoint (p : V) (hp : futureUnit p) (q x y z : ℝ)
    (hq : 0<q) (hq1 : q<1) (hx : 1≤x) (hy : 1≤y) (hz : 1≤z) :
    (depth p ePlus≤sector q z x y → ¬depth p (boundaryRay 0 0)≤sector q y x z) ∧
    (depth p ePlus≤sector q z x y → ¬depth p (boundaryRay 1 0)≤sector q x y z) ∧
    (depth p (boundaryRay 0 0)≤sector q y x z → ¬depth p (boundaryRay 1 0)≤sector q x y z) := by
  have h0 := strict_edge_product q z x y hq hq1 hx hy hz
  have h1 := strict_edge_product q z y x hq hq1 hy hx hz
  have h2 := strict_edge_product q y z x hq hq1 hz hx hy
  have hs (a b c : ℝ) : sector q a b c=sector q a c b := by unfold sector; rw [mul_comm b c]
  have hp0 := sector_pos q z x y hq (by linarith) (by linarith) (by linarith)
  have hp1 := sector_pos q y x z hq (by linarith) (by linarith) (by linarith)
  refine ⟨?_,?_,?_⟩
  · exact infinite_closed_disjoint p hp 0 0 _ _ hp0.le h0
  · apply infinite_closed_disjoint p hp 1 0 _ _ hp0.le
    simpa only [hs z y x] using h1
  · apply finite_closed_disjoint p hp 0 0 1 0 _ _ hp1.le
    unfold sepSq
    norm_num
    simpa only [hs y z x,hs x z y] using h2

/-- An infinity horoball cutoff below two is strictly above the opposite
unit ideal triangle semicircle. -/
theorem infinity_avoids_opposite_side (t x a : ℝ) (ht : 0<t) (ha : 0<a) (ha2 : a<2)
    (hside : (x-1/2)^2+t^2=1/4) :
    ¬depth (upperPoint t x 0) ePlus≤a := by
  rw [upperPoint_infinite_depth]
  intro h
  have hh : 1≤a*t := (div_le_iff₀ ht).mp (by simpa [one_div] using h)
  have ht2 : t≤1/2 := by nlinarith [sq_nonneg (x-1/2)]
  have hm := mul_le_mul_of_nonneg_left ht2 ha.le
  nlinarith only [hh,hm,ha2]

/-- Finite horoball at zero avoids the opposite vertical edge x=1. -/
theorem zero_avoids_opposite_side (t x b : ℝ) (ht : 0<t) (hb : 0<b) (hb2 : b<2)
    (hx : 1≤x) :
    ¬depth (upperPoint t x 0) (boundaryRay 0 0)≤b := by
  rw [upperPoint_finite_ball_iff t x 0 0 0 b ht]
  intro h
  have hxx : 1≤x^2 := by nlinarith [sq_nonneg (x-1)]
  have hbb : (b/2)^2<1 := by nlinarith [mul_self_lt_mul_self (show 0≤b/2 by positivity) (show b/2<1 by linarith)]
  nlinarith only [h,hxx,hbb,sq_nonneg (t-b/2)]

/-- Finite horoball at one avoids the opposite vertical edge x=0. -/
theorem one_avoids_opposite_side (t x c : ℝ) (ht : 0<t) (hc : 0<c) (hc2 : c<2)
    (hx : x≤0) :
    ¬depth (upperPoint t x 0) (boundaryRay 1 0)≤c := by
  rw [upperPoint_finite_ball_iff t x 0 1 0 c ht]
  intro h
  have hxx : 1≤(x-1)^2 := by nlinarith [sq_nonneg x]
  have hcc : (c/2)^2<1 := by nlinarith [mul_self_lt_mul_self (show 0≤c/2 by positivity) (show c/2<1 by linarith)]
  nlinarith only [h,hxx,hcc,sq_nonneg (t-c/2)]

#print axioms sector_pos
#print axioms shared_edge_product
#print axioms adjacent_product_eq
#print axioms strict_edge_product
#print axioms triangle_pairwise_disjoint
#print axioms infinity_avoids_opposite_side
#print axioms zero_avoids_opposite_side
#print axioms one_avoids_opposite_side
end D5.S3.Geometry.Hyperideal.CuspPacking.HoffmanPurcellDecoratedTriangle
