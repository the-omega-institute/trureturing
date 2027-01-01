/- GID: D5/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/ConvexPacking/SmallDiskPerimeter
   mirror-E: none(waiver:exact-small-disk-geometric-core)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Ring.Defs]
   utility: none
   digest: Exact support-chord midpoint bounds and literal triangular-ring separation, convex boundary and perimeter data. -/
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace D5.S3.Combinatorics.Geometry.ConvexPacking.SmallDiskPerimeter

/-- Algebraic support-chord bound over any linear ordered field.
s is the exit distance, c the magnitude of horizontal unit normal,
q=s*c is the line distance, and r the positive chord half-length. -/
theorem strict_support_chord {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s c q r : K) (hs : 0 < s) (hs' : s < 1)
    (hc : 0 < c) (_hc' : c ≤ 1) (hq : q = s*c)
    (hr : 0 < r) (hunit : q*q+r*r=1) :
    1 < q*c+r := by
  have hq0 : 0 < q := by rw [hq]; exact mul_pos hs hc
  have hqc : q < c := by rw [hq]; nlinarith [mul_pos (sub_pos.mpr hs') hc]
  have hr1 : r < 1 := by
    by_contra h
    have h1 : 1 ≤ r := le_of_not_gt h
    nlinarith [sq_nonneg q, sq_nonneg (r-1), mul_pos hq0 hq0]
  nlinarith [mul_pos hq0 (sub_pos.mpr hqc), mul_pos hr (sub_pos.mpr hr1)]

/-- Horizontal displacement is no greater than literal nonnegative
Euclidean edge length specified by its squared two-coordinate identity. -/
theorem edge_horizontal {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (dx dy e : K) (he : 0 ≤ e) (hsq : e*e=dx*dx+dy*dy) :
    dx ≤ e := by
  by_contra hh
  have h : e < dx := lt_of_not_ge hh
  have hpos : 0 < dx+e := by linarith
  nlinarith [mul_pos (sub_pos.mpr h) hpos, sq_nonneg dy]

/-- Two exposed chord segments, joined by the actual two connector lengths.
Their midpoint inequalities give the strict lower perimeter bound. -/
theorem two_chord_perimeter {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d ml mr rl rr xl₁ xl₂ xr₁ xr₂ dy₁ dy₂ e₁ e₂ : K)
    (hml : xl₁+xl₂=2*ml) (hmr : xr₁+xr₂=2*mr)
    (hl : 1 < -ml+rl) (hr : 1 ≤ mr-d+rr)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hsq₁ : e₁*e₁=(xr₁-xl₁)*(xr₁-xl₁)+dy₁*dy₁)
    (hsq₂ : e₂*e₂=(xr₂-xl₂)*(xr₂-xl₂)+dy₂*dy₂) :
    2*(d+2) < 2*rl+2*rr+e₁+e₂ := by
  have h₁ := edge_horizontal (xr₁-xl₁) dy₁ e₁ he₁ hsq₁
  have h₂ := edge_horizontal (xr₂-xl₂) dy₂ e₂ he₂ hsq₂
  linarith

/-- The squared Euclidean separation in the exact scaled chart
(X,Y) ↦ (X/2, sqrt(3)*Y/2) is sep4/4. -/
def Point := ℤ × ℤ
def sep4 (a b : Point) : ℤ := (a.1-b.1)^2+3*(a.2-b.2)^2
def orient (a b c : Point) : ℤ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def origin : Point := (0,0)
def ringPoint : Fin 6 → Point
  | 0 => (2,0)
  | 1 => (1,1)
  | 2 => (-1,1)
  | 3 => (-2,0)
  | 4 => (-1,-1)
  | 5 => (1,-1)
def clusterPoint (i : Fin 7) : Point :=
  if h : i.val < 6 then ringPoint ⟨i.val,h⟩ else origin
def ringSucc (i : Fin 6) : Fin 6 := ⟨(i.val+1)%6,by omega⟩
def fiveSucc (i : Fin 5) : Fin 5 := ⟨(i.val+1)%5,by omega⟩
def fivePoint (i : Fin 5) : Point := ringPoint ⟨i.val,by omega⟩

theorem cluster_separation : ∀ i j : Fin 7, i ≠ j →
    4 ≤ sep4 (clusterPoint i) (clusterPoint j) := by decide

theorem six_ring_edge : ∀ i : Fin 6,
    sep4 (ringPoint i) (ringPoint (ringSucc i)) = 4 := by decide

theorem five_ring_edge : ∀ i : Fin 5,
    sep4 (fivePoint i) (fivePoint (fiveSucc i)) =
      (if i.val=4 then 12 else 4) := by decide

theorem six_ring_strict_origin : ∀ i : Fin 6,
    0 < orient (ringPoint i) (ringPoint (ringSucc i)) origin := by decide

theorem five_ring_strict_origin : ∀ i : Fin 5,
    0 < orient (fivePoint i) (fivePoint (fiveSucc i)) origin := by decide

theorem six_ring_support : ∀ i j : Fin 6,
    0 ≤ orient (ringPoint i) (ringPoint (ringSucc i)) (ringPoint j) := by decide

theorem five_ring_support : ∀ i j : Fin 5,
    0 ≤ orient (fivePoint i) (fivePoint (fiveSucc i)) (fivePoint j) := by decide

#print axioms strict_support_chord
#print axioms edge_horizontal
#print axioms two_chord_perimeter
#print axioms cluster_separation
#print axioms six_ring_edge
#print axioms five_ring_edge
#print axioms six_ring_strict_origin
#print axioms five_ring_strict_origin
#print axioms six_ring_support
#print axioms five_ring_support
end D5.S3.Combinatorics.Geometry.ConvexPacking.SmallDiskPerimeter
