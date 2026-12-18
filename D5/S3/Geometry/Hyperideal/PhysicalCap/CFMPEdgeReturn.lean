/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPEdgeReturn
   mirror-E: none(waiver:edge-normal-return)
   anchors: []
   utility: none
   digest: An across-face side reversal forces the normal-plane map, and a full angular turn cancels the entire axial-normal return. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPEdgeReturn
noncomputable section

/-- A ray-aligned orthonormal basis of the normal plane, with the second
coordinate facing into the developed sector. -/
abbrev Normal := ℝ × ℝ

def change (c s : ℝ) (p : Normal) : Normal :=
  (c*p.1+s*p.2, -s*p.1+c*p.2)

def sq (p : Normal) : ℝ := p.1^2+p.2^2

def rotation (a : ℝ) : Normal → Normal := change (Real.cos a) (Real.sin a)

/-- Exit ray and forward perpendicular. The forward perpendicular lies
outside the source cell, so a genuine across-face map sends it toward
the interior of the next cell. -/
def outgoing (c s : ℝ) : Normal := (c,s)
def advance (c s : ℝ) : Normal := (-s,c)

theorem change_exit (c s : ℝ) (h : c^2+s^2=1) :
    change c s (outgoing c s) = (1,0) ∧ change c s (advance c s) = (0,1) := by
  constructor <;> apply Prod.ext <;> dsimp [change,outgoing,advance] <;> nlinarith

/-- Fixing the actual outgoing ray and choosing the actual side (not
merely preserving the Gram matrix) uniquely determines the unfolding. -/
theorem uniquely_forced (c s : ℝ) (h : c^2+s^2=1) (F : Normal →ₗ[ℝ] Normal)
    (hout : F (outgoing c s) = (1,0))
    (hunit : sq (F (advance c s)) = 1)
    (hperp : (F (advance c s)).1 = 0)
    (hforward : 0 < (F (advance c s)).2) :
    ∀ p, F p = change c s p := by
  have hadj : F (advance c s) = (0,1) := by
    apply Prod.ext
    · exact hperp
    · change (F (advance c s)).2 = 1
      unfold sq at hunit
      rw [hperp] at hunit
      have hv : 0 < (F (advance c s)).2 + 1 := by linarith
      have hz : ((F (advance c s)).2 - 1)*((F (advance c s)).2 + 1)=0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hv.ne')
  intro p
  have hs : p = (c*p.1+s*p.2) • outgoing c s + (-s*p.1+c*p.2) • advance c s := by
    apply Prod.ext
    · change p.1 = (c*p.1+s*p.2)*c+(-s*p.1+c*p.2)*(-s)
      nlinarith only [congrArg (fun x : ℝ => p.1*x) h]
    · change p.2 = (c*p.1+s*p.2)*s+(-s*p.1+c*p.2)*c
      nlinarith only [congrArg (fun x : ℝ => p.2*x) h]
  conv_lhs => rw [hs]
  simp [hout,hadj,change]

theorem rotation_add (a b : ℝ) (p : Normal) :
    rotation b (rotation a p) = rotation (a+b) p := by
  apply Prod.ext <;>
    dsimp [rotation,change] <;>
    rw [Real.cos_add, Real.sin_add] <;> ring

def travel (angles : List ℝ) (p : Normal) : Normal :=
  angles.foldl (fun p a => rotation a p) p

theorem travel_sum (angles : List ℝ) (p : Normal) :
    travel angles p = rotation angles.sum p := by
  induction angles generalizing p with
  | nil => simp [travel, rotation, change]
  | cons a as ih =>
      change travel as (rotation a p) = rotation (a + as.sum) p
      rw [ih,rotation_add]

/-- Full turn gives identity, not a reflection or a turn modulo
an unspecified angular normalization. -/
theorem fullTurn (angles : List ℝ) (h : angles.sum = 2*Real.pi)
    (p : Normal) : travel angles p = p := by
  rw [travel_sum,h]
  simp [rotation,change]

/-- Coordinate return on the ambient axial × normal split. In the actual
seam construction, both ordered endpoint vertex vectors are fixed, and
hence each step is identity in the axial factor. -/
theorem fullAxialNormalTurn (angles : List ℝ) (h : angles.sum = 2*Real.pi)
    (p : Normal × Normal) :
    (angles.foldl (fun p a => (p.1, rotation a p.2)) p) = p := by
  have hh (l : List ℝ) (q : Normal × Normal) :
      l.foldl (fun p a => (p.1, rotation a p.2)) q = (q.1,travel l q.2) := by
    induction l generalizing q with
    | nil => rfl
    | cons a as ih =>
        change as.foldl (fun p a => (p.1,rotation a p.2)) (q.1, rotation a q.2) =
          (q.1, travel as (rotation a q.2))
        exact ih _
  rw [hh,fullTurn _ h]

/-- An outgoing perpendicular written in normalized face rays has strictly
negative source omitted coefficient; the unfolding reverses this coefficient.
This sign chooses one orthogonal completion, rather than the reflected one. -/
theorem omitted_sign (u v r : ℝ) (hu : 0<u) (hv : 0<v) (hr : 0<r) :
    -(1/(u*v)) < 0 ∧ 0 < -r * (-(1/(u*v))) := by
  have hp : 0 < 1/(u*v) := div_pos one_pos (mul_pos hu hv)
  constructor
  · linarith
  · have H := mul_pos hr hp
    nlinarith only [H]

/-- Mixed-pair normal Gram form in orthonormal physical coordinates. -/
def normalDot (p q : Normal) : ℝ := p.1*q.1+p.2*q.2

/-- Native metric-and-side adapter: the only geometric inputs are the already
constructed across-face isometry, its fixed exit ray, and the actual relation
between the omitted coefficients. In the target entrance frame omitted is a
positive multiple of its second coordinate. In the source exit perpendicular
its coefficient is strictly negative, because it points outside the source. -/
theorem from_metric_side (a k r out : ℝ) (hk : 0<k) (hr : 0<r) (ho : out<0)
    (F : Normal →ₗ[ℝ] Normal)
    (hisom : ∀ p q, normalDot (F p) (F q) = normalDot p q)
    (hfixed : F (outgoing (Real.cos a) (Real.sin a)) = (1,0))
    (hside : k * (F (advance (Real.cos a) (Real.sin a))).2 = -r*out) :
    ∀ p, F p = rotation a p := by
  have h : Real.cos a^2 + Real.sin a^2 = 1 := by
    rw [add_comm, Real.sin_sq_add_cos_sq]
  apply uniquely_forced _ _ h F hfixed
  · have H := hisom (advance (Real.cos a) (Real.sin a)) (advance (Real.cos a) (Real.sin a))
    unfold sq advance
    unfold normalDot advance at H
    dsimp at H
    nlinarith only [H,h]
  · have H := hisom (outgoing (Real.cos a) (Real.sin a)) (advance (Real.cos a) (Real.sin a))
    rw [hfixed] at H
    unfold normalDot outgoing advance at H
    unfold advance
    dsimp at H
    nlinarith only [H]
  · have H := mul_pos hr (neg_pos.mpr ho)
    have HH : 0 < k * (F (advance (Real.cos a) (Real.sin a))).2 := by
      nlinarith only [hside,H]
    exact pos_of_mul_pos_right HH hk.le

/-- A checked actual seam ring can be composed directly. No appeal to an
unspecified normal orientation survives this interface. -/
theorem metric_side_ring (seams : List (ℝ × (Normal →ₗ[ℝ] Normal)))
    (hlocal : ∀ s ∈ seams, ∀ p, s.2 p = rotation s.1 p)
    (hturn : (seams.map Prod.fst).sum = 2*Real.pi) (p : Normal × Normal) :
    seams.foldl (fun q s => (q.1,s.2 q.2)) p = p := by
  have hh (l : List (ℝ × (Normal →ₗ[ℝ] Normal)))
      (hl : ∀ s ∈ l, ∀ p, s.2 p = rotation s.1 p) (q : Normal × Normal) :
      l.foldl (fun q s => (q.1,s.2 q.2)) q =
        (l.map Prod.fst).foldl (fun q a => (q.1, rotation a q.2)) q := by
    induction l generalizing q with
    | nil => rfl
    | cons s l ih =>
      change l.foldl (fun q s => (q.1,s.2 q.2)) (q.1,s.2 q.2) =
        (l.map Prod.fst).foldl (fun q a => (q.1,rotation a q.2)) (q.1,rotation s.1 q.2)
      rw [hl s (by simp)]
      apply ih
      intro t ht
      exact hl t (by simp [ht])
  rw [hh _ hlocal, fullAxialNormalTurn _ hturn]


/-- Axis coordinates of the Gram projection of an omitted basis vector.
The two common endpoint vectors have Gram blocks `[[1,-r],[-r,1]]`. -/
def normalAxisProjection (r a b : ℝ) : Normal :=
   ((a+r*b)/(r^2-1), (r*a+b)/(r^2-1))

theorem axisProjection_solves (r a b : ℝ) (hr : 1<r) :
    let p := normalAxisProjection r a b
    p.1-r*p.2 = -a ∧ p.2-r*p.1 = -b := by
  have hn : r^2-1 ≠ 0 := by nlinarith
  dsimp [normalAxisProjection]
  constructor <;> field_simp <;> ring

/-- This is the actual Schur-normal Gram entry, obtained by projecting both
basic rays orthogonally away from the common Lorentzian edge axis. The raw
entry z is 1 for a diagonal ray, or minus the opposite cosh off diagonal. -/
def normalEntry (r a b d c z : ℝ) : ℝ :=
   z + a * (normalAxisProjection r d c).1 + b * (normalAxisProjection r d c).2

theorem normal_entries (r a b c d o : ℝ) (hr : 1<r) :
    normalEntry r a b a b 1 = (r^2+a^2+b^2+2*r*a*b-1)/(r^2-1) ∧
    normalEntry r d c d c 1 = (r^2+c^2+d^2+2*r*c*d-1)/(r^2-1) ∧
    normalEntry r a b d c (-o) =
      (r*(a*c+b*d)+a*d+b*c-(r^2-1)*o)/(r^2-1) := by
  have hn : r^2-1 ≠ 0 := by nlinarith
  unfold normalEntry normalAxisProjection
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- The common axis segment includes a strictly feasible center and its two
literal polar endpoint rays. Coordinates are homogeneous, before normalizing
onto the unit hyperboloid. -/
theorem polar_axis_rays (r : ℝ) (hr : 1<r) :
    1-r<0 ∧ 2-2*r<0 ∧ r-r*1=0 ∧ 1-r*r<0 ∧ r*r+1-2*r*r<0 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · ring
  constructor <;> nlinarith

#print axioms axisProjection_solves
#print axioms normal_entries
#print axioms polar_axis_rays
#print axioms uniquely_forced
#print axioms travel_sum
#print axioms fullAxialNormalTurn
#print axioms from_metric_side
#print axioms metric_side_ring

end
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPEdgeReturn
