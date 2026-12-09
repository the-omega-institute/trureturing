/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMetricNeutralBridge
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMetricNeutralBridge
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two unit-weight tetrahedra bridge arbitrary positive rational similarity scales by three exact face matches. One intervening tetrahedron allows only equal or factor-two scales. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricEdgeRigidity
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricRigidGluing

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricNeutralBridge
set_option autoImplicit false

open KleinOctantSATTetrahedronMetric KleinOctantSATTetrahedronRational KleinOctantSATMetricRigidGluing
open KleinOctantSATMetricEdgeRigidity KleinOctantSATPivotCoordinates

private theorem face_intersection : ∀ f g, ∃ i j, edges f i=edges g j := by decide +kernel
private theorem two_sizes (a : ℚ) (k : Fin 6) : scale a k=a ∨ scale a k=2*a := by
  fin_cases k <;> simp [scale]

theorem single_limit {V : Type*} (s t : Join V) (a b : ℚ) (M : Lengths ℚ)
    (h : agrees s (scale a) M) (g : agrees t M (scale b)) : a=b ∨ a=2*b ∨ b=2*a := by
  obtain ⟨i,j,same⟩ := face_intersection s.second t.first
  have src := h (s.perm.symm i)
  rw [Equiv.apply_symm_apply,same] at src
  have eq := src.trans (g j)
  rcases two_sizes a (edges s.first (s.perm.symm i)) with ha | ha <;>
    rcases two_sizes b (edges t.second (t.perm j)) with hb | hb <;>
    rw [ha,hb] at eq <;> grind

def rect {K : Type*} [Add K] (a b c : K) : Lengths K := ![a,b,c,a+b,a+c,b+c]
def faceJoin (f : Fin 4) : Join Unit := ⟨(),(),f,f,Equiv.refl _⟩

theorem bridge (a b : ℚ) :
    agrees (faceJoin 2) (scale a) (rect a b a) ∧
    agrees (faceJoin 3) (rect a b a) (rect a b b) ∧
    agrees (faceJoin 1) (rect a b b) (scale b) := by
  refine ⟨?_,?_,?_⟩ <;> intro i <;> fin_cases i <;> simp [faceJoin,edges,scale,rect,two_mul]

def axes3 {K : Type*} [Zero K] (x y z : K) : Spokes K := ![![x,0,0],![0,y,0],![0,0,z]]

theorem axis_metric {K : Type*} [CommRing K] (x y z : K) :
    squared (axes3 x y z)=rect (x^2) (y^2) (z^2) := by
  funext k
  fin_cases k <;> simp [axes3,squared,rect,KleinOctantSATCoordinateClearing.pair,Fin.sum_univ_three,pow_two]

/-- The two middle tetrahedra lie on opposite sides of the xy plane. The
outgoing z coordinates are x and -y, respectively. -/
theorem real_middle (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    squared (axes3 (Real.sqrt a) (Real.sqrt b) (Real.sqrt a))=rect a b a ∧
    squared (axes3 (Real.sqrt a) (Real.sqrt b) (-Real.sqrt b))=rect a b b := by
  simp [axis_metric,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]

private theorem metric_entry (a b c : ℚ) (x y : Triple) :
    KleinOctantSATTetrahedronMetric.read (RingHom.id ℚ) (rect a b c) x y=
    a*x 0*y 0+b*x 1*y 1+c*x 2*y 2 := by
  simp [KleinOctantSATTetrahedronMetric.read,rect,coeff,Fin.sum_univ_succ]
  ring

private theorem first_positive : ∀ i, 0<native i 0 := by decide +kernel

theorem rect_gain {a b c : ℚ} (ha : 0<a) (hb : 0<b) (hc : 0<c) : 0<gain (rect a b c) := by
  apply gain_pos
  intro i
  change 0<KleinOctantSATTetrahedronMetric.read (RingHom.id ℚ) (rect a b c) (native i) (native i)
  rw [metric_entry]
  have pos := mul_pos ha (sq_pos_of_pos (first_positive i))
  have n1 := mul_nonneg hb.le (sq_nonneg (native i 1))
  have n2 := mul_nonneg hc.le (sq_nonneg (native i 2))
  linarith only [show 0<a*native i 0*native i 0 by simpa [sq,mul_assoc] using pos,
    show 0≤b*native i 1*native i 1 by simpa [sq,mul_assoc] using n1,
    show 0≤c*native i 2*native i 2 by simpa [sq,mul_assoc] using n2]

theorem positive_bridge {a b : ℚ} (ha : 0<a) (hb : 0<b) (i j k l : TwoSquareTransfer.Address) :
    cleared 1 (rect a b a) i j*cleared 1 (rect a b b) k l=gain (rect a b a)*gain (rect a b b) ∧
    0<gain (rect a b a)*gain (rect a b b) :=
  ⟨by rw [unit_edge,unit_edge],mul_pos (rect_gain ha hb ha) (rect_gain ha hb hb)⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricNeutralBridge
