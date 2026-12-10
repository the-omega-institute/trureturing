/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronLengthBox
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronLengthBox
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nondegenerate real tetrahedra with rational squared edge data fill a rational six-dimensional box around the regular tetrahedron. The three Gram inequalities are strict at the center and remain strict on a neighborhood. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronRational
import Mathlib.Topology.MetricSpace.Pseudo.Pi

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronLengthBox
set_option autoImplicit false

open KleinOctantSATTetrahedronMetric KleinOctantSATTetrahedronGram KleinOctantSATCoordinateClearing
open Set Metric

def Realizable (x : Lengths ℚ) : Prop :=
  ∃ D : Spokes ℝ,squared D=(fun i => (x i:ℝ)) ∧ (Matrix.of D).det≠0

private def interior : Set (Lengths ℝ) := {L | 0<first (doubled L) ∧ 0<second (doubled L) ∧ 0<third (doubled L)}

private theorem open_interior : IsOpen interior := by
  have f : Continuous (fun L : Lengths ℝ => first (doubled L)) := by
    simp [first,doubled]; fun_prop
  have s : Continuous (fun L : Lengths ℝ => second (doubled L)) := by
    simp [second,doubled]; fun_prop
  have t : Continuous (fun L : Lengths ℝ => third (doubled L)) := by
    simp [third,doubled]; fun_prop
  exact (isOpen_lt continuous_const f).inter ((isOpen_lt continuous_const s).inter (isOpen_lt continuous_const t))

theorem box : ∃ r : ℚ,0<r ∧ ∀ x : Lengths ℚ,(∀ i,x i∈Ioo (1-r) (1+r)) → Realizable x := by
  have atOne : (fun _ => (1:ℝ))∈interior := by norm_num [interior,first,second,third,doubled]
  obtain ⟨ε,hε,near⟩ := Metric.isOpen_iff.mp open_interior _ atOne
  obtain ⟨r,hpos,hr⟩ := exists_rat_btwn hε
  refine ⟨r,by exact_mod_cast hpos,?_⟩
  intro x hx
  let L : Lengths ℝ := fun i => (x i:ℝ)
  have inside : L∈interior := near (by
    apply (dist_pi_lt_iff hε).mpr
    intro i
    obtain ⟨lo,hi⟩ := hx i
    have l : (1:ℝ)-r<(x i:ℝ) := by exact_mod_cast lo
    have u : (x i:ℝ)<1+r := by exact_mod_cast hi
    change dist (x i:ℝ) 1<ε
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith)
  obtain ⟨a,b,c⟩ := inside
  exact (KleinOctantSATTetrahedronRational.nondegenerate_iff L).mpr ⟨⟨a.le,b.le,c.le⟩,c⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronLengthBox
