/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAngularSignReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAngularSignReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The dyadic threshold probe has an exact same-order angular port partition representation with magnitudes at most one and a sign mark at one cell. Absolute quarter-accuracy of this partition is sufficient to count. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATDyadicSign
import D5.S3.Geometry.AngularReadouts.SignedRowPartition

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAngularSignReadout
set_option autoImplicit false

open KleinOctantSATRootOracle KleinOctantSATMatrixReadout KleinOctantSATOneEdgeCancellation
open KleinOctantSATSignCounting KleinOctantSATUnitColumn KleinOctantSATDyadicSign
variable {q : ℕ}

def magnitude (x : Query q) (s : ℚ) : Board q := fun i j => |column x s i j|

theorem bounded (x : Query q) {s : ℚ} (lo : 0 ≤ s) (hi : s ≤ 1) (i j) :
    0 ≤ magnitude x s i j ∧ magnitude x s i j≤1 :=
  ⟨abs_nonneg _,abs_le.mpr (unit_weights x lo hi i j)⟩

/-- A single row and its singleton set of columns supply the sole possible sign flip. -/
theorem signed_matrix (x : Query q) {s : ℚ} (lo : 0 ≤ s) (hi : s ≤ 1) :
    SignedRowPartition.matrix (magnitude x s) x.2.1 {x.2.2} 1=column x s := by
  ext i j
  simp only [SignedRowPartition.matrix,Matrix.of_apply,Finset.mem_singleton,magnitude,column]
  by_cases ri : i=x.2.1 <;> by_cases cj : j=x.2.2 <;> cases en : x.1 i j <;>
    simp [ri,cj,lo,abs_of_nonneg (sub_nonneg.mpr hi)]

noncomputable def angular (x : Query q) (s : ℚ) :=
  GridPortPartition.partition (fun c : GridIncidence.Cell q =>
    SignedRowPartition.matrix (magnitude x s) x.2.1 {x.2.2} 1 c.1 c.2)

theorem angular_eq (x : Query q) {s : ℚ} (lo : 0 ≤ s) (hi : s ≤ 1) :
    angular x s=value (column x s) := by
  rw [angular,signed_matrix x lo hi,GridEdgePermanent.partition_eq_permanent,permanent]

theorem angular_count (read : Query q → ℚ → ℚ)
    (err : ∀ p : Probe q, |read p.input (dyadic p)-angular p.input (dyadic p)|≤1/4)
    (E : Mask q) : (count (measured read) E).1=(matchings E).card := by
  apply measured_count read _ E
  intro p
  simpa only [angular_eq p.input (unit p).1 (unit p).2] using err p


end D5.S3.Geometry.AngularReadouts.KleinOctantSATAngularSignReadout
