/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMetricFanReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMetricFanReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The q² symbolic data cells of the rational permanent and the dyadic matching probes are recovered from a single compatible fan with q² tetrahedra. Only fixed gadget coefficients remain in the angular template. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricLabelFan

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricFanReadout
set_option autoImplicit false

open GridIncidence GridPortPartition KleinOctantSATTetrahedronMetric KleinOctantSATMetricLabelFan
open KleinOctantSATTetrahedronPolynomial KleinOctantSATCouplingPrecision KleinOctantSATRawPortPrecision
open KleinOctantSATRootOracle KleinOctantSATDyadicSign KleinOctantSATSignCounting
variable {q : ℕ}

/-- The terminal tip uses the padding value zero, including in order zero. -/
def sequence (X : Cell q → ℚ) (i : ℕ) : ℚ :=
  if h : i<q*q then X (finProdFinEquiv.symm ⟨i,h⟩) else 0

def geometry (X : Cell q → ℚ) (t : Fin (q*q)) : Lengths ℚ :=
  squared (spokes (sequence X) t.val)

def dataCells {K : Type*} [Sub K] (L : Fin (q*q) → Lengths K) (c : Cell q) :=
  left (L (finProdFinEquiv c))

theorem recover (X : Cell q → ℚ) : dataCells (geometry X)=X := by
  funext c
  rw [dataCells,geometry,(decode _ _).1,sequence,dite_eq_left (finProdFinEquiv c).isLt]
  exact congrArg X (finProdFinEquiv.symm_apply_apply c)

theorem support_metric (X : Cell q → ℚ) (i : Fin (q*q)) :
    (Matrix.of (spokes (sequence X) i.val)).det=1 := volume ..

/-- One fixed reference tetrahedron supplies the angular directions. The
metric fan supplies the data scalars, with the port template supplying its
matrix-independent constants. -/
noncomputable def readout (L : Fin (q*q) → Lengths ℚ) :=
  value (RingHom.id ℚ) referenceMetric (parameter (dataCells L))

theorem contract (L : Fin (q*q) → Lengths ℚ) : readout L=partition (dataCells L) := by
  rw [readout,reference_value]
  exact KleinOctantSATRawPortPrecision.exact _

theorem permanent (A : Matrix (Fin q) (Fin q) ℚ) :
    readout (geometry (fun c => A c.1 c.2))=A.permanent := by
  rw [contract,recover]
  exact GridEdgePermanent.partition_eq_permanent A

theorem matching_count (E : KleinOctantSATOneEdgeCancellation.Mask q) :
    (count (measured (fun x s => readout (geometry (data x s)))) E).1=
      (KleinOctantSATOneEdgeCancellation.matchings E).card := by
  have eq (x : Query q) (s : ℚ) : readout (geometry (data x s))=
      evaluate (fun e => TwoSquareTransfer.coupling (parameter (data x s) e)) := by
    rw [readout,reference_value,recover]
  simp_rw [eq]
  apply count_from_ports
  intro p e
  simp only [sub_self,abs_zero]
  unfold radius
  positivity


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricFanReadout
