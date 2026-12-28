/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralCurvedTarget
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralCurvedTarget
   mirror-E: none(waiver:exact-geometric-certificate)
   anchors: []
   utility: none
   digest: Exact scoped geometric target and determinant certificate. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPLiteralBoundaryCarrier
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBoundaryPeeling
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators
open scoped Classical
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPLiteralCurvedTarget
open D5.S3.Geometry.Hyperideal.ActualCornerTransport
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPLiteralBoundaryCarrier
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPBoundaryPeeling

def curvedCosh : Owner→ℝ := ![2,2,3,5,2,2,2,9/4,5,2]
def curvedActual (e : GlobalEdge pairing) : ℝ := curvedCosh (actualOwnerEquiv e)
def curvedLocal (t : Cell) (j : Fin 6) : ℝ := curvedActual (P pairing (t,j))
def curvedDelta (t : Cell) : ℝ := deltaVec (curvedLocal t)
def curvedDeltaTable : Cell→ℝ :=
  ![0,0,0,0,141,0,186,573/16,186,0,141,141,0,0,0,573/16,573/16,186]

/-- Exact determinant defects for the second, all-boundary/ordinary
root on the same literal eighteen-cell pairing. -/
theorem curved_delta_table (t : Cell) : curvedDelta t=curvedDeltaTable t := by
  fin_cases t <;>
    norm_num [curvedDelta,deltaVec,curvedLocal,curvedActual,ownerIndex_occurrence,
      curvedCosh,slotLabel,labels,curvedDeltaTable,gramDelta,gram,
      Matrix.det_succ_row_zero,Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove]

theorem curved_all_nonnegative (t : Cell) : 0≤curvedDelta t := by
  rw [curved_delta_table]
  fin_cases t <;> norm_num [curvedDeltaTable]

/-- All ten actual owner labels are covered by a positive-defect
cell at this second root. -/
theorem curved_ordinary_coverage (e : Owner) :
    ∃ t : Cell,∃ j : Fin 6,0<curvedDelta t ∧ slotLabel (t,j)=e := by
  fin_cases e
  · refine ⟨7,0,?_,rfl⟩; rw [curved_delta_table]; norm_num [curvedDeltaTable]
  · refine ⟨15,0,?_,rfl⟩; rw [curved_delta_table]; norm_num [curvedDeltaTable]
  · refine ⟨4,0,?_,rfl⟩; rw [curved_delta_table]; norm_num [curvedDeltaTable]
  · refine ⟨4,1,?_,rfl⟩; rw [curved_delta_table]; norm_num [curvedDeltaTable]
  · refine ⟨4,2,?_,rfl⟩; rw [curved_delta_table]; norm_num [curvedDeltaTable]
  · refine ⟨10,3,?_,rfl⟩; rw [curved_delta_table]; norm_num [curvedDeltaTable]
  · refine ⟨4,3,?_,rfl⟩; rw [curved_delta_table]; norm_num [curvedDeltaTable]
  · refine ⟨6,3,?_,rfl⟩; rw [curved_delta_table]; norm_num [curvedDeltaTable]
  · refine ⟨4,4,?_,rfl⟩; rw [curved_delta_table]; norm_num [curvedDeltaTable]
  · refine ⟨4,5,?_,rfl⟩; rw [curved_delta_table]; norm_num [curvedDeltaTable]

def normalOnLabels (t : Cell) (e : Owner) : ℝ :=
    ownerNormal (fun u j=>slotLabel (u,j)) curvedCosh t e

/-- Exact actual quotient-owner coefficient, after the finite label
equivalence, retaining all six local slots. -/
theorem actual_normal_transport (t : Cell) (e : Owner) :
    actualOwnerNormal pairing curvedActual t (P pairing (representative e)) =
      normalOnLabels t e := by
  unfold actualOwnerNormal normalOnLabels ownerNormal curvedActual
  simp only [ownerIndex_occurrence,same_owner_iff,slotLabel_rep]

def unitRow (a b : Owner) (e : Owner) : ℝ :=
    (if e=a then 1 else 0)+(if e=b then 1 else 0)+
    (if e=4 then 1 else 0)+(if e=9 then 1 else 0)-
    (if e=3 then 1 else 0)-(if e=8 then 1 else 0)

/-- At each of the nine literal boundary cells, the rescaled true
normal is precisely its four-positive/two-negative owner row. -/
theorem boundary_normal_exact (t : Cell) (h : curvedDelta t=0) (e : Owner) :
    normalOnLabels t e=144*unitRow (labels t 0) (labels t 3) e := by
  rw [curved_delta_table] at h
  fin_cases t <;> norm_num [curvedDeltaTable] at h
  all_goals
    fin_cases e <;>
      norm_num [normalOnLabels,ownerNormal,oppNum,oppSlot,slotFrame,curvedCosh,
        slotLabel,labels,N,unitRow,Fin.sum_univ_succ]

/-- The four actual boundary row classes have these exact multiplicities. -/
theorem boundary_row_counts :
    (Finset.univ.filter fun t : Cell=>labels t 0=0 ∧ labels t 3=5).card=2 ∧
    (Finset.univ.filter fun t : Cell=>labels t 0=0 ∧ labels t 3=6).card=3 ∧
    (Finset.univ.filter fun t : Cell=>labels t 0=1 ∧ labels t 3=5).card=2 ∧
    (Finset.univ.filter fun t : Cell=>labels t 0=1 ∧ labels t 3=6).card=2 := by
  decide

/-- Exact parallelogram dependence of the four compressed normals. -/
theorem normal_relation (e : Owner) :
    unitRow 0 5 e+unitRow 1 6 e=unitRow 0 6 e+unitRow 1 5 e := by
  unfold unitRow
  ring

/-- One base normal and the two owner differences are independent. -/
theorem normal_basis_independent (c0 c1 c2 : ℝ)
    (h : ∀ e,c0*unitRow 0 5 e+
      c1*(unitRow 1 5 e-unitRow 0 5 e)+
      c2*(unitRow 0 6 e-unitRow 0 5 e)=0) :
    c0=0 ∧ c1=0 ∧ c2=0 := by
  have h0 := h 3
  have h1 := h 1
  have h2 := h 6
  norm_num [unitRow] at h0 h1 h2
  exact ⟨by linarith,h1,h2⟩

def rowForm (a b : Owner) (w : Owner→ℝ) : ℝ :=
    w a+w b+w 4+w 9-w 3-w 8

/-- Common tangent directions in reciprocal-sinh coordinates agree on
both varying owner pairs. This equality is the actual finite input to
the common curvature term in the target cone theorem. -/
theorem curved_common_tangent (w : Owner→ℝ) :
    (rowForm 0 5 w=0 ∧ rowForm 0 6 w=0 ∧
      rowForm 1 5 w=0 ∧ rowForm 1 6 w=0) ↔
    (w 0=w 1 ∧ w 5=w 6 ∧ rowForm 0 5 w=0) := by
  unfold rowForm
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    exact ⟨by linarith,by linarith,h0⟩
  · rintro ⟨h0,h1,h2⟩
    exact ⟨h2,by linarith,by linarith,by linarith⟩

#print axioms curved_delta_table
#print axioms curved_ordinary_coverage
#print axioms actual_normal_transport
#print axioms boundary_normal_exact
#print axioms boundary_row_counts
#print axioms normal_basis_independent
#print axioms curved_common_tangent
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPLiteralCurvedTarget
