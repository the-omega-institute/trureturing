/- GID: D5/S3/Quantum/AURICOmega/FiniteGroupHeapDiscrepancy
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteGroupHeapDiscrepancy
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Bound the heap discrepancy of finite groups with different involution counts. -/

module

public import OmegaMath.Algebra.Group.HeapDiscrepancy

/-! The quarter bound used for the unrestricted relabeling of the 48-point covers. -/

public section

namespace D5.S3.Quantum.AURICOmega.FiniteGroupHeapDiscrepancy

open Omega.Algebra.Group.HeapDiscrepancy (nonidentityInvolutionCount heapDiscrepancyCount)

/-- The lower bound for all relabelings in Omega Mathematics §1.3. -/
theorem heap_discrepancy_quarter {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (p : G ≃ H) (hcard : nonidentityInvolutionCount G ≠ nonidentityInvolutionCount H) :
    Fintype.card G ^ 3 ≤ 4 * heapDiscrepancyCount p :=
  Omega.Algebra.Group.HeapDiscrepancy.heap_discrepancy_quarter p hcard

end D5.S3.Quantum.AURICOmega.FiniteGroupHeapDiscrepancy
