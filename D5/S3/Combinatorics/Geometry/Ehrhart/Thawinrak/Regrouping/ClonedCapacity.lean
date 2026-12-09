/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/ClonedCapacity
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Cloned Capacity for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.WeightedLatticeCount

set_option autoImplicit false

open Finset MatrixEhrhartZeta ThawinrakLatticeCount
open ThawinrakLatticeCount (weightedHallEquivClones)

namespace ThawinrakRegroup

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R]

/-- The right demand vectors on the labeled copies, before adding roots. -/
noncomputable def capacityEquivClonedHall (N : L → Finset R) (y : L → ℕ) :
    {x : R → ℕ // Capacity N y x} ≃
      HallDemands (cloneRel (fun i j => j ∈ N i) y) :=
  (capacityEquivWeightedHall N y).trans (weightedHallEquivClones _ y)

end ThawinrakRegroup
