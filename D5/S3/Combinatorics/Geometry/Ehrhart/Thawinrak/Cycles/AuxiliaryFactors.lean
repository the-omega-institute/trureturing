/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Cycles/AuxiliaryFactors
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Auxiliary Factors for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.HallDemand
import Mathlib.RingTheory.PowerSeries.Exp

set_option autoImplicit false
open Equiv Equiv.Perm Finset Polynomial
open scoped BigOperators

namespace ThawinrakCycles

theorem sourceS_zero_weight (k : ℕ) (hk : 0 < k) : sourceS k 0 = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [sourceS]
  apply sum_eq_zero
  intro b _
  unfold psi
  rw [prod_eq_zero (mem_range.mpr (Nat.succ_pos b)) (i := 0)]
  all_goals simp

theorem auxiliary_one_source (v : ℕ) :
    auxiliarySum 1 v = sourceS 1 v := by
  unfold auxiliarySum
  have h (σ : Perm (Fin 1)) : σ = 1 := Subsingleton.elim _ _
  simp [h, cycleLengths_eq, cycleWeight, sourceS, psi, auxiliaryWeight,
    prod_range_succ]

end ThawinrakCycles
