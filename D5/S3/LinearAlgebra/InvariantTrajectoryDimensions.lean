/- GID: D5/S3/LinearAlgebra/InvariantTrajectoryDimensions
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/InvariantTrajectoryDimensions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Successive trajectory constraints have nonincreasing dimension losses. -/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Dimensions of subspace trajectories

An invertible linear map moves each successive trajectory space into its
predecessor. The submodule dimension formula bounds the next dimension loss
by the preceding one.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.LinearAlgebra.InvariantTrajectoryDimensions

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Vectors whose iterates under e at times 0 through n belong to U. -/
def trajectory (e : V ≃ₗ[K] V) (U : Submodule K V) : ℕ → Submodule K V
  | 0 => U
  | n + 1 => U ⊓ (trajectory e U n).comap e.toLinearMap

theorem trajectory_succ_le (e : V ≃ₗ[K] V) (U : Submodule K V) (n : ℕ) :
    trajectory e U (n + 1) ≤ trajectory e U n := by
  induction n with
  | zero =>
      exact inf_le_left
  | succ n ih =>
      change U ⊓ (trajectory e U (n + 1)).comap e.toLinearMap ≤
        U ⊓ (trajectory e U n).comap e.toLinearMap
      exact inf_le_inf le_rfl (Submodule.comap_mono ih)

private theorem trajectory_le_initial (e : V ≃ₗ[K] V) (U : Submodule K V) (n : ℕ) :
    trajectory e U n ≤ U := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact inf_le_left

theorem trajectory_succ (e : V ≃ₗ[K] V) (U : Submodule K V) (n : ℕ) :
    trajectory e U (n + 1) =
      trajectory e U n ⊓ (trajectory e U n).comap e.toLinearMap := by
  apply le_antisymm
  · exact le_inf (trajectory_succ_le e U n) inf_le_right
  · exact inf_le_inf (trajectory_le_initial e U n) le_rfl

/-- The dimension lost in the next step is at most the dimension lost in the
current step. The sum form avoids natural-number truncation. -/
theorem trajectory_finrank_convex [FiniteDimensional K V]
    (e : V ≃ₗ[K] V) (U : Submodule K V) (n : ℕ) :
    2 * finrank K (trajectory e U (n + 1)) ≤
      finrank K (trajectory e U n) + finrank K (trajectory e U (n + 2)) := by
  let B := trajectory e U (n + 1)
  let A := B.map e.toLinearMap
  have hA : A ≤ trajectory e U n := by
    change B.map e.toLinearMap ≤ trajectory e U n
    rw [Submodule.map_le_iff_le_comap]
    exact inf_le_right
  have hsup : A ⊔ B ≤ trajectory e U n :=
    sup_le hA (trajectory_succ_le e U n)
  have hinf : A ⊓ B = (trajectory e U (n + 2)).map e.toLinearMap := by
    change B.map e.toLinearMap ⊓ B = (trajectory e U (n + 1 + 1)).map e.toLinearMap
    rw [trajectory_succ e U (n + 1), Submodule.map_inf e.toLinearMap e.injective,
      Submodule.map_comap_eq_of_surjective e.surjective]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hle := Submodule.finrank_mono hsup
  rw [hinf, e.finrank_map_eq] at hsum
  have heq : finrank K A = finrank K B := e.finrank_map_eq B
  change 2 * finrank K B ≤ _
  omega

/-- In the absence of a nonzero invariant subspace, codimension one at the
first step gives unit dimension losses until the trajectory space is zero. -/
theorem trajectory_finrank_of_initial_drop_one [FiniteDimensional K V]
    (e : V ≃ₗ[K] V) (U : Submodule K V)
    (hinvariant : ∀ P : Submodule K V, P ≤ U → P ≤ P.comap e.toLinearMap → P = ⊥)
    (hfirst : finrank K (trajectory e U 0) = finrank K (trajectory e U 1) + 1)
    (n : ℕ) :
    finrank K (trajectory e U n) = finrank K U - n := by
  have hstrict (i : ℕ) (hpos : 0 < finrank K (trajectory e U i)) :
      finrank K (trajectory e U (i + 1)) < finrank K (trajectory e U i) := by
    by_contra! h
    have heq : trajectory e U (i + 1) = trajectory e U i :=
      Submodule.eq_of_le_of_finrank_le (trajectory_succ_le e U i) h
    have hmem : trajectory e U i ≤ (trajectory e U i).comap e.toLinearMap := by
      calc
        trajectory e U i = trajectory e U (i + 1) := heq.symm
        _ ≤ (trajectory e U i).comap e.toLinearMap := inf_le_right
    have hbot := hinvariant _ (trajectory_le_initial e U i) hmem
    rw [hbot, finrank_bot] at hpos
    exact (Nat.lt_irrefl 0) hpos
  have hdrop (i : ℕ) :
      finrank K (trajectory e U (i + 1)) = finrank K (trajectory e U i) - 1 := by
    induction i with
    | zero =>
        change finrank K (trajectory e U 1) = finrank K (trajectory e U 0) - 1
        omega
    | succ i ih =>
        change finrank K (trajectory e U (i + 2)) = finrank K (trajectory e U (i + 1)) - 1
        have hconv := trajectory_finrank_convex e U i
        have hle : finrank K (trajectory e U (i + 2)) ≤ finrank K (trajectory e U (i + 1)) :=
          Submodule.finrank_mono (trajectory_succ_le e U (i + 1))
        by_cases hp : 0 < finrank K (trajectory e U (i + 1))
        · have hs : finrank K (trajectory e U (i + 2)) < finrank K (trajectory e U (i + 1)) :=
            hstrict (i + 1) hp
          omega
        · omega
  induction n with
  | zero => rfl
  | succ n ih => rw [hdrop n, ih, Nat.sub_sub]

#print axioms trajectory_finrank_convex
#print axioms trajectory_finrank_of_initial_drop_one

end D5.S3.LinearAlgebra.InvariantTrajectoryDimensions
