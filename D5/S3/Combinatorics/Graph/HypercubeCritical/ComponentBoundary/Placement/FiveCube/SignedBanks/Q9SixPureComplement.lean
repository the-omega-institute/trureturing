import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9EightCircuitComplement

/-! The complement of the six-bank circuit has three free ternary coordinates. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SixPureComplement

open Finset
open BalancedCriticalSpectrum (Q)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shorten mem_shorten)
open Q9EightCircuitComplement (orbitBanks)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ModThreeRowCovariance (huangRow)
open Q9TransverseEigenSupport (support)
open Q9TransverseSelfDual (code mem_code)
set_option linter.style.longLine false
open private evenMask completeField completeField_of_fixed from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseEigenOrbits
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
set_option linter.style.longLine true

local notation "𝔽₃" => ZMod 3

private def evenData (x y z : 𝔽₃) : Fin 8 → 𝔽₃ :=
  ![x, 0, 0, y, 0, x + y, y - x, z]

/-- The row equations at banks 2 and 4 express the coordinates at banks 10
and 12 through the coordinates at banks 0 and 6. Bank 15 is free. -/
def complementField (x y z : 𝔽₃) (p : Q 4) : 𝔽₃ :=
  completeField (evenData x y z) (cubeMask.symm p)

private theorem cubeMask_six : ∀ p : Mask,
    cubeMask p ∈ orbitBanks 1 0 ↔ p ∈ ({2, 3, 4, 5, 8, 9} : Finset Mask) := by
  decide +kernel

open Classical in
private theorem fields_shorten : ∀ x y z : 𝔽₃,
    complementField x y z ∈ shorten code ((orbitBanks 1 0)ᶜ) := by
  have hv : ∀ (x y z : 𝔽₃) (p : Mask), huangRow (complementField x y z) (cubeMask p) =
      complementField x y z (cubeMask p) := by decide +kernel
  have hz : ∀ (x y z : 𝔽₃) (p : Mask), p ∈ ({2, 3, 4, 5, 8, 9} : Finset Mask) →
      complementField x y z (cubeMask p) = 0 := by decide +kernel
  intro x y z
  apply mem_shorten.mpr
  constructor
  · apply (mem_code _).mpr
    intro p
    obtain ⟨q, rfl⟩ := cubeMask.surjective p
    exact hv x y z q
  · intro p hp
    obtain ⟨q, rfl⟩ := cubeMask.surjective p
    exact hz x y z q ((cubeMask_six q).mp (not_not.mp (fun h => hp (mem_compl.mpr h))))

open Classical in
/-- Every vector in the shortened code has the displayed three-coordinate
parametrization, and every triple yields a vector in that shortening. -/
theorem mem_six_complement_iff (f : Q 4 → 𝔽₃) :
    f ∈ shorten code ((orbitBanks 1 0)ᶜ) ↔
      f = complementField (f (cubeMask 0)) (f (cubeMask 6)) (f (cubeMask 15)) := by
  constructor
  · intro hf
    obtain ⟨hc, hz⟩ := mem_shorten.mp hf
    have hzero (p : Mask) (hp : cubeMask p ∈ orbitBanks 1 0) :
        f (cubeMask p) = 0 := hz _ (fun h => mem_compl.mp h hp)
    have h3 := hzero 3 (by decide +kernel)
    have h5 := hzero 5 (by decide +kernel)
    have h9 := hzero 9 (by decide +kernel)
    have h2 := hzero 2 (by decide +kernel)
    have h4 := hzero 4 (by decide +kernel)
    have hrow₂ := (mem_code _).mp hc (cubeMask 2)
    have hrow₄ := (mem_code _).mp hc (cubeMask 4)
    simp only [huangRow, ← decode_flip, Fin.sum_univ_four] at hrow₂ hrow₄
    change (1 : 𝔽₃) * f (cubeMask 3) + (-1) * f (cubeMask 0) +
      (-1) * f (cubeMask 6) + 1 * f (cubeMask 10) = f (cubeMask 2) at hrow₂
    change (1 : 𝔽₃) * f (cubeMask 5) + (-1) * f (cubeMask 6) +
      1 * f (cubeMask 0) + 1 * f (cubeMask 12) = f (cubeMask 4) at hrow₄
    rw [h2, h3] at hrow₂
    rw [h4, h5] at hrow₄
    have h10 : f (cubeMask 10) = f (cubeMask 0) + f (cubeMask 6) := by
      linear_combination hrow₂
    have h12 : f (cubeMask 12) = f (cubeMask 6) - f (cubeMask 0) := by
      linear_combination hrow₄
    have hEven : (fun i => f (cubeMask (evenMask i))) =
        evenData (f (cubeMask 0)) (f (cubeMask 6)) (f (cubeMask 15)) := by
      funext i
      fin_cases i
      · rfl
      · exact h3
      · exact h5
      · rfl
      · exact h9
      · exact h10
      · exact h12
      · rfl
    funext p
    obtain ⟨q, rfl⟩ := cubeMask.surjective p
    rw [complementField, Equiv.symm_apply_apply, ← hEven]
    exact (completeField_of_fixed f ((mem_code _).mp hc) q).symm
  · intro h
    exact h.symm ▸ fields_shorten _ _ _

private def weights : List Nat :=
  (List.finRange 3).flatMap fun x => (List.finRange 3).flatMap fun y =>
    (List.finRange 3).map fun z => (support (complementField (x.val : 𝔽₃) y.val z.val)).card

/-- The 26 nonzero vectors have four weights of five, eight of six, and
fourteen of eight. Each projective line accounts for two of these vectors. -/
theorem six_complement_weight_distribution :
    weights.count 0 = 1 ∧ weights.count 5 = 4 ∧ weights.count 6 = 8 ∧ weights.count 8 = 14 := by
  decide +kernel

#print axioms mem_six_complement_iff
#print axioms six_complement_weight_distribution

end Q9SixPureComplement
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
