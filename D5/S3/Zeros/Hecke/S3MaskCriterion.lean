/- GID: D5/S3/Zeros/Hecke/S3MaskCriterion
   generality: G
   mirror-B: D5/B/S3/Zeros/Hecke/S3MaskCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact S3 character kernels for all-power progression twist masks. -/

import OmegaBuild.Commands
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Order.Ring.Basic

/-! The standard and permutation S3 characters distinguish exact all-power twist kernels. -/

compile_only_with_mathlib

set_option maxRecDepth 10000

namespace D5.S3.Zeros.Hecke.S3MaskCriterion

private abbrev S3 := Equiv.Perm (Fin 3)

/-- The permutation action on the augmentation basis e₀-e₂, e₁-e₂. -/
private def standardMatrix (σ : S3) : Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j =>
    (if σ j.castSucc = i.castSucc then 1 else 0) -
    (if σ 2 = i.castSucc then 1 else 0)

set_option maxHeartbeats 1000000 in
/-- The two-dimensional rational standard matrix representation. -/
private def standardMatrices : S3 →* Matrix (Fin 2) (Fin 2) ℚ where
  toFun := standardMatrix
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

/-- The standard representation, as a representation by linear endomorphisms. -/
noncomputable def standardRepresentation : Representation ℚ (Equiv.Perm (Fin 3)) (Fin 2 → ℚ) where
  toFun σ := (standardMatrices σ).toLin'
  map_one' := by
    change (standardMatrices 1).toLin' = LinearMap.id
    rw [map_one, Matrix.toLin'_one]
  map_mul' σ τ := by
    change (standardMatrices (σ * τ)).toLin' =
      (standardMatrices σ).toLin' * (standardMatrices τ).toLin'
    rw [map_mul, Matrix.toLin'_mul, Module.End.mul_eq_comp]

/-- The trace character of the standard two-dimensional representation. -/
noncomputable def standardCharacter (σ : Equiv.Perm (Fin 3)) : ℚ :=
  LinearMap.trace ℚ (Fin 2 → ℚ) (standardRepresentation σ)

set_option maxHeartbeats 1000000 in
private theorem standard_trace_fixed_points :
    ∀ σ : S3, (standardMatrix σ).trace =
      (Fintype.card {i : Fin 3 // σ i = i} : ℚ) - 1 := by
  decide +kernel

/-- The actual standard character is the permutation character minus the trivial character. -/
private theorem standard_character (σ : S3) :
    standardCharacter σ =
      (Fintype.card {i : Fin 3 // σ i = i} : ℚ) - 1 := by
  change LinearMap.trace ℚ (Fin 2 → ℚ) (standardMatrix σ).toLin' = _
  rw [Matrix.trace_toLin'_eq]
  exact standard_trace_fixed_points σ

set_option maxHeartbeats 1000000 in
private theorem fixed_points_minus_one_zero :
    ∀ σ : S3,
      ((Fintype.card {i : Fin 3 // σ i = i} : ℚ) - 1 = 0 ↔
        Equiv.Perm.sign σ ≠ 1) := by
  decide +kernel

private theorem standard_character_zero_iff (σ : S3) :
    standardCharacter σ = 0 ↔ Equiv.Perm.sign σ ≠ 1 := by
  rw [standard_character]
  exact fixed_points_minus_one_zero σ

/-- The character obtained by adjoining the trivial summand to the standard action. -/
noncomputable def permutationCharacter (σ : Equiv.Perm (Fin 3)) : ℚ :=
  1 + standardCharacter σ

private theorem permutation_character (σ : S3) :
    permutationCharacter σ = (Fintype.card {i : Fin 3 // σ i = i} : ℚ) := by
  rw [permutationCharacter, add_comm]
  exact eq_sub_iff_add_eq.mp (standard_character σ)

set_option maxHeartbeats 1000000 in
private theorem fixed_points_nonzero_or_cube :
    ∀ σ : S3, (Fintype.card {i : Fin 3 // σ i = i} : ℚ) ≠ 0 ∨ σ ^ 3 = 1 := by
  decide +kernel

private theorem permutation_nonzero_or_cube (σ : S3) :
    permutationCharacter σ ≠ 0 ∨ σ ^ 3 = 1 := by
  rw [permutation_character]
  exact fixed_points_nonzero_or_cube σ

private theorem permutation_one_ne_zero : permutationCharacter (1 : S3) ≠ 0 := by
  rw [permutation_character]
  decide +kernel

/-- Complete all-power blindness is exactly the stated character-kernel inclusion.
The auxiliary character need not be quadratic. -/
theorem mask_vanishes_iff_kernel_inclusion
    {G A : Type*} [Group G] [Monoid A]
    (π : G →* Equiv.Perm (Fin 3)) (u : G →* A) (η : G →* ℚˣ) :
    (∀ (g : G) (m : ℕ), u g ^ m = 1 →
      (1 - (η g : ℚ) ^ m) * standardCharacter (π g ^ m) = 0) ↔
    u.ker ⊓ (Equiv.Perm.sign.comp π).ker ≤ η.ker := by
  constructor
  · intro h g hg
    change u g = 1 ∧ Equiv.Perm.sign (π g) = 1 at hg
    have hzero := h g 1 (by simpa only [pow_one] using hg.1)
    have htrace : standardCharacter (π g) ≠ 0 := by
      intro hz
      exact ((standard_character_zero_iff (π g)).mp hz) hg.2
    have hmul : (1 - (η g : ℚ)) * standardCharacter (π g) = 0 := by
      simpa only [pow_one] using hzero
    have heta : 1 - (η g : ℚ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right htrace
    change η g = 1
    apply Units.ext
    change (η g : ℚ) = 1
    exact (sub_eq_zero.mp heta).symm
  · intro hk g m hu
    by_cases hs : Equiv.Perm.sign (π g ^ m) = 1
    · have hmem : g ^ m ∈ u.ker ⊓ (Equiv.Perm.sign.comp π).ker := by
        constructor
        · change u (g ^ m) = 1
          simpa only [map_pow] using hu
        · change Equiv.Perm.sign (π (g ^ m)) = 1
          simpa only [map_pow] using hs
      have heta : η (g ^ m) = 1 := hk hmem
      have heunit : η g ^ m = 1 := by
        simpa only [map_pow] using heta
      have he := congrArg (fun z : ℚˣ => (z : ℚ)) heunit
      change (η g : ℚ) ^ m = 1 at he
      rw [he, sub_self, zero_mul]
    · rw [(standard_character_zero_iff (π g ^ m)).mpr hs, mul_zero]

/-- Unlike the standard summand, the full permutation character loses precisely the
twists already invisible to the progression observation. Cubing detects a three-cycle. -/
theorem permutation_mask_vanishes_iff_kernel_inclusion
    {G A : Type*} [Group G] [Monoid A]
    (π : G →* Equiv.Perm (Fin 3)) (u : G →* A) (η : G →* ℚˣ) :
    (∀ (g : G) (m : ℕ), u g ^ m = 1 →
      (1 - (η g : ℚ) ^ m) * permutationCharacter (π g ^ m) = 0) ↔
    u.ker ≤ η.ker := by
  constructor
  · intro h g hg
    have hu : u g = 1 := hg
    have hmask (m : ℕ) :
        (1 - (η g : ℚ) ^ m) * permutationCharacter (π g ^ m) = 0 :=
      h g m (by rw [hu, one_pow])
    have heta_pow {m : ℕ} (hb : permutationCharacter (π g ^ m) ≠ 0) :
        (η g : ℚ) ^ m = 1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp (hmask m)).resolve_right hb)).symm
    change η g = 1
    apply Units.ext
    change (η g : ℚ) = 1
    rcases permutation_nonzero_or_cube (π g) with hb | hc
    · simpa only [pow_one] using heta_pow (m := 1) (by simpa only [pow_one] using hb)
    · have hb : permutationCharacter (π g ^ 3) ≠ 0 := by
        rw [hc]
        exact permutation_one_ne_zero
      exact (Odd.pow_inj (by decide : Odd 3)).mp
        (by simpa only [one_pow] using heta_pow hb)
  · intro hk g m hu
    have hmem : g ^ m ∈ u.ker := by
      change u (g ^ m) = 1
      simpa only [map_pow] using hu
    have heta : η (g ^ m) = 1 := hk hmem
    have heunit : η g ^ m = 1 := by
      simpa only [map_pow] using heta
    have he := congrArg (fun z : ℚˣ => (z : ℚ)) heunit
    change (η g : ℚ) ^ m = 1 at he
    rw [he, sub_self, zero_mul]

#print axioms mask_vanishes_iff_kernel_inclusion
#print axioms permutation_mask_vanishes_iff_kernel_inclusion

end D5.S3.Zeros.Hecke.S3MaskCriterion
