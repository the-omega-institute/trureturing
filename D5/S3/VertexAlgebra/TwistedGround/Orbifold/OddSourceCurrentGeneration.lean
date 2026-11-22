/- GID: D5/S3/VertexAlgebra/TwistedGround/Orbifold/OddSourceCurrentGeneration
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/Orbifold/OddSourceCurrentGeneration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One-mode generation of the actual lattice minus eigenspace from a vacuum current. -/

import D5.S3.VertexAlgebra.LatticeActualConformalState
import D5.S3.VertexAlgebra.LatticeInvolution
import D5.S3.VertexAlgebra.StateField.SkewSymmetry

/-! A cutoff over all charge sectors isolates a single Heisenberg contraction
in the supported skew-symmetry sum. The resulting positive fixed-state mode
recovers the given odd vector from a vacuum current. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.LatticeInvolution

open LatticeGeneratingFieldLocality (Carrier LatticeData)
open LatticeFiniteNegativeGeneration (neutralMode)
open LatticeAllStateReconstruction (mu)
open LatticeActualConformalState (currentState current_state_field)
open LatticeActualVertexAlgebra (actualVertexAlgebra)
open LatticeSugawaraConformal (translation)
open LatticeSugawaraCurrents (vectorFrequencyBound neutralMode_vanish
  neutralMode_heisenberg neutralField_ncoeff)
open scoped BigOperators VertexOperator

/-- Every vector in the actual minus eigenspace is one positive fixed-state
mode on the vacuum current of a colour with nonzero diagonal Gram entry.
The proof uses the finite coefficient of StateField.SkewSymmetry.skew_symmetry
as in NormFourFixedPeirce.orbit_quadratic_one. Heisenberg commutation leaves
only the zeroth translation term, whose scalar is inverted over ℂ.
The cutoff is taken over all charge sectors of the input. The vacuum-current
presentation used by the odd-source field follows from current_state_creation
and neutralField_ncoeff. -/
theorem minusSpace_exists_fixed_mode_currentState (D : LatticeData) (i : Fin D.rank)
    (hi : D.G i i ≠ 0) (u : Carrier D) (hu : u ∈ minusSpace D) :
    ∃ (N : ℤ) (a : FixedCarrier D),
      0 < N ∧ mu D a.val N (currentState D i) = u := by
  classical
  let N : ℤ := (vectorFrequencyBound D u : ℤ) + 1
  have hbound : (vectorFrequencyBound D u : ℤ) < N := by
    dsimp only [N]
    omega
  have hN : 0 < N := lt_of_le_of_lt (Int.natCast_nonneg _) hbound
  have hvanish (r : ℤ) (hr : N ≤ r) : neutralMode D i r u = 0 :=
    neutralMode_vanish D i u r (lt_of_lt_of_le hbound hr)
  let a := neutralMode D i (-N) u
  have huOdd : theta D u = -u := by
    simpa only [neg_one_smul] using (mem_eigenspace D (-1) u).mp hu
  have ha : a ∈ fixedSpace D := by
    rw [mem_fixedSpace]
    dsimp only [a]
    rw [theta_neutralMode, huOdd, map_neg, neg_neg]
  have hcurrent (r : ℤ) (hr : N ≤ r) :
      mu D (currentState D i) r a =
        (if r = N then (r : ℂ) * (D.G i i : ℂ) else 0) • u := by
    rw [mu, current_state_field, neutralField_ncoeff]
    have h := LinearMap.congr_fun (neutralMode_heisenberg D i i r (-N)) u
    have hindex : r + -N = 0 ↔ r = N := by omega
    simpa only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      Module.End.one_apply, hvanish r hr, map_zero, sub_zero, hindex, a] using h
  have hskew := ((StateField.SkewSymmetry.skew_symmetry (actualVertexAlgebra D)
    a (currentState D i)).1 N).2
  change mu D a N (currentState D i) = ∑ᶠ j : ℕ,
    (((-1 : ℂ) ^ (N + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
      (translation D ^ j) (mu D (currentState D i) (N + (j : ℤ)) a) at hskew
  let c : ℂ := (-1 : ℂ) ^ (N + 1) * ((N : ℂ) * (D.G i i : ℂ))
  have hrecover : mu D a N (currentState D i) = c • u := by
    rw [hskew, finsum_eq_single _ 0]
    · simp only [Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_zero, Module.End.one_apply, hcurrent N le_rfl, ite_true, smul_smul, c]
    · intro j hj
      have hle : N ≤ N + (j : ℤ) := by omega
      have hne : N + (j : ℤ) ≠ N := by omega
      rw [hcurrent _ hle, ite_eq_right hne, zero_smul, map_zero, smul_zero]
  have hc : c ≠ 0 := by
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
    have hGc : (D.G i i : ℂ) ≠ 0 := by exact_mod_cast hi
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (mul_ne_zero hNc hGc)
  refine ⟨N, ⟨c⁻¹ • a, (fixedSpace D).smul_mem c⁻¹ ha⟩, hN, ?_⟩
  change mu D (c⁻¹ • a) N (currentState D i) = u
  have hscaled := congrArg (fun v : Carrier D => c⁻¹ • v) hrecover
  simpa only [mu, map_smul, VertexOperator.ncoeff, Pi.smul_apply, LinearMap.smul_apply,
    smul_smul, inv_mul_cancel₀ hc, one_smul] using hscaled

end D5.S3.VertexAlgebra.LatticeInvolution
