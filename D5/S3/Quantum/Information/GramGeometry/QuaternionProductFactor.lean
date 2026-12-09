/- GID: D5/S3/Quantum/Information/GramGeometry/QuaternionProductFactor
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/QuaternionProductFactor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Norm composition for rectangular quaternion coordinates and their unit right slices. -/

import D5.S3.Quantum.Foundation.FlatRealCompositionGram
import Mathlib.Algebra.Quaternion

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Quaternion

namespace D5.S3.Quantum.Information.GramGeometry.QuaternionProductFactor

open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)

private abbrev coordinates : ℍ[ℝ] ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)

private abbrev basisUnit (i : Fin 4) : ℍ[ℝ] :=
  (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).symm (Pi.single i 1)

/-- The coordinate matrix of quaternion multiplication with the two inputs
restricted to their initial coordinate subspaces. -/
def factor {m n : ℕ} (hm : m ≤ 4) (hn : n ≤ 4) :
    Matrix (Fin 4) (Fin m × Fin n) ℝ :=
  fun k ij =>
    QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)
      ((QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).symm
          (Pi.single (Fin.castLE hm ij.1) 1) *
        (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).symm
          (Pi.single (Fin.castLE hn ij.2) 1)) k

private theorem coordinates_norm (q : ℍ[ℝ]) :
    coordinates q ⬝ᵥ coordinates q = Quaternion.normSq q := by
  simp [dotProduct, Fin.sum_univ_four, Quaternion.normSq_def', pow_two]

private theorem coordinates_basis_sum {m : ℕ} (hm : m ≤ 4) (u : Fin m → ℝ) :
    coordinates (∑ i, u i • basisUnit (Fin.castLE hm i)) =
      Function.extend (Fin.castLEEmb hm) u 0 := by
  classical
  let e := Fin.castLEEmb hm
  have h (i : Fin m) : coordinates (basisUnit (Fin.castLE hm i)) = Pi.single (Fin.castLE hm i) 1 :=
    coordinates.apply_symm_apply _
  simp only [map_sum, map_smul, h]
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  change (∑ i : Fin m, if k = e i then u i else 0) = Function.extend e u 0 k
  by_cases hk : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [e.injective.extend_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact ite_eq_right (fun he => hj (e.injective he.symm))
    · simp
  · have hv : Function.extend e u 0 k = 0 :=
      Function.extend_apply' (f := e) u 0 k hk
    rw [hv]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hki => hk ⟨i, hki.symm⟩)

private theorem extension_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (u : α → ℝ) :
    Function.extend e u 0 ⬝ᵥ Function.extend e u 0 = u ⬝ᵥ u := by
  classical
  let v := Function.extend e u 0
  change ∑ k, v k * v k = ∑ i, u i * u i
  calc
    _ = ∑ k ∈ Finset.univ.map e, v k * v k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hz : v k = 0 := Function.extend_apply' (f := e) u 0 k
        (fun ⟨i, hi⟩ => hk (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩))
      rw [hz, mul_zero]
    _ = _ := by
      rw [Finset.sum_map]
      simp only [v, e.injective.extend_apply]

private theorem factor_mulVec {m n : ℕ} (hm : m ≤ 4) (hn : n ≤ 4)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    factor hm hn *ᵥ productVector u v =
      coordinates ((∑ i, u i • basisUnit (Fin.castLE hm i)) *
        (∑ j, v j • basisUnit (Fin.castLE hn j))) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, productVector, factor, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum, map_sum, Finset.sum_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Rectangular quaternion coordinate restrictions retain the product norm,
including when one of the two input dimensions is zero. -/
theorem factor_norm (m n : Fin 5) (u : Fin m.val → ℝ) (v : Fin n.val → ℝ) :
    let w := factor (Nat.le_of_lt_succ m.isLt) (Nat.le_of_lt_succ n.isLt) *ᵥ productVector u v
    w ⬝ᵥ w = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  dsimp only
  rw [factor_mulVec, coordinates_norm, map_mul, ← coordinates_norm, ← coordinates_norm,
    coordinates_basis_sum, coordinates_basis_sum, extension_dotProduct, extension_dotProduct]

/-- Right multiplication by one standard quaternion unit, expressed on all
four coordinates of the left input. -/
def rightSlice (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun k i => factor (m := 4) (n := 4) le_rfl le_rfl k (i,j)

/-- A unit right input makes the full left-coordinate matrix coisometric. -/
theorem rightSlice_coisometry (j : Fin 4) :
    let A := rightSlice j
    A * Aᵀ = 1 := by
  dsimp only
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [rightSlice, factor, QuaternionAlgebra.equivTuple_symm_apply, Pi.single_apply,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

end D5.S3.Quantum.Information.GramGeometry.QuaternionProductFactor
