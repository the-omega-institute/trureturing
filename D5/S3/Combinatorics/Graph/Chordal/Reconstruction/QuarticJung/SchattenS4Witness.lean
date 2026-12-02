/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Witness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/SchattenS4Witness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit four-point Schatten witness built from three Pauli blocks. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Trace
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic

/-! # A four-site Schatten witness in complex matrix order six -/

namespace SimpleGraph.QuarticJung

open Matrix Complex
open scoped BigOperators

private abbrev RatMatrix6 := Matrix (Fin 6) (Fin 6) ℚ
private abbrev RatMatrix2 := Matrix (Fin 2) (Fin 2) ℚ

private def signs : Fin 4 → Fin 3 → ℚ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

-- In each block, the smaller remaining generator is the off-diagonal Pauli
-- matrix and the larger remaining generator is the diagonal Pauli matrix.
private def siteBlock (i : Fin 4) (block : Fin 3) : RatMatrix2 :=
  let c := (9 / 8 : ℚ) * signs i block
  let s := signs i (if block = 0 then 1 else 0)
  let d := signs i (if block = 2 then 1 else 2)
  !![c + d, s; s, c - d]

private def blockIndex : Fin 2 × Fin 3 ≃ Fin 6 :=
  (Equiv.prodComm (Fin 2) (Fin 3)).trans finProdFinEquiv

private def assemble : (Fin 3 → RatMatrix2) →+* RatMatrix6 :=
  (Matrix.reindexRingEquiv ℚ blockIndex).toRingHom.comp
    (Matrix.blockDiagonalRingHom (Fin 2) (Fin 3) ℚ)

private def rationalWitness (i : Fin 4) : RatMatrix6 :=
  assemble (siteBlock i)

private noncomputable def castMatrix : RatMatrix6 →+* Matrix6 :=
  (Rat.castHom ℂ).mapMatrix

/-- The four even-product sign rows applied to the three block generators. -/
noncomputable def schattenWitness (i : Fin 4) : Matrix6 :=
  castMatrix (rationalWitness i)

private theorem trace_assemble (B : Fin 3 → RatMatrix2) :
    (assemble B).trace = ∑ k, (B k).trace := by
  rw [← Matrix.trace_blockDiagonal B]
  change (∑ i : Fin 6, Matrix.blockDiagonal B (blockIndex.symm i) (blockIndex.symm i)) = _
  exact Fintype.sum_equiv blockIndex.symm _ _ (fun _ => rfl)

private theorem trace_castMatrix (B : RatMatrix6) : (castMatrix B).trace.re = (B.trace : ℝ) := by
  have h := AddMonoidHom.map_trace (Rat.castHom ℂ) B
  change (B.trace : ℂ) = (castMatrix B).trace at h
  rw [← h, ← map_ratCast Complex.ofRealHom B.trace]
  rfl

private theorem site_symmetry : ∀ i : Fin 4, ∀ j k : Fin 2, ∀ b : Fin 3,
    siteBlock i b j k = siteBlock i b k j := by decide +kernel

/-- All four sites are Hermitian. -/
private theorem schatten_witness_hermitian (i : Fin 4) : (schattenWitness i).IsHermitian := by
  change (schattenWitness i)ᴴ = schattenWitness i
  ext j k
  change star ((rationalWitness i k j : ℚ) : ℂ) = (rationalWitness i j k : ℂ)
  rw [show star ((rationalWitness i k j : ℚ) : ℂ) = (rationalWitness i k j : ℂ) from
    map_ratCast (starRingEnd ℂ) _]
  apply congrArg (fun q : ℚ => (q : ℂ))
  change (Matrix.blockDiagonal (siteBlock i) (blockIndex.symm k) (blockIndex.symm j)) =
    (Matrix.blockDiagonal (siteBlock i) (blockIndex.symm j) (blockIndex.symm k))
  rcases hK : blockIndex.symm k with ⟨k', bK⟩
  rcases hJ : blockIndex.symm j with ⟨j', bJ⟩
  rw [Matrix.blockDiagonal_apply, Matrix.blockDiagonal_apply]
  split
  · rename_i h
    rw [ite_eq_left h.symm, ← h]
    exact site_symmetry i _ _ _
  · rename_i h
    rw [ite_eq_right (Ne.symm h)]

private theorem block_norms : ∀ i : Fin 4,
    (∑ k : Fin 3, (siteBlock i k ^ 4).trace) = (255459 / 2048 : ℚ) := by decide +kernel

private theorem block_distances : ∀ i j : Fin 4, i ≠ j →
    (∑ k : Fin 3, ((siteBlock i k - siteBlock j k) ^ 4).trace) = (49953 / 64 : ℚ) := by decide +kernel

private def cubeEntry (k : Fin 3) (j l : Fin 2) : ℚ :=
  ∑ i : Fin 4, (siteBlock i k ^ 3) j l

private theorem block_cube_entries : ∀ k j l, cubeEntry k j l = 0 := by decide +kernel

private theorem block_cubes (k : Fin 3) : ∑ i : Fin 4, (siteBlock i k) ^ 3 = 0 := by
  ext j l
  simp only [Matrix.sum_apply, Matrix.zero_apply]
  exact block_cube_entries k j l

private theorem trace_cost_assemble (B : Fin 3 → RatMatrix2)
    (hB : (castMatrix (assemble B)).IsHermitian) :
    schatten4Pow (castMatrix (assemble B)) = ((∑ k, (B k ^ 4).trace : ℚ) : ℝ) := by
  rw [(schatten4Pow_properties _).2 hB, ← map_pow castMatrix, trace_castMatrix,
    ← map_pow assemble, trace_assemble]
  simp only [Pi.pow_apply]

/-- All sites have the same fourth-power Schatten cost at the origin. -/
private theorem schatten_witness_norm (i : Fin 4) :
    schatten4Pow (schattenWitness i) = 255459 / 2048 := by
  change schatten4Pow (castMatrix (assemble (siteBlock i))) = _
  rw [trace_cost_assemble _ (schatten_witness_hermitian i), block_norms]
  norm_num

/-- The fourth power of every distinct pair distance is the same. -/
private theorem schatten_witness_pair {i j : Fin 4} (h : i ≠ j) :
    schatten4Pow (schattenWitness i - schattenWitness j) = 49953 / 64 := by
  have he : schattenWitness i - schattenWitness j =
      castMatrix (assemble (siteBlock i - siteBlock j)) := by
    simp only [schattenWitness, rationalWitness, map_sub]
  have hH : (castMatrix (assemble (siteBlock i - siteBlock j))).IsHermitian := by
    rw [← he]
    exact (schatten_witness_hermitian i).sub (schatten_witness_hermitian j)
  rw [he, trace_cost_assemble _ hH]
  simp only [Pi.sub_apply, block_distances i j h]
  norm_num

/-- The site cubes cancel under the uniform law. -/
private theorem schatten_witness_cubes : ∑ i : Fin 4, (schattenWitness i) ^ 3 = 0 := by
  have hc : ∑ i : Fin 4, siteBlock i ^ 3 = 0 := by
    funext k
    simpa only [Finset.sum_apply, Pi.pow_apply, Pi.zero_apply] using block_cubes k
  simp only [schattenWitness, rationalWitness, ← map_pow castMatrix, ← map_pow assemble]
  rw [← map_sum castMatrix, ← map_sum assemble, hc, map_zero, map_zero]

private theorem hermitian_radius {Z : Matrix6} (hZ : Z.IsHermitian) :
    ∃ i, (255459 / 2048 : ℝ) ≤ schatten4Pow (schattenWitness i - Z) := by
  by_contra! h
  have lower (i : Fin 4) :
      (255459 / 2048 : ℝ) - 4 * (((schattenWitness i) ^ 3 * Z).trace).re ≤
        schatten4Pow (schattenWitness i - Z) := by
    have hi := schatten_witness_hermitian i
    rw [(schatten4Pow_properties _).2 (hi.sub hZ)]
    have hnorm := schatten_witness_norm i
    rw [(schatten4Pow_properties _).2 hi] at hnorm
    rw [← hnorm]
    exact hermitian_quartic_tangent hi hZ
  have hsum := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 4)))
    Finset.univ_nonempty (fun i _ => (lower i).trans_lt (h i))
  have hc : ∑ i : Fin 4, (((schattenWitness i) ^ 3 * Z).trace).re = 0 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, schatten_witness_cubes,
      zero_mul, Matrix.trace_zero, Complex.zero_re]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hc, mul_zero, sub_zero] at hsum
  exact (lt_irrefl _) hsum

/-- Every complex ambient center has a site at least as distant as the origin's radius. -/
private theorem schatten_witness_radius (Z : Matrix6) :
    ∃ i, (255459 / 2048 : ℝ) ≤ schatten4Pow (schattenWitness i - Z) := by
  obtain ⟨i, hi⟩ := hermitian_radius (hermitianPart_properties Z 0).1
  have hc : schatten4Pow (hermitianPart (schattenWitness i - Z)) ≤
      schatten4Pow (schattenWitness i - Z) := by
    simpa [hermitianPart] using (hermitianPart_properties (schattenWitness i - Z) 0).2.2.2
  rw [(hermitianPart_properties (schattenWitness i) Z).2.1,
    (hermitianPart_properties (schattenWitness i) Z).2.2.1 (schatten_witness_hermitian i)] at hc
  exact ⟨i, hi.trans hc⟩

/-- The Pauli-block sites attain their uniform fourth-power radius against all complex centers. -/
theorem schatten_witness :
    (∀ i, (schattenWitness i).IsHermitian) ∧
    (∀ i, schatten4Pow (schattenWitness i) = 255459 / 2048) ∧
    (∀ i j, i ≠ j → schatten4Pow (schattenWitness i - schattenWitness j) = 49953 / 64) ∧
    (∑ i : Fin 4, (schattenWitness i) ^ 3 = 0) ∧
    (∀ Z : Matrix6, ∃ i, (255459 / 2048 : ℝ) ≤ schatten4Pow (schattenWitness i - Z)) :=
  ⟨schatten_witness_hermitian, schatten_witness_norm, fun _ _ => schatten_witness_pair,
    schatten_witness_cubes, schatten_witness_radius⟩

end SimpleGraph.QuarticJung
