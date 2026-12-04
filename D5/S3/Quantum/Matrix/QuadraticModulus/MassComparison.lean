/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/MassComparison
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/MassComparison
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: The attained same-covariance price dominates its same-data mass relaxation. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.PriceComparison
import Mathlib.Topology.Order.Compact

/-!
# The same-data mass relaxation

The mass sphere retains the full complex cancellation. Its objective uses
one fixed matrix N and one fixed coupling K. Every covariance-compatible
factor has the original scalar mass and exactly the original N-energy.
The evaluated covariance attainer is a literal member of this sphere.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace D5.S3.Quantum.Matrix.QuadraticModulus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev ColumnSpace (ι : Type*) := EuclideanSpace ℂ (ι × Fin 2)

def columnVector (W : Matrix ι (Fin 2) ℂ) : ColumnSpace ι :=
  WithLp.toLp 2 (fun p => W p.1 p.2)

def columnArray (x : ColumnSpace ι) : Matrix ι (Fin 2) ℂ :=
  fun i a => x (i, a)

private theorem columnArray_columnVector (W : Matrix ι (Fin 2) ℂ) :
    columnArray (columnVector W) = W := rfl

/-- Trace mass is the actual squared Hilbert norm of BOTH complex columns. -/
theorem trace_covariance_eq_column_norm_sq (W : Matrix ι (Fin 2) ℂ) :
    (columnCovariance W).trace.re = ‖columnVector W‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [columnCovariance, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum,
    Fintype.sum_prod_type, columnVector, PiLp.toLp_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  simpa [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply, pow_two]

/-- The relaxation fixes only the original scalar mass, while retaining
all complex cancellation equations. It does not assert that its other
points have the original matrix covariance or reconstruct the same P. -/
def cancellationMassSphere (h : Fin 2 → ℝ) (B : Fin 2 → Matrix ι ι ℂ)
    (W₀ : Matrix ι (Fin 2) ℂ) : Set (ColumnSpace ι) :=
  Metric.sphere 0 ‖columnVector W₀‖ ∩
    {x | blockCancellation h B (columnArray x) = 0}

private theorem continuous_columnArray :
    Continuous (columnArray : ColumnSpace ι → Matrix ι (Fin 2) ℂ) := by
  fun_prop [columnArray]

private theorem continuous_blockCancellation (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) :
    Continuous (fun x : ColumnSpace ι => blockCancellation h B (columnArray x)) := by
  unfold blockCancellation
  fun_prop [columnArray, Matrix.mulVec, dotProduct]

private theorem isCompact_cancellationMassSphere (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (W₀ : Matrix ι (Fin 2) ℂ) :
    IsCompact (cancellationMassSphere h B W₀) := by
  exact (isCompact_sphere (0 : ColumnSpace ι) ‖columnVector W₀‖).inter_right
    (isClosed_eq (continuous_blockCancellation h B) continuous_const)

private theorem initial_mem_massSphere (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (W₀ : Matrix ι (Fin 2) ℂ)
    (h₀ : blockCancellation h B W₀ = 0) :
    columnVector W₀ ∈ cancellationMassSphere h B W₀ := by
  exact ⟨by simp, h₀⟩

/-- The quadratic trace term uses the SAME matrix covariance. -/
def massEnergy (N : Matrix ι ι ℂ) (K : Matrix ι (Fin 2) ℂ)
    (x : ColumnSpace ι) : ℝ :=
  (N * columnCovariance (columnArray x)).trace.re -
    2 * (Kᴴ * columnArray x).trace.re

private theorem continuous_massEnergy (N : Matrix ι ι ℂ)
    (K : Matrix ι (Fin 2) ℂ) : Continuous (massEnergy N K) := by
  unfold massEnergy columnCovariance
  fun_prop [columnArray]

/-- For one literal matrix N, every mass, including zero, has an attained
primal minimum whenever the original factor satisfies cancellation. -/
theorem attained_mass_energy (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (N : Matrix ι ι ℂ)
    (K W₀ : Matrix ι (Fin 2) ℂ) (h₀ : blockCancellation h B W₀ = 0) :
    IsLeast (massEnergy N K '' cancellationMassSphere h B W₀)
      (sInf (massEnergy N K '' cancellationMassSphere h B W₀)) := by
  exact ((isCompact_cancellationMassSphere h B W₀).image
    (continuous_massEnergy N K)).isLeast_sInf
      ⟨_, ⟨columnVector W₀, initial_mem_massSphere h B W₀ h₀, rfl⟩⟩

private theorem compatible_mem_massSphere (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (W W₀ : Matrix ι (Fin 2) ℂ)
    (hW : W ∈ compatibleFiber h B (columnCovariance W₀)) :
    columnVector W ∈ cancellationMassSphere h B W₀ := by
  constructor
  · simp only [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← trace_covariance_eq_column_norm_sq,
      ← trace_covariance_eq_column_norm_sq, hW.1]
  · exact hW.2

/-- The evaluated covariance minimum dominates the SAME-data mass minimum.
The proof inserts the physical covariance maximizer into the mass sphere;
it never independently fits its mass, energy, coupling or cancellation. -/
theorem mass_minimum_le_covariance_value (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (N : Matrix ι ι ℂ)
    (F K W₀ : Matrix ι (Fin 2) ℂ)
    (hC : columnCovariance W₀ = columnCovariance F)
    (h₀ : blockCancellation h B W₀ = 0) :
    sInf (massEnergy N K '' cancellationMassSphere h B W₀) ≤
      (N * columnCovariance F).trace.re - 2 * fiberSupportValue h B F K := by
  obtain ⟨W, hW, he⟩ := exists_compatible_pairing_attainer h B F K W₀ hC h₀
  have hm := compatible_mem_massSphere h B W W₀ (by simpa only [hC] using hW)
  have hl := (attained_mass_energy h B N K W₀ h₀).2
    (Set.mem_image_of_mem (massEnergy N K) hm)
  simpa only [massEnergy, columnArray_columnVector, hW.1, he] using hl

/-- The fixed-block full price uses the SAME h,B,N,K and actual initial
modulus when compared with the mass relaxation. The diagonal and full
original trace terms are retained on both sides. -/
theorem fixed_block_price_ge_same_data_mass (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ)
    (D : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (E : Fin 2 → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (N : Matrix ι ι ℂ) (F W₀ : Matrix ι (Fin 2) ℂ)
    (hC : columnCovariance W₀ = columnCovariance F)
    (h₀ : blockCancellation h B W₀ = 0) :
    (D * quadraticModulus (blockOriginal h B W₀)).trace.re -
        diagonalTestPairing h B E - (N * columnCovariance F).trace.re +
        sInf (massEnergy N (testCoupling E) '' cancellationMassSphere h B W₀) ≤
      fixedBlockPriceValue h B D E F W₀ := by
  have hm := mass_minimum_le_covariance_value h B N F (testCoupling E) W₀ hC h₀
  unfold fixedBlockPriceValue
  linarith

/-- At zero actual matrix covariance, the mass sphere and compatible
fiber are both singletons. Their energy contributions are EXACTLY zero,
even for a nonzero forcing test. This is a primal statement and claims no
zero-mass dual attainment or inverse on a kernel. -/
theorem zero_covariance_mass_and_price (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ)
    (D : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (E : Fin 2 → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)
    (N : Matrix ι ι ℂ) :
    cancellationMassSphere h B (0 : Matrix ι (Fin 2) ℂ) = {0} ∧
      sInf (massEnergy N (testCoupling E) ''
        cancellationMassSphere h B (0 : Matrix ι (Fin 2) ℂ)) = 0 ∧
      fixedBlockPriceValue h B D E 0 0 =
        (D * quadraticModulus (blockOriginal h B 0)).trace.re - diagonalTestPairing h B E := by
  have hs : cancellationMassSphere h B (0 : Matrix ι (Fin 2) ℂ) = {0} := by
    ext x
    constructor
    · intro hx
      have hn := hx.1
      simp only [Metric.mem_sphere, dist_zero_right, columnVector,
        Matrix.zero_apply, PiLp.toLp_zero, norm_zero] at hn
      exact norm_eq_zero.mp hn
    · rintro rfl
      constructor
      · simp [columnVector]
      · ext i
        simp [columnArray, blockCancellation, Matrix.mulVec, dotProduct]
  refine ⟨hs, ?_, ?_⟩
  · rw [hs]
    simp [massEnergy, columnArray, columnCovariance]
  · simp only [fixedBlockPriceValue, fiberSupportValue_zero_factor, mul_zero, sub_zero]

end D5.S3.Quantum.Matrix.QuadraticModulus
