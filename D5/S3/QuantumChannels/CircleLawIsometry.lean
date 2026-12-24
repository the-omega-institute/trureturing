/- GID: D5/S3/QuantumChannels/CircleLawIsometry
   generality: G
   mirror-B: D5/B/S3/QuantumChannels/CircleLawIsometry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A real-linear map of Hermitian matrices obeys the purity circle law on states of rank at most two exactly when its reflection is a Hilbert-Schmidt isometry. -/
import D5.S3.QuantumStates.DensitySpan
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Maps that obey the purity circle law

For a real-linear map `E` of the Hermitian matrices, `mix E η = (1 - η) id + η E` interpolates
between the identity and `E`. The circle law states that the linear entropy gained along this
segment is `η (2 - η)` times the gain at `η = 1`. The law is governed by the reflection
`2 E - id`: it holds on all states of rank at most two, at one value of `η` other than `0` and
`1`, exactly when the reflection preserves the Hilbert-Schmidt norm.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.QuantumChannels.CircleLawIsometry

open Matrix
open D5.S3.Quantum.Measurement.BasisMeasurementProjection (HermitianSpace)
open D5.S3.QuantumChannels.CoPRelativeQuantumnessRefutation (IsDensity)
open D5.S3.Quantum.QuantumChannels.ConcealmentKernelNecessityRefutation
  (all_density_tomographically_complete)
open scoped ComplexOrder

variable {d : ℕ}

/-- The squared Hilbert-Schmidt norm `Tr X²` of a Hermitian matrix. -/
def hsSq (X : HermitianSpace d) : ℝ := (trace (X.1 * X.1)).re

/-- The linear entropy `1 - Tr X²`. -/
def linearEntropy (X : HermitianSpace d) : ℝ := 1 - hsSq X

/-- The interpolation `(1 - η) id + η E`. -/
def mix (E : HermitianSpace d →ₗ[ℝ] HermitianSpace d) (η : ℝ) :
    HermitianSpace d →ₗ[ℝ] HermitianSpace d :=
  (1 - η) • LinearMap.id + η • E

/-- The reflection `2 E - id`. -/
def reflection (E : HermitianSpace d →ₗ[ℝ] HermitianSpace d) :
    HermitianSpace d →ₗ[ℝ] HermitianSpace d :=
  (2 : ℝ) • E - LinearMap.id

/-- The circle law for `E` at strength `η` and input `X`. -/
def CircleLaw (E : HermitianSpace d →ₗ[ℝ] HermitianSpace d) (η : ℝ) (X : HermitianSpace d) :
    Prop :=
  linearEntropy (mix E η X) - linearEntropy X =
    η * (2 - η) * (linearEntropy (E X) - linearEntropy X)

/-- The Hilbert-Schmidt pairing as a real bilinear form. -/
private def pairing : HermitianSpace d →ₗ[ℝ] HermitianSpace d →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => (trace (X.1 * Y.1)).re)
    (fun X Y Z => by simp [Matrix.add_mul])
    (fun c X Y => by simp)
    (fun X Y Z => by simp [Matrix.mul_add])
    (fun c X Y => by simp)

private theorem pairing_self (X : HermitianSpace d) : pairing X X = hsSq X := rfl

private theorem pairing_comm (X Y : HermitianSpace d) : pairing X Y = pairing Y X :=
  congrArg Complex.re (trace_mul_comm X.1 Y.1)

private theorem defect_identity (E : HermitianSpace d →ₗ[ℝ] HermitianSpace d) (η : ℝ)
    (X : HermitianSpace d) :
    linearEntropy (mix E η X) - linearEntropy X -
        η * (2 - η) * (linearEntropy (E X) - linearEntropy X) =
      1 / 2 * η * (1 - η) * (hsSq (reflection E X) - hsSq X) := by
  simp only [linearEntropy, ← pairing_self, mix, reflection, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_sub, map_smul,
    smul_eq_mul, pairing_comm (E X) X]
  ring

/-- The change of the Hilbert-Schmidt pairing under the reflection. -/
private def change (E : HermitianSpace d →ₗ[ℝ] HermitianSpace d) :
    HermitianSpace d →ₗ[ℝ] HermitianSpace d →ₗ[ℝ] ℝ :=
  pairing.compl₁₂ (reflection E) (reflection E) - pairing

private theorem change_apply (E : HermitianSpace d →ₗ[ℝ] HermitianSpace d)
    (X Y : HermitianSpace d) :
    change E X Y = pairing (reflection E X) (reflection E Y) - pairing X Y := rfl

/-- The unnormalised pure state of a vector. -/
private def ray (u : Fin d → ℂ) : HermitianSpace d :=
  ⟨vecMulVec u (star u), (posSemidef_vecMulVec_self_star u).isHermitian⟩

/-- A linear map that vanishes on all pure states vanishes on all Hermitian matrices. -/
private theorem eq_zero_of_ray {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : HermitianSpace d →ₗ[ℝ] M) (hf : ∀ u, f (ray u) = 0) : f = 0 := by
  have hle : HermitianSpace d ≤ (LinearMap.ker f).map (HermitianSpace d).subtype := by
    refine (all_density_tomographically_complete d).2.ge.trans (Submodule.span_le.mpr ?_)
    intro ρ hρ
    obtain ⟨m, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hρ.1
    rw [hv]
    exact Submodule.sum_mem _ fun i _ => ⟨ray (v i), hf (v i), rfl⟩
  ext X
  obtain ⟨Y, hY, hYX⟩ := hle X.2
  have : Y = X := Subtype.ext hYX
  exact this ▸ hY

private theorem rank_ray_add_ray_le (u v : Fin d → ℂ) :
    (vecMulVec u (star u) + vecMulVec v (star v)).rank ≤ 2 := by
  let A : Matrix (Fin d) (Fin 2) ℂ := Matrix.of fun i k => ![u i, v i] k
  let B : Matrix (Fin 2) (Fin d) ℂ := Matrix.of fun k j => ![star u j, star v j] k
  have h : vecMulVec u (star u) + vecMulVec v (star v) = A * B := by
    ext i j
    simp [A, B, vecMulVec_apply, mul_apply, Fin.sum_univ_two]
  rw [h]
  exact (rank_mul_le_left A B).trans (by simpa using rank_le_card_width A)

/-- The law on normalised states gives isometry on all positive matrices of rank at most two. -/
private theorem change_self_of_posSemidef {E : HermitianSpace d →ₗ[ℝ] HermitianSpace d} {η : ℝ}
    (h0 : η ≠ 0) (h1 : η ≠ 1)
    (h : ∀ ρ : HermitianSpace d, IsDensity ρ.1 → ρ.1.rank ≤ 2 → CircleLaw E η ρ)
    (X : HermitianSpace d) (hX : X.1.PosSemidef) (hr : X.1.rank ≤ 2) : change E X X = 0 := by
  by_cases ht : trace X.1 = 0
  · have : X = 0 := Subtype.ext (hX.trace_eq_zero_iff.mp ht)
    simp [this]
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hX.trace_nonneg
  have hreal : ((trace X.1).re : ℂ) = trace X.1 := Complex.ext rfl him
  have hne : (trace X.1).re ≠ 0 := fun hz => ht (by rw [← hreal, hz, Complex.ofReal_zero])
  set r : ℝ := (trace X.1).re
  have hdens : IsDensity (r⁻¹ • X).1 := by
    refine ⟨hX.smul (inv_nonneg.mpr hre), ?_⟩
    change trace (r⁻¹ • X.1) = 1
    rw [trace_smul, ← hreal, Complex.real_smul]
    simp [hne]
  have hrank : (r⁻¹ • X).1.rank ≤ 2 := by
    refine le_trans ?_ hr
    have : (r⁻¹ • X).1 = X.1 * ((r⁻¹ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by simp
    rw [this]
    exact rank_mul_le_left _ _
  have hlaw := defect_identity E η (r⁻¹ • X)
  rw [h _ hdens hrank, sub_self] at hlaw
  have hz : change E (r⁻¹ • X) (r⁻¹ • X) = 0 :=
    (mul_eq_zero.mp hlaw.symm).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) h0) (sub_ne_zero.mpr h1.symm))
  simpa [hne] using hz

/-- For a real-linear map `E` of the Hermitian matrices, the defect of the circle law is
`η (1 - η) / 2` times the change of the squared Hilbert-Schmidt norm under `2 E - id`. At any
strength other than `0` and `1`, the law on density matrices of rank at most two is equivalent to
`2 E - id` preserving the Hilbert-Schmidt norm, which gives the law for every Hermitian matrix
and every real strength. -/
theorem circle_law_iff_reflection_isometry
    (E : HermitianSpace d →ₗ[ℝ] HermitianSpace d) :
    (∀ (η : ℝ) (X : HermitianSpace d),
      linearEntropy (mix E η X) - linearEntropy X -
          η * (2 - η) * (linearEntropy (E X) - linearEntropy X) =
        1 / 2 * η * (1 - η) * (hsSq (reflection E X) - hsSq X)) ∧
    (∀ η : ℝ, η ≠ 0 → η ≠ 1 →
      ((∀ ρ : HermitianSpace d, IsDensity ρ.1 → ρ.1.rank ≤ 2 → CircleLaw E η ρ) ↔
        ∀ X : HermitianSpace d, hsSq (reflection E X) = hsSq X)) ∧
    ((∀ X : HermitianSpace d, hsSq (reflection E X) = hsSq X) →
      ∀ (η : ℝ) (X : HermitianSpace d), CircleLaw E η X) := by
  have hall : (∀ X : HermitianSpace d, hsSq (reflection E X) = hsSq X) →
      ∀ (η : ℝ) (X : HermitianSpace d), CircleLaw E η X := by
    intro h η X
    have := defect_identity E η X
    rw [h X, sub_self, mul_zero] at this
    exact sub_eq_zero.mp this
  refine ⟨defect_identity E, fun η h0 h1 => ⟨fun h => ?_, fun h ρ _ _ => hall h η ρ⟩, hall⟩
  have hself (u : Fin d → ℂ) : change E (ray u) (ray u) = 0 :=
    change_self_of_posSemidef h0 h1 h _ (posSemidef_vecMulVec_self_star u)
      ((rank_vecMulVec_le _ _).trans one_le_two)
  have hpolar (u v : Fin d → ℂ) : change E (ray u) (ray v) = 0 := by
    have hsum : change E (ray u + ray v) (ray u + ray v) = 0 :=
      change_self_of_posSemidef h0 h1 h _
        ((posSemidef_vecMulVec_self_star u).add (posSemidef_vecMulVec_self_star v))
        (rank_ray_add_ray_le u v)
    have hcomm : change E (ray v) (ray u) = change E (ray u) (ray v) := by
      rw [change_apply, change_apply, pairing_comm, pairing_comm (ray v)]
    simp only [map_add, LinearMap.add_apply, hself, hcomm, zero_add, add_zero] at hsum
    linarith
  have hzero : change E = 0 := eq_zero_of_ray _ fun u => eq_zero_of_ray _ (hpolar u)
  intro X
  have hX : change E X X = 0 := by rw [hzero]; rfl
  exact sub_eq_zero.mp hX

end D5.S3.QuantumChannels.CircleLawIsometry
