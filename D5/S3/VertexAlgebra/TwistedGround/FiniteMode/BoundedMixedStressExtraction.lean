/- GID: D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedMixedStressExtraction
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedMixedStressExtraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Composed infinite Hilbert shell extraction and shared noisy stress certificate. -/

import D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters
import D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressOrdered
import D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressSamples

/-! A conditional bounded certificate on the original unprojected column map.
The grading, reflected flow, column moment bounds and marked angular readouts
must be supplied by a physical realization. No cap matrix element is evaluated.
No Gram inverse, column independence or spectator factorization is assumed. -/

noncomputable section
namespace D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedMixedStressExtraction
open BoundedStressFilters BoundedStressOrdered BoundedStressSamples
open ContinuousLinearMap
variable {ι D H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]

private theorem filter_eq (b : HilbertBasis ι ℂ H) (energy : ι → ℕ) (q : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (J e : ℕ) [NeZero J] :
    shellFilter b energy q hq hq1 J e = filtered q J e (collar b energy q hq hq1) := by
  simp only [shellFilter, ZMod.dft_apply, filtered, filterWeight, Finset.smul_sum,
    smul_smul]

/-- All measured matrices use the same unprojected source columns. -/
def measurements (Z : D →L[ℂ] H) (J : ℕ) [NeZero J]
    (C : ZMod J → H →L[ℂ] H) (W U : Bool → H →L[ℂ] H)
    (p : SampleIndex J) : D →L[ℂ] D :=
  Z.adjoint.comp ((orderedTable J C W U p).comp Z)

private theorem readout_eq (Z : D →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    (energy : ι → ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (J e : ℕ) [NeZero J] (s t : ℝ) (W U : Bool → H →L[ℂ] H) :
    sampleReadout q J e s t (measurements Z J (collar b energy q hq hq1) W U) =
    approximation Z (shellFilter b energy q hq hq1 J 4)
      (shellFilter b energy q hq hq1 J e) (centered s W) (centered t U) := by
  have h := ordered_expansion q J e s t (collar b energy q hq hq1) W U
  apply_fun (fun A : H →L[ℂ] H => Z.adjoint.comp (A.comp Z)) at h
  simpa only [← filter_eq, approximation, mul_def, comp_assoc, finsetSum_comp, comp_finsetSum,
    smul_comp, comp_smul, sampleReadout, measurements] using h.symm

/-- One common `4 J^3` measurement table certifies all three modes `2,3,4`.
The two derivative errors are assumptions on columns, and all three bounded
filter replacements are proved before applying those assumptions. -/
theorem three_native_amplitudes_certificate
    (b : HilbertBasis ι ℂ H) (energy : ι → ℕ)
    (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (J : ℕ) [NeZero J] (hJ : 16 < J)
    (Z BY : D →L[ℂ] H) (LY : Fin 3 → D →L[ℂ] H)
    (W U : Bool → H →L[ℂ] H) (s t C C0 kA kB bB : ℝ) (l : Fin 3 → ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (hEsSA : IsSelfAdjoint (centered s W))
    (hZ : ‖Z‖ ≤ C)
    (hEs : ‖centered s W‖ ≤ 1 / s) (hDt : ‖centered t U‖ ≤ 1 / t)
    (hB : ‖(centered s W).comp ((shell b energy 4).comp Z) - BY‖ ≤ kB * s ^ 2)
    (hBY : ‖BY‖ ≤ bB)
    (hA : ∀ n : Fin 3,
      ‖(shell b energy (4 + 3 * (n.val + 2))).comp
        ((centered t U).comp ((shell b energy 4).comp Z)) - LY n‖ ≤ kA * t ^ 2 * C0)
    (hLY : ∀ n : Fin 3, ‖LY n‖ ≤ l n * C0)
    (V : SampleIndex J → D →L[ℂ] D) (η : ℝ)
    (hnoise : ∀ p, ‖V p - measurements Z J (collar b energy q hq.le hq1.le) W U p‖ ≤ η) :
    Fintype.card (SampleIndex J) = 4 * J ^ 3 ∧
    ∀ n : Fin 3,
      ‖threeReadouts q J s t V n - BY.adjoint.comp (LY n)‖ ≤
        3 * C ^ 2 * q ^ J / (s * t) +
        kB * s ^ 2 * (l n + kA * t ^ 2) * C0 + bB * kA * t ^ 2 * C0 +
        η * q ^ (-((12 + 3 * (n.val + 2) : ℕ) : ℤ)) / (s * t) := by
  refine ⟨sample_count J, ?_⟩
  intro n
  have he : 4 + 3 * (n.val + 2) < J := by have := n.isLt; omega
  have hp := shell_filter_certificate b energy q hq hq1 J 4 (by omega)
  have hqf := shell_filter_certificate b energy q hq hq1 J (4 + 3 * (n.val + 2)) he
  have hbound := bounded_column_extraction Z BY (LY n)
    (shell b energy 4) (shell b energy (4 + 3 * (n.val + 2)))
    (shellFilter b energy q hq.le hq1.le J 4)
    (shellFilter b energy q hq.le hq1.le J (4 + 3 * (n.val + 2)))
    (centered s W) (centered t U) hp.2.2.2 hqf.2.2.2 hEsSA hZ hp.2.1 hqf.2.1
    hp.2.2.1 hqf.2.2.1 hEs hDt hB hBY (hA n) (hLY n)
  have hn := three_readouts_noise q hq J s t hs ht V
    (measurements Z J (collar b energy q hq.le hq1.le) W U) η hnoise n
  calc
    _ ≤ ‖threeReadouts q J s t V n -
        threeReadouts q J s t (measurements Z J (collar b energy q hq.le hq1.le) W U) n‖ +
        ‖threeReadouts q J s t (measurements Z J (collar b energy q hq.le hq1.le) W U) n -
          BY.adjoint.comp (LY n)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η * q ^ (-((12 + 3 * (n.val + 2) : ℕ) : ℤ)) / (s * t) +
        (3 * C ^ 2 * q ^ J / (s * t) +
          kB * s ^ 2 * (l n + kA * t ^ 2) * C0 + bB * kA * t ^ 2 * C0) := by
      apply add_le_add hn
      simpa only [threeReadouts, readout_eq] using hbound
    _ = _ := by ring

#print axioms three_native_amplitudes_certificate
end D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedMixedStressExtraction
