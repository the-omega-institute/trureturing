/- GID: D5/S3/Quantum/AURICOmega/FiniteCopyReadout/PhysicalLower
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteCopyReadout/PhysicalLower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The canonical CP branch on the actual normalized probes has the rank bound. -/

import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.FiniteCopyReadout.TensorProbe
import D5.S3.Quantum.AURICOmega.FiniteCopyReadout.AbstractLower
namespace FiniteCopyPhysicalLower
open scoped Matrix BigOperators ComplexConjugate ComplexOrder CStarAlgebra Polynomial
open FiniteCopyTensorProbe (packet rawDensity raw_packet_nonzero pencil pencil_degree)
open FiniteCopyTensorProbe (kraus_on_pure_probe)
open FiniteCopyPolynomialRank (evaluate)
open FiniteCopyFlatGrams (blockWeights)
open FiniteCopyLowerBound (lower_bound_from_phase_and_basis)
open D5.S3.Quantum.Foundation.FiniteKrausChannel (krausRepresentation)

variable {I H M : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype M] [DecidableEq M]

noncomputable def normalize {J : Type*} [Fintype J] (X : Matrix J J ℂ) : Matrix J J ℂ :=
  X.trace⁻¹ • X

noncomputable def probe {N : ℕ} (base : I) (z : ℂ) : Matrix (Fin N → I) (Fin N → I) ℂ :=
  normalize (rawDensity (packet base z))

/-- The actual tensor phase probe is a positive unit-trace input. -/
theorem probe_density {N : ℕ} (base : I) (z : ℂ) :
    (probe (N := N) base z).PosSemidef ∧ (probe (N := N) base z).trace = 1 := by
  let X := rawDensity (packet (N := N) base z)
  have PSD : X.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have nonzero : X.trace ≠ 0 := fun h => raw_packet_nonzero base z (PSD.trace_eq_zero_iff.mp h)
  have real : X.trace = (X.trace.re : ℂ) := Complex.eq_re_of_ofReal_le (r := 0) (by simpa using PSD.trace_nonneg)
  refine ⟨PSD.smul ?_, ?_⟩
  · rw [congrArg Inv.inv real, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr ((Complex.le_def.mp PSD.trace_nonneg).1))
  · change (X.trace⁻¹ • X).trace = 1
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ nonzero]

noncomputable def weight (X : Matrix (I × H) (I × H) ℂ) (i j : I) : ℝ :=
  ∑ a : H, ∑ b : H, Complex.normSq (X (i,a) (j,b))

noncomputable def report (X : Matrix (I × H) (I × H) ℂ) (i j : I) : ℝ :=
  weight X i j / (∑ r, ∑ s, weight X r s)

private theorem total_positive {X : Matrix (I × H) (I × H) ℂ} (nonzero : X ≠ 0) :
    0 < (∑ i, ∑ j, weight X i j) := by
  by_contra! nonpos
  have h (i j : I) : 0 ≤ weight X i j := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Complex.normSq_nonneg _
  have total_zero : (∑ i, ∑ j, weight X i j) = 0 := le_antisymm nonpos
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h i j)
  apply nonzero
  ext ⟨i,a⟩ ⟨j,b⟩
  have row := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => h i j)).mp
    total_zero i (Finset.mem_univ i)
  have slot := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h i j)).mp row j (Finset.mem_univ j)
  unfold weight at slot
  have blockrow := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ =>
    Complex.normSq_nonneg (X (i,a) (j,b)))).mp slot a (Finset.mem_univ a)
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
    Complex.normSq_nonneg (X (i,a) (j,b)))).mp blockrow b (Finset.mem_univ b))

private theorem report_smul (c : ℂ) (ne : c ≠ 0) (X : Matrix (I × H) (I × H) ℂ) (i j : I) :
    report (c • X) i j = report X i j := by
  have scales (r s : I) : weight (c • X) r s = Complex.normSq c * weight X r s := by
    simp only [weight, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]
  change weight (c • X) i j / (∑ r, ∑ s, weight (c • X) r s) = _
  simp_rw [scales, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (fun zero => ne (Complex.normSq_eq_zero.mp zero))

def action {J : Type*} [Fintype J] [DecidableEq J]
    (Φ : CompletelyPositiveMap (CStarMatrix J J ℂ) (CStarMatrix (I × H) (I × H) ℂ))
    (X : Matrix J J ℂ) : Matrix (I × H) (I × H) ℂ :=
  CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X))

/-- The basis ray and exactly the specified roots of unity give the child lower
bound for the actual canonical completely positive success branch. -/
theorem finite_copy_child_lower_bound {N : ℕ} (base : I) (labels : M ↪ I)
    (Φ : CompletelyPositiveMap (CStarMatrix (Fin N → I) (Fin N → I) ℂ)
      (CStarMatrix (I × H) (I × H) ℂ))
    (success : ∀ z : ℂ, z = 0 ∨ z^(2*N+1) = 1 → 0 < (action Φ (probe base z)).trace)
    (flat : ∀ z : ℂ, z^(2*N+1) = 1 → ∀ i j,
      report (action Φ (probe base z)) i j = ((Fintype.card I : ℝ)^2)⁻¹)
    (positive : ∀ m, 0 < report (action Φ (probe base 0)) (labels m) (labels m))
    (off : ∀ i j, i ≠ j → report (action Φ (probe base 0)) i j = 0) :
    Fintype.card M ≤ Fintype.card H := by
  let K := krausRepresentation Φ
  let P := pencil K.1 base
  have map (z : ℂ) : action Φ (probe base z) =
      (rawDensity (packet (N := N) base z)).trace⁻¹ • (evaluate P z * (evaluate P z)ᴴ) := by
    let c := (rawDensity (packet (N := N) base z)).trace⁻¹
    have eq := K.2 (probe base z)
    change action Φ (probe base z) = _ at eq
    rw [eq]
    change (∑ k, K.1 k * (c • rawDensity (packet base z)) * (K.1 k)ᴴ) = _
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
    exact congrArg (fun X : Matrix (I × H) (I × H) ℂ => c • X) (kraus_on_pure_probe K.1 base z)
  have factor_nonzero (z : ℂ) : (rawDensity (packet (N := N) base z)).trace⁻¹ ≠ 0 := by
    intro zero
    have unit := (probe_density (N := N) base z).2
    unfold probe normalize at unit
    rw [zero, zero_smul, Matrix.trace_zero] at unit
    exact zero_ne_one unit
  have readings (z : ℂ) (i j : I) :
      report (action Φ (probe base z)) i j =
        blockWeights (evaluate P z) i j / (∑ r, ∑ s, blockWeights (evaluate P z) r s) := by
    rw [map, report_smul _ (factor_nonzero z)]
    rfl
  have total (z : ℂ) (hz : z = 0 ∨ z^(2*N+1) = 1) :
      0 < (∑ r, ∑ s, blockWeights (evaluate P z) r s) := by
    apply total_positive (X := evaluate P z * (evaluate P z)ᴴ)
    intro zero
    have good := success z hz
    rw [map, zero, smul_zero, Matrix.trace_zero] at good
    exact (lt_irrefl 0) good
  refine lower_bound_from_phase_and_basis P N base labels (pencil_degree K.1 base) ?_ ?_ ?_
  · intro z hz i j
    have den := (total z (Or.inr hz)).ne'
    apply (div_left_inj' den).mp
    rw [← readings, ← readings, flat z hz i j, flat z hz base base]
  · intro m
    have prob := positive m
    rw [readings] at prob
    exact (div_pos_iff_of_pos_right (total 0 (Or.inl rfl))).mp prob
  · intro i j ne
    have zero := off i j ne
    rw [readings] at zero
    exact (div_eq_zero_iff.mp zero).resolve_right (total 0 (Or.inl rfl)).ne'

end FiniteCopyPhysicalLower
