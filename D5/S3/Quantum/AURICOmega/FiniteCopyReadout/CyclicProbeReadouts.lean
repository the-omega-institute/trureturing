/- GID: D5/S3/Quantum/AURICOmega/FiniteCopyReadout/CyclicProbeReadouts
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteCopyReadout/CyclicProbeReadouts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Flat phase inputs and the basis input give exact target histograms. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.FiniteCopyReadout.FlaggedMixture
import D5.S3.Quantum.AURICOmega.FiniteCopyReadout.PhysicalLower
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace FiniteCopyCyclicProbeReadouts
open scoped Matrix BigOperators ComplexConjugate ComplexOrder CStarAlgebra
open FiniteCopyPhysicalLower (finite_copy_child_lower_bound)
open FiniteCopyPhysicalLower (report action probe)
open FiniteCopyFlaggedReadout (normalizedParent parentWeight parentPurity)
variable {I H M : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype M] [DecidableEq M]

def flatRay (base : I) (z : ℂ) (j : I) : ℂ := if j = base then 1 else z

def rayMatrix (base : I) (z : ℂ) : Matrix I I ℂ :=
  Matrix.vecMulVec (flatRay base z) (star (flatRay base z))

private theorem flat_readings (base : I) (z : ℂ) (unit : ‖z‖ = 1) (i j : I) :
    normalizedParent (rayMatrix base z) i j = ((Fintype.card I : ℝ)^2)⁻¹ := by
  have coordinates (k : I) : Complex.normSq (flatRay base z k) = 1 := by
    by_cases equal : k = base
    · simp [flatRay, equal]
    · simp [flatRay, equal, Complex.normSq_eq_norm_sq, unit]
  have entries (a b : I) : parentWeight (rayMatrix base z) a b = 1 := by
    unfold parentWeight rayMatrix
    rw [Matrix.vecMulVec_apply, Pi.star_apply]
    change Complex.normSq (flatRay base z a * conj (flatRay base z b)) = 1
    rw [Complex.normSq_mul, Complex.normSq_conj, coordinates, coordinates, mul_one]
  simp only [normalizedParent, entries, parentPurity, Finset.sum_const, nsmul_eq_mul, mul_one, one_div, pow_two, Finset.card_univ]

private theorem basis_readings (base i j : I) :
    normalizedParent (rayMatrix base 0) i j = if i = base ∧ j = base then 1 else 0 := by
  have entries (a b : I) : parentWeight (rayMatrix base 0) a b = if a = base ∧ b = base then 1 else 0 := by
    by_cases ha : a = base <;> by_cases hb : b = base <;>
      simp [parentWeight, rayMatrix, Matrix.vecMulVec_apply, Pi.star_apply, flatRay, ha, hb]
  have total : parentPurity (rayMatrix base 0) = 1 := by
    unfold parentPurity
    rw [Finset.sum_eq_single base]
    · rw [Finset.sum_eq_single base]
      · simp [entries]
      · intro b _ h; simp [entries, h]
      · simp
    · intro a _ h; simp [entries, h]
    · simp
  simp [normalizedParent, total, entries]

def target (p : M → Equiv.Perm I) (w : M → ℝ) (base : I) (z : ℂ) (i j : I) : ℝ :=
  ∑ m, w m * normalizedParent (rayMatrix base z) ((p m).symm i) ((p m).symm j)

private theorem target_flat (p : M → Equiv.Perm I) (w : M → ℝ) (mass : ∑ m, w m = 1)
    (base : I) (z : ℂ) (unit : ‖z‖ = 1) (i j : I) :
    target p w base z i j = ((Fintype.card I : ℝ)^2)⁻¹ := by
  simp only [target, flat_readings base z unit, ← Finset.sum_mul, mass, one_mul]

private theorem target_basis (p : M → Equiv.Perm I) (w : M → ℝ) (base : I) (i j : I) :
    target p w base 0 i j = ∑ m, if i = p m base ∧ j = p m base then w m else 0 := by
  unfold target
  apply Finset.sum_congr rfl
  intro m _
  rw [basis_readings]
  have h (k : I) : (p m).symm k = base ↔ k = p m base := Equiv.symm_apply_eq _
  simp [h, mul_ite]

/-- The lower bound uses exactly the reference basis input and the specified
flat phase probes. It applies when the shifts send the basis label to distinct labels. -/
theorem actual_mixture_child_lower_bound {N : ℕ} (base : I)
    (p : M → Equiv.Perm I) (distinct : Function.Injective (fun m => p m base))
    (w : M → ℝ) (positive : ∀ m, 0 < w m) (mass : ∑ m, w m = 1)
    (Φ : CompletelyPositiveMap (CStarMatrix (Fin N → I) (Fin N → I) ℂ)
      (CStarMatrix (I × H) (I × H) ℂ))
    (success : ∀ z : ℂ, z = 0 ∨ z^(2*N+1) = 1 → 0 < (action Φ (probe base z)).trace)
    (exact_reads : ∀ z : ℂ, z = 0 ∨ z^(2*N+1) = 1 → ∀ i j,
      report (action Φ (probe base z)) i j = target p w base z i j) :
    Fintype.card M ≤ Fintype.card H := by
  let e : M ↪ I := ⟨fun m => p m base, distinct⟩
  apply finite_copy_child_lower_bound base e Φ success
  · intro z hz i j
    rw [exact_reads z (Or.inr hz), target_flat p w mass]
    have h : ‖z‖ ^ (2*N+1) = 1 := by rw [← norm_pow, hz, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp h
  · intro m
    rw [exact_reads 0 (Or.inl rfl), target_basis]
    change 0 < ∑ q, if p m base = p q base ∧ p m base = p q base then w q else 0
    rw [Finset.sum_eq_single m]
    · simpa using positive m
    · intro q _ h
      have neq : p m base ≠ p q base := fun eq => h (distinct eq.symm)
      simp [neq]
    · simp
  · intro i j different
    rw [exact_reads 0 (Or.inl rfl), target_basis]
    exact Finset.sum_eq_zero fun m _ => if_neg (fun h => different (h.1.trans h.2.symm))

end FiniteCopyCyclicProbeReadouts
