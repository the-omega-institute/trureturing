/- GID: D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PhaseFlagMatrix
   mirror-E: none(waiver:symbolic-exact-physical-phase-matrix)
   anchors: []
   utility: none
   digest: Exact CFC trace norm of the physical flagged phase-Bell matrix and its two-record readout. -/

import D5.S3.Quantum.Foundation.FiniteTraceDistance
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped BigOperators
open Finset

namespace PhaseFlagMatrix

/-- The two flagged scalar magnitudes are the maximum of prior and signed masses. -/
theorem two_flag_weighted_max (a b : ℝ) :
    |(a+b)/2| + |(a-b)/2| = max |a| |b| := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    by_cases h : a ≤ b
    · rw [max_eq_right h, abs_of_nonneg (by linarith : 0 ≤ (a+b)/2),
        abs_of_nonpos (by linarith : (a-b)/2 ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : b ≤ a), abs_of_nonneg (by linarith : 0 ≤ (a+b)/2),
        abs_of_nonneg (by linarith : 0 ≤ (a-b)/2)]
      ring
  · rw [abs_of_nonneg ha, abs_of_nonpos (by linarith : b ≤ 0)]
    by_cases h : a ≤ -b
    · rw [max_eq_right h, abs_of_nonpos (by linarith : (a+b)/2 ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ (a-b)/2)]
      ring
    · rw [max_eq_left (by linarith : -b ≤ a), abs_of_nonneg (by linarith : 0 ≤ (a+b)/2),
        abs_of_nonneg (by linarith : 0 ≤ (a-b)/2)]
      ring
  · rw [abs_of_nonpos (by linarith : a ≤ 0), abs_of_nonneg hb]
    by_cases h : -a ≤ b
    · rw [max_eq_right h, abs_of_nonneg (by linarith : 0 ≤ (a+b)/2),
        abs_of_nonpos (by linarith : (a-b)/2 ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : b ≤ -a), abs_of_nonpos (by linarith : (a+b)/2 ≤ 0),
        abs_of_nonpos (by linarith : (a-b)/2 ≤ 0)]
      ring
  · rw [abs_of_nonpos (by linarith : a ≤ 0), abs_of_nonpos (by linarith : b ≤ 0)]
    by_cases h : b ≤ a
    · rw [max_eq_right (by linarith : -a ≤ -b), abs_of_nonpos (by linarith : (a+b)/2 ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ (a-b)/2)]
      ring
    · rw [max_eq_left (by linarith : -b ≤ -a), abs_of_nonpos (by linarith : (a+b)/2 ≤ 0),
        abs_of_nonpos (by linarith : (a-b)/2 ≤ 0)]
      ring

end PhaseFlagMatrix

open Finset
open scoped BigOperators Matrix
namespace PhaseFlagMatrix

section PhaseBell
variable {X : Type*} [Fintype X] [DecidableEq X] [AddCommGroup X]

/-- Signed character expectation, unnormalized Fourier convention. -/
noncomputable def phaseExpectation (K : X → X → ℝ) (p : X → ℝ) (w : X) : ℝ :=
  ∑ l, p l * K l w

/-- Density for a flagged ensemble of phase-Bell states, in the product
basis. Every vector is supported on equal-coordinate basis labels. -/
noncomputable def phaseBellDensity (K : X → X → ℝ) (p : X → ℝ) :
    Matrix (X × X) (X × X) ℝ :=
  fun i j => if i.1 = i.2 ∧ j.1 = j.2 then
    phaseExpectation K p (i.1+j.1) / Fintype.card X else 0

/-- Partial transpose in the second subsystem in the same basis. -/
noncomputable def phaseBellPT (K : X → X → ℝ) (p : X → ℝ) :
    Matrix (X × X) (X × X) ℝ :=
  fun i j => phaseBellDensity K p (i.1,j.2) (j.1,i.2)

noncomputable def phaseSwapCoeff (K : X → X → ℝ) (p : X → ℝ) (i : X × X) : ℝ :=
  phaseExpectation K p (i.1+i.2) / Fintype.card X

theorem phaseBellPT_entries (K : X → X → ℝ) (p : X → ℝ) (i j : X × X) :
    phaseBellPT K p i j = if j = i.swap then phaseSwapCoeff K p i else 0 := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  by_cases h : c = b ∧ d = a
  · obtain ⟨rfl,rfl⟩ := h
    simp [phaseBellPT, phaseBellDensity, phaseSwapCoeff, Prod.swap]
  · have hh : ¬ (a = d ∧ c = b) := by
      exact fun e => h ⟨e.2,e.1.symm⟩
    simp [phaseBellPT, phaseBellDensity, Prod.swap, Prod.mk.injEq, h, hh]

/-- The actual matrix Gram after partial transpose is diagonal. The squares
identify every singular value including zero, hence its norm is a sum of
the absolute coefficients, with no inequality or triangle loss. -/
theorem phaseBellPT_gram (K : X → X → ℝ) (p : X → ℝ) (i j : X × X) :
    ((phaseBellPT K p)ᵀ * phaseBellPT K p) i j =
      if i = j then (phaseSwapCoeff K p i)^2 else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  calc
    _ = ∑ k : X × X, if k = i.swap then
      phaseSwapCoeff K p k * (if j = k.swap then phaseSwapCoeff K p k else 0)
      else 0 := by
        refine sum_congr rfl fun k _ => ?_
        rw [phaseBellPT_entries, phaseBellPT_entries]
        by_cases h : k = i.swap
        · subst k
          simp
        · have hh : i ≠ k.swap := fun h' => h (by rw [h']; simp)
          simp [h,hh]
    _ = _ := by
      simp only [sum_ite_eq', mem_univ, ite_true, Prod.swap_swap]
      have hh : phaseSwapCoeff K p i.swap = phaseSwapCoeff K p i := by
        simp [phaseSwapCoeff, Prod.swap, add_comm]
      rw [hh]
      by_cases h : i = j <;> simp [h,eq_comm,pow_two]

noncomputable def phaseFlagNorm (K : X → X → ℝ) (p : X → ℝ) : ℝ :=
  ∑ i : X × X, |phaseSwapCoeff K p i|

omit [DecidableEq X] in
/-- Summing Gram roots over the actual two-site coordinates cancels the
normalization by exactly the fibre size of the label-sum map. -/
theorem phaseFlagNorm_frequency (K : X → X → ℝ) (p : X → ℝ) :
    phaseFlagNorm K p = ∑ w, |phaseExpectation K p w| := by
  unfold phaseFlagNorm
  rw [Fintype.sum_prod_type]
  have hpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h (i : X) :
      (∑ j : X, |phaseSwapCoeff K p (i,j)|) =
        ∑ w : X, |phaseExpectation K p w| / Fintype.card X := by
    simp only [phaseSwapCoeff, abs_div, abs_of_pos hpos]
    exact Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
  simp only [h, div_eq_mul_inv, ← sum_mul, sum_const, nsmul_eq_mul, card_univ]
  field_simp

/-- Exact two-record observable on actual phase-Bell Gram factors. -/
theorem phaseBell_records_exact (K : X → X → ℝ) (p f : X → ℝ) :
    phaseFlagNorm K (fun l => p l * (1+f l)/2) +
      phaseFlagNorm K (fun l => p l * (1-f l)/2) =
      ∑ w, max |phaseExpectation K p w| |phaseExpectation K (fun l => p l*f l) w| := by
  rw [phaseFlagNorm_frequency, phaseFlagNorm_frequency, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  have hplus : phaseExpectation K (fun l => p l * (1+f l)/2) w =
      (phaseExpectation K p w + phaseExpectation K (fun l => p l*f l) w)/2 := by
    simp only [phaseExpectation, ← sum_add_distrib, div_eq_mul_inv, mul_assoc, sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  have hminus : phaseExpectation K (fun l => p l * (1-f l)/2) w =
      (phaseExpectation K p w - phaseExpectation K (fun l => p l*f l) w)/2 := by
    simp only [phaseExpectation, ← sum_sub_distrib, div_eq_mul_inv, mul_assoc, sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [hplus,hminus,two_flag_weighted_max]

end PhaseBell
end PhaseFlagMatrix


open Matrix Finset
open scoped BigOperators Matrix
noncomputable section
namespace PhaseFlagMatrix

variable {X F : Type*} [Fintype X] [DecidableEq X] [AddCommGroup X]
variable [Fintype F] [DecidableEq F]

/-- Full flagged partially transposed matrix, with a classical record as a
direct-sum index. This is one density operator, not a list of norms. -/
def phaseFlagBlockPT (K : X → X → ℝ) (p : F → X → ℝ) :
    Matrix (F × (X × X)) (F × (X × X)) ℝ :=
  fun i j => if i.1 = j.1 then phaseBellPT K (p i.1) i.2 j.2 else 0

theorem phaseFlagBlockPT_gram (K : X → X → ℝ) (p : F → X → ℝ)
    (i j : F × (X × X)) :
    ((phaseFlagBlockPT K p)ᵀ * phaseFlagBlockPT K p) i j =
      if i = j then (phaseSwapCoeff K (p i.1) i.2)^2 else 0 := by
  classical
  obtain ⟨a,i⟩ := i
  obtain ⟨b,j⟩ := j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst b
    have h (f : F) :
        (∑ k : X × X, phaseFlagBlockPT K p (f,k) (a,i) *
            phaseFlagBlockPT K p (f,k) (a,j)) =
         if f = a then
           ∑ k : X × X, phaseBellPT K (p a) k i * phaseBellPT K (p a) k j
         else 0 := by
      by_cases hf : f = a
      · subst f
        simp [phaseFlagBlockPT]
      · simp [phaseFlagBlockPT,hf]
    simp only [h, sum_ite_eq', mem_univ, ite_true, Prod.mk.injEq, true_and]
    exact phaseBellPT_gram K (p a) i j
  · have h (f : F) :
        ∑ k : X × X, phaseFlagBlockPT K p (f,k) (a,i) *
            phaseFlagBlockPT K p (f,k) (b,j) = 0 := by
      by_cases hf : f = a
      · subst f
        simp [phaseFlagBlockPT,hab]
      · simp [phaseFlagBlockPT,hf]
    simp [h,hab]

omit [DecidableEq F] in
/-- Only the frequency and flag coordinates survive the Gram square-root
sum; the summed-away physical coordinate contributes exactly the fibre size. -/
theorem phaseFlagBlock_frequency (K : X → X → ℝ) (p : F → X → ℝ) :
    (∑ i : F × (X × X), |phaseSwapCoeff K (p i.1) i.2|) =
      ∑ f, ∑ w, |phaseExpectation K (p f) w| := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro f _
  exact phaseFlagNorm_frequency K (p f)

end PhaseFlagMatrix


open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder
noncomputable section
namespace PhaseFlagMatrix
open D5.S3.Quantum.Foundation.FiniteTraceDistance

/-- A concrete diagonal Gram certificate suffices to evaluate the standard
repository CFC trace norm. -/
theorem traceNorm_diagGram {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (a : I → ℝ)
    (h : Aᴴ * A = diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ))) :
    traceNorm A = ∑ i, |a i| := by
  let D : Matrix I I ℂ := diagonal (fun x => Complex.ofReal (|a x|))
  have hD : D.PosSemidef :=
    Matrix.PosSemidef.diagonal (fun x => Complex.zero_le_real.mpr (abs_nonneg (a x)))
  have hg : Dᴴ * D = diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) := by
    unfold D
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [← pow_two]
    exact_mod_cast (sq_abs (a i))
  have he : traceNorm A = traceNorm D := by unfold traceNorm; rw [h,hg]
  rw [he]
  simpa [D, Matrix.trace_diagonal, map_sum] using congrArg Complex.re (traceNorm_of_posSemidef hD)

private theorem realGram_to_complex {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (a : I → ℝ)
    (ha : ∀ i j, (Aᵀ * A) i j = if i = j then (a i)^2 else 0) :
    let M : Matrix I I ℂ := A.map Complex.ofReal
    Mᴴ * M = diagonal (fun i => ((a i ^ 2 : ℝ) : ℂ)) := by
  dsimp
  ext i j
  have h := ha i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [h]
  by_cases hij : i = j <;> simp [hij]

variable {X : Type*} [Fintype X] [DecidableEq X] [AddCommGroup X]

theorem phaseBellPT_complex_gram (K : X → X → ℝ) (p : X → ℝ) :
    let M : Matrix (X × X) (X × X) ℂ := (phaseBellPT K p).map Complex.ofReal
    Mᴴ * M = diagonal (fun i => ((phaseSwapCoeff K p i ^ 2 : ℝ) : ℂ)) :=
  realGram_to_complex _ _ (phaseBellPT_gram K p)

theorem phaseBellPT_traceNorm (K : X → X → ℝ) (p : X → ℝ) :
    traceNorm ((phaseBellPT K p).map Complex.ofReal) = phaseFlagNorm K p :=
  traceNorm_diagGram _ _ (phaseBellPT_complex_gram K p)

/-- Actual full flagged trace norm for every finite number of records. -/
theorem phaseFlagBlockPT_traceNorm {F : Type*} [Fintype F] [DecidableEq F]
    (K : X → X → ℝ) (p : F → X → ℝ) :
    traceNorm ((phaseFlagBlockPT K p).map Complex.ofReal) =
      ∑ f, ∑ w, |phaseExpectation K (p f) w| := by
  rw [traceNorm_diagGram _ _ (realGram_to_complex _ _ (phaseFlagBlockPT_gram K p)),
    phaseFlagBlock_frequency]

end PhaseFlagMatrix

namespace PhaseFlagMatrix

open scoped BigOperators
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] [AddCommGroup X]

/-- Coefficient vector of an unnormalized maximally entangled phase state. -/
def phaseBellVector (K : X → X → ℝ) (l : X) (i : X × X) : ℝ :=
  if i.1 = i.2 then K l i.1 else 0

omit [AddCommGroup X] in
theorem phaseBellVector_energy (K : X → X → ℝ) (hK : ∀ l x, (K l x)^2 = 1) (l : X) :
    (∑ i, (phaseBellVector K l i)^2) = (Fintype.card X : ℝ) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ _i : X, (1 : ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [phaseBellVector, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), hK]
      simp
    _ = _ := by simp

/-- Direct physical realization from weighted normalized outer products,
for any real additive phase characters. -/
theorem phaseBellDensity_outer (K : X → X → ℝ) (p : X → ℝ)
    (hK : ∀ l a b, K l (a+b) = K l a * K l b) (i j : X × X) :
    phaseBellDensity K p i j =
    (∑ l, p l * phaseBellVector K l i * phaseBellVector K l j) / Fintype.card X := by
  unfold phaseBellDensity
  by_cases h : i.1 = i.2 ∧ j.1 = j.2
  · rw [ite_eq_left h, phaseExpectation]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [phaseBellVector, phaseBellVector, ite_eq_left h.1, ite_eq_left h.2, hK, mul_assoc]
  · rw [ite_eq_right h]
    push Not at h
    by_cases hi : i.1 = i.2
    · simp [phaseBellVector,h hi]
    · simp [phaseBellVector,hi]

end
end PhaseFlagMatrix

namespace PhaseFlagMatrix
section
variable {X : Type*} [Fintype X] [DecidableEq X] [AddCommGroup X]

noncomputable def phaseTwoRecordWeights (p f : X → ℝ) (a : Fin 2) (l : X) : ℝ :=
  if a = 0 then p l * (1+f l)/2 else p l * (1-f l)/2

/-- The two-record maximum formula refers to one actual complex PT matrix,
not a separately defined Fourier norm. -/
theorem phaseTwoRecord_traceNorm (K : X → X → ℝ) (p f : X → ℝ) :
    D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm
      ((phaseFlagBlockPT K (phaseTwoRecordWeights p f)).map Complex.ofReal) =
      ∑ w, max |phaseExpectation K p w| |phaseExpectation K (fun l => p l*f l) w| := by
  rw [phaseFlagBlockPT_traceNorm, Fin.sum_univ_two]
  have h := phaseBell_records_exact K p f
  rw [phaseFlagNorm_frequency, phaseFlagNorm_frequency] at h
  exact h

end
end PhaseFlagMatrix

