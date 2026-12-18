/- GID: D5/S3/Quantum/AURICOmega/OneCopyReadout/KrausDichotomy
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/OneCopyReadout/KrausDichotomy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classification of finite Kraus branches by their normalized squared-entry readout. -/

import D5.S3.Quantum.AURICOmega.OneCopyReadout.KrausPurity
import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import D5.S3.Quantum.Measurement.DiagonalKrausInstrumentFactorization

namespace D5.S3.Quantum.AURICOmega.OneCopyReadout

namespace KrausAction

open scoped BigOperators

/-- The total weight of the Kraus operators at an output row and input column. -/
def columnMass {I K : Type*} [Fintype K] (A : K → Matrix I I ℂ) (r j : I) : ℝ :=
  ∑ k, Complex.normSq (A k r j)

end KrausAction

open KrausAction (columnMass image)
open GramPurity (measured)
open PurityPolynomial (matrixPurity matrixPurity_pos slotWeight slotRatio matrixPurity_smul positive_translate)

namespace DiagonalRow

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Squaring a linear form on the diagonal can be a fixed linear combination of
coordinate squares only when its nonzero coefficients occupy a single coordinate. -/
theorem diagonal_row_support (a b : I → ℝ)
    (test : ∀ x : I → ℝ, (∑ k, a k * x k)^2 = ∑ k, b k * (x k)^2)
    {i j : I} (different : i ≠ j) :
    a i = 0 ∨ a j = 0 := by
  have at_single (k : I) : (a k)^2 = b k := by
    simpa [Pi.single_apply] using test (Pi.single k 1)
  have on_pair (f : I → ℝ) (n : ℕ) (hn : n ≠ 0) :
      (∑ k, f k * (if k = i ∨ k = j then (1 : ℝ) else 0)^n) = f i + f j := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset I))]
    · simp [different, Finset.sum_pair]
    · intro k _ hk
      have not_i : k ≠ i := fun eq => hk (by simp [eq])
      have not_j : k ≠ j := fun eq => hk (by simp [eq])
      simp [not_i, not_j, zero_pow hn]
  have each_eq := test (fun k => if k = i ∨ k = j then 1 else 0)
  have sums := on_pair a 1 (by decide)
  simp only [pow_one] at sums
  rw [sums, on_pair b 2 (by decide), ← at_single i, ← at_single j] at each_eq
  exact mul_eq_zero.mp (by nlinarith only [each_eq] : a i * a j = 0)

end DiagonalRow


namespace SupportPermutation

variable {I : Type*} [Finite I]

/-- When each output row reads at most one input column and every input succeeds,
equal finite dimensions force the support to be a permutation. -/
theorem support_permutation (a : I → I → ℝ)
    (row : ∀ r i j, i ≠ j → a r i = 0 ∨ a r j = 0)
    (column : ∀ i, ∃ r, a r i ≠ 0) :
    ∃ p : Equiv.Perm I, ∀ r j, a r j ≠ 0 ↔ p j = r := by
  classical
  choose chosen nonzero using column
  have injective : Function.Injective chosen := by
    intro i j eq
    by_contra different
    rcases row (chosen i) i j different with hz | hz
    · exact nonzero i hz
    · exact nonzero j (eq ▸ hz)
  have surjective : Function.Surjective chosen := Finite.surjective_of_injective injective
  refine ⟨Equiv.ofBijective chosen ⟨injective, surjective⟩, fun r j => ?_⟩
  change a r j ≠ 0 ↔ chosen j = r
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := surjective r
    by_contra differs
    have unequal : j ≠ i := fun eq => differs (congrArg chosen eq)
    rcases row (chosen i) j i unequal with hz | hz
    · exact h hz
    · exact nonzero i hz
  · rintro rfl
    exact nonzero j

end SupportPermutation


namespace KrausSupport

open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open PurityPolynomial KrausAction
open DiagonalRow SupportPermutation
open scoped Matrix ComplexOrder BigOperators

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]

private theorem diagonal_image (A : K → Matrix I I ℂ) (x : I → ℝ) (r : I) :
    image A (Matrix.diagonal fun j => (x j : ℂ)) r r =
      ↑(∑ j, columnMass A r j * x j) := by
  have action :
      MatrixMap.of_kraus A A (Matrix.diagonal fun j => (x j : ℂ)) =
        image A (Matrix.diagonal fun j => (x j : ℂ)) := by
    simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk, image]
  rw [← action]
  rw [D5.S3.Quantum.Measurement.DiagonalKrausInstrumentFactorization.diagonal_entry_expansion]
  simp only [columnMass, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact Complex.mul_conj (A k r j)

private theorem diagonal_weight (a : I → I → ℝ) (x : I → ℝ) :
    (∑ i, ∑ j, a i j * Complex.normSq ((Matrix.diagonal fun j => (x j : ℂ)) i j)) =
      ∑ i, a i i * (x i)^2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [Complex.normSq_apply, pow_two]
  · intro j _ different
    simp [Matrix.diagonal_apply_ne _ (Ne.symm different)]
  · simp

/-- A Kraus branch with uniform matrixPurity scaling and a classical readout law
has permutation support in equal input and output dimension. -/
theorem kraus_support_from_readout (A : K → Matrix I I ℂ)
    (weight : I → I → I → ℝ) (c : ℝ)
    (scales : ∀ X : Matrix I I ℂ, X.IsHermitian →
      matrixPurity (image A X) = c * matrixPurity X)
    (readout : ∀ (X : Matrix I I ℂ), X.IsHermitian → ∀ r,
      matrixPurity X * Complex.normSq (image A X r r) =
        matrixPurity (image A X) * ∑ i, ∑ j, weight r i j * Complex.normSq (X i j))
    (success : ∀ (X : Matrix I I ℂ), X.PosSemidef → X.trace = 1 →
      0 < (image A X).trace) :
    ∃ p : Equiv.Perm I,
      (∀ k r j, p j ≠ r → A k r j = 0) ∧ (∀ j, columnMass A (p j) j ≠ 0) := by
  have mixed (r : I) (x : I → ℝ) :
      (∑ j, columnMass A r j * x j)^2 =
        ∑ j, (c * weight r j j) * (x j)^2 := by
    let X := Matrix.diagonal (fun j => (x j : ℂ))
    have hermitian : X.IsHermitian := by
      apply Matrix.isHermitian_diagonal_of_self_adjoint
      funext k
      simp
    by_cases zero : X = 0
    · have xzero : x = 0 := by
        ext k
        have each := congrArg (fun M : Matrix I I ℂ => M k k) zero
        have h : (x k : ℂ) = 0 := by simpa [X] using each
        exact_mod_cast h
      simp [xzero]
    have measured := readout X hermitian r
    rw [scales X hermitian] at measured
    have unscale : Complex.normSq (image A X r r) =
        c * ∑ i, ∑ j, weight r i j * Complex.normSq (X i j) :=
      by
        apply mul_left_cancel₀ (matrixPurity_pos zero).ne'
        calc
          _ = _ := measured
          _ = _ := by ring
    rw [diagonal_image A x r, diagonal_weight] at unscale
    simpa [Complex.normSq_apply, pow_two, Finset.mul_sum, mul_assoc] using unscale
  have row (r i j : I) (neq : i ≠ j) :
      columnMass A r i = 0 ∨ columnMass A r j = 0 :=
    diagonal_row_support (columnMass A r) (fun i => c * weight r i i) (mixed r) neq
  have col (j : I) : ∃ r, columnMass A r j ≠ 0 := by
    by_contra! missing
    let x : I → ℝ := Pi.single j 1
    let X := Matrix.diagonal (fun k => (x k : ℂ))
    have pos : X.PosSemidef :=
      Matrix.PosSemidef.diagonal (fun k => by
        simp only [x, Pi.single_apply]
        split <;> simp)
    have trace : X.trace = 1 := by
      dsimp [X]
      rw [Matrix.trace_diagonal, Finset.sum_eq_single j]
      · simp [x, Pi.single_apply]
      · intro k _ different
        simp [x, Pi.single_apply, different]
      · simp
    have no_trace : (image A X).trace = 0 := by
      simp [Matrix.trace, Matrix.diag, X, diagonal_image, x, Pi.single_apply, missing]
    simpa [no_trace] using success X pos trace
  obtain ⟨p, hp⟩ := support_permutation (columnMass A) row col
  refine ⟨p, fun k r j neq => ?_, fun j => (hp (p j) j).2 rfl⟩
  have zero : columnMass A r j = 0 := by
    by_contra h
    exact neq ((hp r j).1 h)
  apply Complex.normSq_eq_zero.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
    Complex.normSq_nonneg (A l r j))).mp zero k (Finset.mem_univ k)

end KrausSupport


namespace ScaledUnitary

open PurityPolynomial KrausAction
open KrausSupport GramPurity
open KrausGram KrausColumns
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- An everywhere successful trace-nonincreasing finite Kraus branch with
uniform matrixPurity scaling and the linear diagonal readout is scaled monomial conjugation. -/
theorem scaled_unitary_from_uniform_purity
    (A : K → Matrix I I ℂ) (ref : I) (weight : I → I → I → ℝ) (c : ℝ)
    (scale : ∀ X : Matrix I I ℂ, X.IsHermitian →
      matrixPurity (image A X) = c * matrixPurity X)
    (readout : ∀ (X : Matrix I I ℂ), X.IsHermitian → ∀ r,
      matrixPurity X * Complex.normSq (image A X r r) =
        matrixPurity (image A X) * ∑ i, ∑ j, weight r i j * Complex.normSq (X i j))
    (success : ∀ (X : Matrix I I ℂ), X.PosSemidef → X.trace = 1 →
      0 < (image A X).trace ∧ (image A X).trace ≤ 1) :
    ∃ (p : Equiv.Perm I) (α : ℝ) (U : Matrix I I ℂ),
      0 < α ∧ α ≤ 1 ∧ U ∈ Matrix.unitaryGroup I ℂ ∧
      (∀ r j, r ≠ p j → U r j = 0) ∧
      ∀ X : Matrix I I ℂ, image A X = (α : ℂ) • (U * X * Uᴴ) := by
  obtain ⟨p, support, nonzeroMass⟩ :=
    kraus_support_from_readout A weight c scale readout (fun X pos trace => (success X pos trace).1)
  let col (i : I) (k : K) := A k (p i) i
  have moduli := equal_gram_norm_squares A p support c (by
    intro X hermitian
    simpa only [measured, Fintype.sum_prod_type, one_mul, matrixPurity] using scale X hermitian)
  obtain ⟨phase, units, factors⟩ := entry_phases_of_gram col ref c (fun i => moduli i i) (fun i => moduli i ref)
  obtain ⟨U, unitary, mono, formula⟩ :=
    common_phase_conjugation A p support phase units (col ref) (fun k j => factors j k)
  let α : ℝ := columnMass A (p ref) ref
  have posα : 0 < α := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (nonzeroMass ref).symm
  have apply_formula (Y : Matrix I I ℂ) : image A Y = (α : ℂ) • (U * Y * Uᴴ) := formula Y
  let x : I → ℝ := Pi.single ref 1
  let X := Matrix.diagonal (fun k => (x k : ℂ))
  have posX : X.PosSemidef :=
    Matrix.PosSemidef.diagonal (fun k => by
      simp only [x, Pi.single_apply]
      split <;> simp)
  have traceX : X.trace = 1 := by
    dsimp [X]
    rw [Matrix.trace_diagonal, Finset.sum_eq_single ref]
    · simp [x]
    · intro k _ different
      simp [x, different]
    · simp
  have traceEq : (image A X).trace = α := by
    have hU : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp unitary)
    rw [apply_formula, Matrix.trace_smul, Matrix.trace_mul_cycle, hU, Matrix.one_mul, traceX]
    simp
  have upper := (success X posX traceX).2
  rw [traceEq] at upper
  exact ⟨p, α, U, posα, by exact_mod_cast upper, unitary, mono, apply_formula⟩

end ScaledUnitary


namespace ConstantOutput
open scoped BigOperators

variable {I : Type*} [Fintype I]

private theorem purity_nonneg (X : Matrix I I ℂ) : 0 ≤ matrixPurity X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem sqrt_purity_times_diagonal
    (X : Matrix I I ℂ) (p : I → ℝ)
    (diagonal_real : ∀ i, (X i i).im = 0)
    (diagonal_nonneg : ∀ i, 0 ≤ (X i i).re)
    (trace_one : ∑ i, (X i i).re = 1)
    (weight : ∀ i, Complex.normSq (X i i) = matrixPurity X * p i) :
    Real.sqrt (matrixPurity X) * (∑ i, Real.sqrt (p i)) = 1 := by
  rw [Finset.mul_sum, ← trace_one]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.sqrt_mul (purity_nonneg X), ← weight, Complex.normSq_apply, diagonal_real i]
  simpa [pow_two] using Real.sqrt_mul_self (diagonal_nonneg i)

private theorem midpoint_purity (X Y : Matrix I I ℂ) :
    4 * matrixPurity ((1 / 2 : ℂ) • (X + Y)) + matrixPurity (X - Y) =
      2 * matrixPurity X + 2 * matrixPurity Y := by
  simp only [matrixPurity, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- A midpoint-closed family of density matrices with common normalized squared
diagonal readout has at most one element. -/
theorem constant_readout_subsingleton
    (S : Set (Matrix I I ℂ)) (p : I → ℝ)
    (midpoint : ∀ X ∈ S, ∀ Y ∈ S, (1 / 2 : ℂ) • (X + Y) ∈ S)
    (diagonal_real : ∀ X ∈ S, ∀ i, (X i i).im = 0)
    (diagonal_nonneg : ∀ X ∈ S, ∀ i, 0 ≤ (X i i).re)
    (trace_one : ∀ X ∈ S, ∑ i, (X i i).re = 1)
    (weight : ∀ X ∈ S, ∀ i, Complex.normSq (X i i) = matrixPurity X * p i) :
    S.Subsingleton := by
  intro X hX Y hY
  have sqrt_purity (Z : Matrix I I ℂ) (hZ : Z ∈ S) :
      Real.sqrt (matrixPurity Z) * (∑ i, Real.sqrt (p i)) = 1 :=
    sqrt_purity_times_diagonal Z p (diagonal_real Z hZ) (diagonal_nonneg Z hZ)
      (trace_one Z hZ) (weight Z hZ)
  have nonzero : (∑ i, Real.sqrt (p i)) ≠ 0 := by
    intro h
    simpa [h] using sqrt_purity X hX
  have eq_purity (Z : Matrix I I ℂ) (hZ : Z ∈ S) : matrixPurity Z = matrixPurity X := by
    have same := mul_right_cancel₀ nonzero ((sqrt_purity Z hZ).trans (sqrt_purity X hX).symm)
    rw [← Real.sq_sqrt (purity_nonneg Z), ← Real.sq_sqrt (purity_nonneg X), same]
  have hmid := midpoint_purity X Y
  rw [eq_purity _ (midpoint X hX Y hY), eq_purity _ hY] at hmid
  have hz : matrixPurity (X - Y) = 0 := by linarith
  ext i j
  have each : Complex.normSq ((X - Y) i j) ≤ matrixPurity (X - Y) :=
    (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg ((X - Y) i j)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ =>
        Finset.sum_nonneg fun j _ => Complex.normSq_nonneg ((X - Y) i j)) (Finset.mem_univ i))
  rw [hz] at each
  have exact_zero := le_antisymm each (Complex.normSq_nonneg _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp exact_zero)

end ConstantOutput

open scoped ComplexOrder
namespace NormalizedMixture

variable {I : Type*} [Fintype I]

private noncomputable def normalized (A : Matrix I I ℂ) : Matrix I I ℂ :=
  A.trace⁻¹ • A

/-- Reweight the inputs to realize any convex mixture of normalized outputs. -/
theorem normalized_convex_mixture
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (A B : Matrix I I ℂ)
    (posA : A.PosSemidef) (posB : B.PosSemidef) (trA : A.trace = 1) (trB : B.trace = 1)
    (p q t : ℝ) (hp : 0 < p) (hq : 0 < q) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (successA : (F A).trace = p) (successB : (F B).trace = q) :
    ∃ C : Matrix I I ℂ, C.PosSemidef ∧ C.trace = 1 ∧
      (F C).trace = ((p*q/(t*q + (1-t)*p) : ℝ) : ℂ) ∧
      normalized (F C) = (t : ℂ) • normalized (F A) + ((1-t : ℝ) : ℂ) • normalized (F B) := by
  let w : ℝ := t*q + (1-t)*p
  let a : ℝ := t*q/w
  let b : ℝ := (1-t)*p/w
  have total : 0 < w := by
    dsimp [w]
    rcases eq_or_lt_of_le ht₀ with h | h
    · symm at h
      simp [h,hp]
    · exact add_pos_of_pos_of_nonneg (mul_pos h hq) (mul_nonneg (sub_nonneg.mpr ht₁) hp.le)
  have pC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have qC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have wC : (w : ℂ) ≠ 0 := by exact_mod_cast total.ne'
  have ha : (a : ℂ) = (t : ℂ)*q/w := by
    simp only [a,Complex.ofReal_div,Complex.ofReal_mul]
  have hb : (b : ℂ) = (1-(t : ℂ))*p/w := by
    simp only [b,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  have hw : (w : ℂ) = (t : ℂ)*q+(1-(t : ℂ))*p := by
    simp only [w,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  let C := (a : ℂ) • A + (b : ℂ) • B
  have ha₀ : 0 ≤ a := div_nonneg (mul_nonneg ht₀ hq.le) total.le
  have hb₀ : 0 ≤ b := div_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) hp.le) total.le
  refine ⟨C, (posA.smul (Complex.zero_le_real.mpr ha₀)).add
    (posB.smul (Complex.zero_le_real.mpr hb₀)), ?_, ?_⟩
  · simp only [C, Matrix.trace_add, Matrix.trace_smul, trA, trB, smul_eq_mul, mul_one]
    change (a : ℂ) + b = 1
    rw [ha,hb,← add_div,← hw,div_self wC]
  · have image : F C = (a : ℂ) • F A + (b : ℂ) • F B := by simp [C]
    have successC : (F C).trace = (p : ℂ)*q/w := by
      simp only [image, Matrix.trace_add, Matrix.trace_smul, successA, successB, smul_eq_mul]
      rw [ha,hb]
      field_simp [wC]
      ring
    refine ⟨?_, ?_⟩
    · simpa only [w, Complex.ofReal_div, Complex.ofReal_mul] using successC
    simp only [normalized, successC, successA, successB]
    conv_lhs => rw [image]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    rw [ha,hb]
    field_simp [pC,qC,wC]

end NormalizedMixture

namespace FixedState

open ConstantOutput NormalizedMixture
open scoped ComplexOrder BigOperators

variable {I : Type*} [Fintype I]

private theorem normalized_density {A : Matrix I I ℂ} (positive : A.PosSemidef)
    {p : ℝ} (hp : 0 < p) (success : A.trace = p) :
    (normalized A).PosSemidef ∧ (normalized A).trace = 1 := by
  have pC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [normalized, success]
  constructor
  · apply positive.smul
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hp.le)
  · rw [Matrix.trace_smul, smul_eq_mul, success, inv_mul_cancel₀ pC]

/-- A positive linear success branch with constant normalized ordered-slot readout
has one normalized output state on the full set of input states. -/
theorem fixed_state_on_density_inputs
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (v : I → ℝ)
    (A₀ : Matrix I I ℂ) (pos₀ : A₀.PosSemidef) (trace₀ : A₀.trace = 1)
    (positive : ∀ A : Matrix I I ℂ, A.PosSemidef → A.trace = 1 → (F A).PosSemidef)
    (success : ∀ A : Matrix I I ℂ, A.PosSemidef → A.trace = 1 →
      ∃ p : ℝ, 0 < p ∧ (F A).trace = p)
    (fixed : ∀ A : Matrix I I ℂ, A.PosSemidef → A.trace = 1 → ∀ i,
      Complex.normSq (normalized (F A) i i) = matrixPurity (normalized (F A)) * v i) :
    ∃ τ : Matrix I I ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧
      ∀ A : Matrix I I ℂ, A.PosSemidef → A.trace = 1 → F A = (F A).trace • τ := by
  let τ := normalized (F A₀)
  let S : Set (Matrix I I ℂ) := {Y | ∃ A : Matrix I I ℂ,
    A.PosSemidef ∧ A.trace = 1 ∧ Y = normalized (F A)}
  have memτ : τ ∈ S := ⟨A₀, pos₀, trace₀, rfl⟩
  have density : ∀ Y ∈ S, Y.PosSemidef ∧ Y.trace = 1 := by
    rintro Y ⟨A, pos, trace, rfl⟩
    obtain ⟨p, hp, hp'⟩ := success A pos trace
    exact normalized_density (positive A pos trace) hp hp'
  have midpoint : ∀ X ∈ S, ∀ Y ∈ S, (1/2 : ℂ) • (X+Y) ∈ S := by
    rintro X ⟨A, posA, trA, rfl⟩ Y ⟨B, posB, trB, rfl⟩
    obtain ⟨p, hp, hp'⟩ := success A posA trA
    obtain ⟨q, hq, hq'⟩ := success B posB trB
    obtain ⟨C, hc, ht, _, he⟩ := normalized_convex_mixture F A B posA posB trA trB p q
      (1/2) hp hq (by norm_num) (by norm_num) hp' hq'
    refine ⟨C,hc,ht,?_⟩
    rw [he, smul_add]
    norm_num
  have same := constant_readout_subsingleton S v midpoint
    (fun X hX i => Complex.le_def.mp ((density X hX).1.diag_nonneg (i := i)) |>.2.symm)
    (fun X hX i => Complex.le_def.mp ((density X hX).1.diag_nonneg (i := i)) |>.1)
    (fun X hX => by
      have h := congrArg Complex.re ((density X hX).2)
      simpa [Matrix.trace, Complex.re_sum] using h)
    (fun X hX i => by
      obtain ⟨A, pos, trace, rfl⟩ := hX
      exact fixed A pos trace i)
  refine ⟨τ, (density τ memτ).1, (density τ memτ).2, ?_⟩
  intro A pos trace
  have equality := same (show normalized (F A) ∈ S from ⟨A, pos, trace, rfl⟩) memτ
  obtain ⟨p, hp, successA⟩ := success A pos trace
  have nonzero : (F A).trace ≠ 0 := by rw [successA]; exact_mod_cast hp.ne'
  calc
    F A = (F A).trace • normalized (F A) := by
      rw [normalized, smul_smul, mul_inv_cancel₀ nonzero, one_smul]
    _ = (F A).trace • τ := by rw [equality]

end FixedState


namespace DensitySpan

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexStarModule

variable {I : Type*} [Fintype I]

/-- The set of positive semidefinite trace-one matrices determines a complex-linear
map on the full matrix space. -/
theorem eq_of_density_eq [DecidableEq I] [Nonempty I]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F G : Matrix I I ℂ →ₗ[ℂ] V)
    (states : ∀ A : Matrix I I ℂ, A.PosSemidef → A.trace = 1 → F A = G A) :
    F = G := by
  have on_positive (A : Matrix I I ℂ) (positive : A.PosSemidef) : F A = G A := by
    by_cases zero : A = 0
    · simp [zero]
    have tr_nz : A.trace ≠ 0 := fun h => zero (positive.trace_eq_zero_iff.mp h)
    have tr_real : A.trace = (A.trace.re : ℂ) :=
      Complex.eq_re_of_ofReal_le (r := 0) (by simpa using positive.trace_nonneg)
    have re_nonnegative : 0 ≤ A.trace.re := (Complex.le_def.mp positive.trace_nonneg).1
    let B := A.trace⁻¹ • A
    have posB : B.PosSemidef := by
      dsimp [B]
      apply positive.smul
      calc
        (0 : ℂ) ≤ ((A.trace.re)⁻¹ : ℝ) := Complex.zero_le_real.mpr (inv_nonneg.mpr re_nonnegative)
        _ = A.trace⁻¹ := by rw [Complex.ofReal_inv]; exact congrArg Inv.inv tr_real.symm
    have oneB : B.trace = 1 := by
      dsimp [B]
      rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ tr_nz]
    have original : A.trace • B = A := by
      dsimp [B]
      rw [smul_smul, mul_inv_cancel₀ tr_nz, one_smul]
    calc
      F A = A.trace • F B := by rw [← map_smul, original]
      _ = A.trace • G B := by rw [states B posB oneB]
      _ = G A := by rw [← map_smul, original]
  have on_hermitian (A : Matrix I I ℂ) (hA : A.IsHermitian) : F A = G A := by
    let t : ℝ := ‖A‖ + 1
    let B := (t : ℂ) • (1 : Matrix I I ℂ)
    have both : (A + B).PosSemidef := (positive_translate hA (by dsimp [t]; linarith)).posSemidef
    have nonnegative : 0 ≤ t := by dsimp [t]; positivity
    have posB : B.PosSemidef := Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr nonnegative)
    have eq := on_positive (A+B) both
    rw [map_add, map_add, on_positive B posB] at eq
    exact add_right_cancel eq
  ext A
  have real_eq := on_hermitian (ℜ A : Matrix I I ℂ) (ℜ A).property
  have im_eq := on_hermitian (ℑ A : Matrix I I ℂ) (ℑ A).property
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart A, map_add, map_smul, real_eq, im_eq]
  rw [← map_smul, ← map_add, realPart_add_I_smul_imaginaryPart]

/-- Agreement with a fixed-state preparation on true densities extends to
the complete complex-linear success map. -/
theorem fixed_effect_on_all_inputs [DecidableEq I] [Nonempty I]
    (F : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (E τ : Matrix I I ℂ)
    (trace_effect : ∀ X : Matrix I I ℂ, (F X).trace = (E * X).trace)
    (fixed : ∀ X : Matrix I I ℂ, X.PosSemidef → X.trace = 1 → F X = (F X).trace • τ) :
    ∀ X : Matrix I I ℂ, F X = (E*X).trace • τ := by
  let G := ((Matrix.traceLinearMap I ℂ ℂ).comp (LinearMap.mulLeft ℂ E)).smulRight τ
  have on_states (X : Matrix I I ℂ) (hX : X.PosSemidef) (htr : X.trace = 1) :
      F X = G X := by
    change F X = (E*X).trace • τ
    rw [← trace_effect X]
    exact fixed X hX htr
  have equality := eq_of_density_eq F G on_states
  intro X
  exact congrArg (fun Q : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ => Q X) equality

end DensitySpan


namespace KrausEffect

open scoped Matrix ComplexOrder BigOperators

variable {I K : Type*} [Fintype I] [Fintype K]

private def effect (A : K → Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ k, (A k)ᴴ * A k

/-- Success probability is the trace against the positive Kraus effect. -/
theorem trace_image_eq_effect (A : K → Matrix I I ℂ) (X : Matrix I I ℂ) :
    (image A X).trace = (effect A * X).trace := by
  simp only [image, effect, Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact Matrix.trace_mul_cycle _ _ _

/-- A quadratic form in a vector is the trace of the effect against the
corresponding unnormalized pure state. -/
theorem trace_mul_pure (M : Matrix I I ℂ) (x : I → ℂ) :
    (M * Matrix.vecMulVec x (star x)).trace = dotProduct (star x) (M.mulVec x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

open NormalizedMixture (normalized)
open FixedState (normalized_density)

private theorem pure_trace_pos {x : I → ℂ} (hx : x ≠ 0) :
    0 < (Matrix.vecMulVec x (star x)).trace := by
  have hpos := Matrix.posSemidef_vecMulVec_self_star x
  have hne : Matrix.vecMulVec x (star x) ≠ 0 := by
    intro he
    apply hx
    ext i
    have hi := congrArg (fun M : Matrix I I ℂ => M i i) he
    have hz : x i * star (x i) = 0 := by simpa [Matrix.vecMulVec_apply] using hi
    rcases mul_eq_zero.mp hz with h | h
    · exact h
    · simpa using congrArg star h
  exact lt_of_le_of_ne hpos.trace_nonneg (fun h => hne (hpos.trace_eq_zero_iff.mp h.symm))

private theorem normalizedPure_density {x : I → ℂ} (hx : x ≠ 0) :
    (normalized (Matrix.vecMulVec x (star x))).PosSemidef ∧
      (normalized (Matrix.vecMulVec x (star x))).trace = 1 := by
  have ht := pure_trace_pos hx
  exact normalized_density (Matrix.posSemidef_vecMulVec_self_star x) (Complex.lt_def.mp ht).1
    (Complex.eq_re_of_ofReal_le (r := 0) (by simpa using ht.le))

/-- Positive success and trace nonincrease on normalized pure inputs give a
strictly positive effect bounded by the identity. -/
theorem effect_bounds [DecidableEq I] (E : Matrix I I ℂ)
    (probability : ∀ x : I → ℂ, x ≠ 0 →
      let X := normalized (Matrix.vecMulVec x (star x))
      0 < (E * X).trace ∧ (E * X).trace ≤ 1) :
    E.PosDef ∧ ((1 : Matrix I I ℂ) - E).PosSemidef := by
  classical
  have quadratic (x : I → ℂ) (nx : x ≠ 0) :
      0 < dotProduct (star x) (E.mulVec x) ∧
        dotProduct (star x) (E.mulVec x) ≤ dotProduct (star x) x := by
    let B := Matrix.vecMulVec x (star x)
    have trPos : 0 < B.trace := pure_trace_pos nx
    let X := normalized B
    have unscale : B.trace • X = B := by
      dsimp only [X,normalized]
      rw [smul_smul, mul_inv_cancel₀ trPos.ne', one_smul]
    have h := probability x nx
    have relation : (E * B).trace = B.trace * (E * X).trace := by
      calc
        _ = (E * (B.trace • X)).trace := by rw [unscale]
        _ = _ := by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have upper : (E * B).trace ≤ B.trace := by
      rw [relation]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h.2 trPos.le
    have lower : 0 < (E * B).trace := by rw [relation]; exact mul_pos trPos h.1
    have idtrace : B.trace = dotProduct (star x) x := by
      dsimp [B]
      rw [Matrix.trace_vecMulVec, dotProduct_comm]
    rw [show (E * B).trace = dotProduct (star x) (E.mulVec x) from trace_mul_pure E x] at upper lower
    exact ⟨lower, idtrace ▸ upper⟩
  have realForm (x : I → ℂ) : star (dotProduct (star x) (E.mulVec x)) =
      dotProduct (star x) (E.mulVec x) := by
    by_cases hx : x = 0
    · simp [hx]
    · have real : dotProduct (star x) (E.mulVec x) =
          ((dotProduct (star x) (E.mulVec x)).re : ℂ) :=
        Complex.eq_re_of_ofReal_le (r := 0) (by simpa using (quadratic x hx).1.le)
      exact (congrArg star real).trans (by simpa using real.symm)
  have hermitian : E.IsHermitian := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mp
    apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
    intro v
    have h := realForm (WithLp.ofLp v)
    have inner_real : star (inner ℂ v (E.toEuclideanLin v)) = inner ℂ v (E.toEuclideanLin v) := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        dotProduct_comm (E.mulVec _)] using h
    calc
      star (inner ℂ (E.toEuclideanLin v) v) = inner ℂ v (E.toEuclideanLin v) :=
        inner_conj_symm v (E.toEuclideanLin v)
      _ = star (inner ℂ v (E.toEuclideanLin v)) := inner_real.symm
      _ = inner ℂ (E.toEuclideanLin v) v := inner_conj_symm (E.toEuclideanLin v) v
  refine ⟨Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hermitian, fun x hx =>
    (quadratic x hx).1⟩, ?_⟩
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.isHermitian_one.sub hermitian, fun x => ?_⟩
  by_cases zero : x = 0
  · simp [zero]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  exact sub_nonneg.mpr (quadratic x zero).2

end KrausEffect


namespace Dichotomy

open KrausAction PurityPolynomial
open ScaledUnitary FixedState
open NormalizedMixture (normalized)
open DensitySpan (fixed_effect_on_all_inputs)
open KrausEffect
  (effect trace_image_eq_effect effect_bounds normalizedPure_density)
open scoped BigOperators Matrix ComplexOrder

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [Nonempty I]

private noncomputable def successMap (A : K → Matrix I I ℂ) :
    Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  ∑ k, LinearMap.mulLeftRight ℂ (A k, (A k)ᴴ)

private theorem successMap_eq_image (A : K → Matrix I I ℂ) (X : Matrix I I ℂ) :
    successMap A X = image A X := by
  simp [successMap, image]

/-- A finite same-dimensional success branch that realizes a fixed classical map on
normalized ordered-slot readouts is either scaled monomial conjugation or fixed-state
preparation with a positive effect. -/
theorem readout_dichotomy (A : K → Matrix I I ℂ)
    (Krow : I → I → I → I → ℝ)
    (readout : ∀ X : Matrix I I ℂ, X.PosSemidef → X.trace = 1 → ∀ i j,
      matrixPurity X * Complex.normSq (image A X i j) =
        matrixPurity (image A X) * slotWeight (Krow i j) X)
    (success : ∀ X : Matrix I I ℂ, X.PosSemidef → X.trace = 1 →
      0 < (image A X).trace ∧ (image A X).trace ≤ 1) :
    (∃ (p : Equiv.Perm I) (α : ℝ) (U : Matrix I I ℂ),
      0 < α ∧ α ≤ 1 ∧ U ∈ Matrix.unitaryGroup I ℂ ∧
      (∀ r j, r ≠ p j → U r j = 0) ∧
      ∀ X : Matrix I I ℂ, image A X = (α : ℂ) • (U * X * Uᴴ)) ∨
    (∃ E τ : Matrix I I ℂ, E.PosDef ∧ ((1 : Matrix I I ℂ) - E).PosSemidef ∧
      τ.PosSemidef ∧ τ.trace = 1 ∧ ∀ X : Matrix I I ℂ, image A X = (E * X).trace • τ) := by
  classical
  let ref : I := Classical.choice inferInstance
  let x : I → ℝ := Pi.single ref 1
  let X₀ := Matrix.diagonal (fun k => (x k : ℂ))
  have positive₀ : X₀.PosSemidef :=
    Matrix.PosSemidef.diagonal (fun k => by
      simp only [x, Pi.single_apply]
      split <;> simp)
  have trace₀ : X₀.trace = 1 := by
    dsimp [X₀]
    rw [Matrix.trace_diagonal, Finset.sum_eq_single ref]
    · simp [x]
    · intro k _ different
      simp [x, different]
    · simp
  have nonzero_state (X : Matrix I I ℂ) (trace : X.trace = 1) : X ≠ 0 := by
    intro zero
    simp [zero] at trace
  let F := successMap A
  have image_eq (X : Matrix I I ℂ) : F X = image A X := successMap_eq_image A X
  have on_states (X : Matrix I I ℂ) (pos : X.PosSemidef) (trace : X.trace = 1) (i j : I) :
      matrixPurity X * Complex.normSq (F X i j) =
        matrixPurity (F X) * slotWeight (Krow i j) X := by
    rw [image_eq]
    exact readout X pos trace i j
  by_cases fixed : ∀ X : Matrix I I ℂ, X.PosSemidef → X.trace = 1 → ∀ i j,
      slotRatio (Krow i j) X = slotRatio (Krow i j) X₀
  · right
    have positive_F (X : Matrix I I ℂ) (pos : X.PosSemidef) : (F X).PosSemidef := by
      rw [image_eq]
      exact Matrix.posSemidef_sum Finset.univ fun k _ => pos.mul_mul_conjTranspose_same (A k)
    have success_F (X : Matrix I I ℂ) (pos : X.PosSemidef) (trace : X.trace = 1) :
        ∃ p : ℝ, 0 < p ∧ (F X).trace = p := by
      have p := (success X pos trace).1
      rw [← image_eq X] at p
      exact ⟨(F X).trace.re, (Complex.lt_def.mp p).1,
        Complex.eq_re_of_ofReal_le (r := 0) (by simpa using p.le)⟩
    let v (i j : I) := slotRatio (Krow i j) X₀
    have fixed_normalized (X : Matrix I I ℂ) (pos : X.PosSemidef) (trace : X.trace = 1) (i j : I) :
        Complex.normSq (normalized (F X) i j) = matrixPurity (normalized (F X)) * v i j := by
      have nz := (matrixPurity_pos (nonzero_state X trace)).ne'
      have h : Complex.normSq (F X i j) = matrixPurity (F X) * slotRatio (Krow i j) X := by
        dsimp [slotRatio]
        field_simp [nz]
        linarith only [on_states X pos trace i j]
      rw [fixed X pos trace i j] at h
      simp only [normalized, Matrix.smul_apply, smul_eq_mul, matrixPurity_smul, map_mul]
      rw [h]
      simp only [v, mul_assoc]
    obtain ⟨τ, positiveτ, traceτ, action⟩ :=
      fixed_state_on_density_inputs F (fun i => v i i) X₀ positive₀ trace₀
        (fun X pos _ => positive_F X pos) success_F (fun X pos trace i => fixed_normalized X pos trace i i)
    have trace_against (X : Matrix I I ℂ) : (F X).trace = (effect A * X).trace := by
      rw [image_eq]
      exact trace_image_eq_effect A X
    obtain ⟨positiveEffect, upperEffect⟩ :=
      effect_bounds (effect A) (by
        intro x hx
        obtain ⟨pos,trace⟩ := normalizedPure_density hx
        dsimp only
        rw [← trace_against, image_eq]
        exact success _ pos trace)
    refine ⟨effect A, τ, positiveEffect, upperEffect, positiveτ, traceτ, ?_⟩
    intro X
    rw [← image_eq]
    exact fixed_effect_on_all_inputs F (effect A) τ trace_against action X
  · left
    push Not at fixed
    obtain ⟨X, positiveX, traceX, i, j, changes⟩ := fixed
    have on_hermitian (Y : Matrix I I ℂ) (hY : Y.IsHermitian) (r t : I) :
        matrixPurity Y * Complex.normSq (F Y r t) =
          matrixPurity (F Y) * slotWeight (Krow r t) Y :=
      cross_readout_from_density F (Krow r t) r t (fun Z positive trace => on_states Z positive trace r t) Y hY
    obtain ⟨c, scaling⟩ := uniform_purity_from_nonconstant_slot F (Krow i j) i j
      (fun Y hermitian => on_hermitian Y hermitian i j)
      positiveX.isHermitian positive₀.isHermitian (nonzero_state X traceX)
      (nonzero_state X₀ trace₀) changes
    apply scaled_unitary_from_uniform_purity A ref (fun r => Krow r r) c _ _ success
    · intro Y hermitian
      rw [← image_eq]
      exact scaling Y hermitian
    · intro Y hermitian r
      simpa only [image_eq, slotWeight] using on_hermitian Y hermitian r r

open D5.S3.Quantum.Foundation.FiniteKrausChannel (krausRepresentation)

/-- The matrix action of a completely positive map in its canonical basis. -/
def canonicalAction
    (Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix I I ℂ))
    (X : Matrix I I ℂ) : Matrix I I ℂ :=
  CStarMatrix.ofMatrix.symm (Φ (CStarMatrix.ofMatrix X))

/-- Apply the exact ordered-slot readout classification to the repository's
canonical completely positive map. -/
theorem completely_positive_readout_dichotomy
    (Φ : CompletelyPositiveMap (CStarMatrix I I ℂ) (CStarMatrix I I ℂ))
    (Krow : I → I → I → I → ℝ)
    (reading : ∀ X : Matrix I I ℂ, X.PosSemidef → X.trace = 1 → ∀ i j,
      Complex.normSq (canonicalAction Φ X i j) / matrixPurity (canonicalAction Φ X) =
        ∑ a, ∑ b, Krow i j a b * (Complex.normSq (X a b) / matrixPurity X))
    (successful : ∀ X : Matrix I I ℂ, X.PosSemidef → X.trace = 1 →
      0 < (canonicalAction Φ X).trace ∧ (canonicalAction Φ X).trace ≤ 1) :
    (∃ (p : Equiv.Perm I) (α : ℝ) (U : Matrix I I ℂ),
      0 < α ∧ α ≤ 1 ∧ U ∈ Matrix.unitaryGroup I ℂ ∧
      (∀ r j, r ≠ p j → U r j = 0) ∧
      ∀ X : Matrix I I ℂ, canonicalAction Φ X = (α : ℂ) • (U * X * Uᴴ)) ∨
    (∃ E τ : Matrix I I ℂ, E.PosDef ∧ ((1 : Matrix I I ℂ) - E).PosSemidef ∧
      τ.PosSemidef ∧ τ.trace = 1 ∧ ∀ X : Matrix I I ℂ, canonicalAction Φ X = (E * X).trace • τ) := by
  let operators := krausRepresentation Φ
  have action (X : Matrix I I ℂ) : canonicalAction Φ X = image operators.1 X := by
    simpa [canonicalAction, image] using operators.2 X
  have cross (X : Matrix I I ℂ) (pos : X.PosSemidef) (trace : X.trace = 1) (i j : I) :
      matrixPurity X * Complex.normSq (canonicalAction Φ X i j) =
        matrixPurity (canonicalAction Φ X) * slotWeight (Krow i j) X := by
    have nzX : X ≠ 0 := by
      intro h
      simp [h] at trace
    have nzRaw : canonicalAction Φ X ≠ 0 := by
      intro h
      have impossible := (successful X pos trace).1
      simpa [h] using impossible
    have h := reading X pos trace i j
    have sum_normalized :
        (∑ a, ∑ b, Krow i j a b * (Complex.normSq (X a b) / matrixPurity X)) =
          slotWeight (Krow i j) X / matrixPurity X := by
      unfold slotWeight
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
    rw [sum_normalized] at h
    have equality := (div_eq_div_iff (matrixPurity_pos nzRaw).ne'
      (matrixPurity_pos nzX).ne').mp h
    simpa only [slotWeight, mul_comm] using equality
  have classify := readout_dichotomy operators.1 Krow
    (by simpa only [action] using cross) (by simpa only [action] using successful)
  simpa only [action] using classify

end Dichotomy

end D5.S3.Quantum.AURICOmega.OneCopyReadout
