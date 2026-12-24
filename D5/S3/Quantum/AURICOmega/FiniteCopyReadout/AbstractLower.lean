/- GID: D5/S3/Quantum/AURICOmega/FiniteCopyReadout/AbstractLower
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteCopyReadout/AbstractLower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Phase interpolation and the basis-output Gram give a child-rank bound. -/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Matrix.Order

open scoped Matrix Polynomial BigOperators
noncomputable section

namespace FiniteCopyPolynomialRank

open Polynomial
variable {R K M : Type*} [Fintype R] [Fintype K] [Fintype M] [DecidableEq M]

def evaluate (P : Matrix R K ℂ[X]) (z : ℂ) : Matrix R K ℂ :=
  P.map (Polynomial.eval z)

private theorem circle_infinite : (Set.range (fun z : Circle => (z : ℂ))).Infinite := by
  let circlePoint (x : ℝ) : ℂ := Circle.exp x
  have injective : Set.InjOn circlePoint (Set.Icc 0 Real.pi) := by
    intro a ha b hb eq
    apply Real.strictAntiOn_cos.injOn ha hb
    have real := congrArg Complex.re eq
    simpa [circlePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using real
  apply ((Set.infinite_image_iff injective).mpr (Set.Icc_infinite Real.pi_pos)).mono
  rintro z ⟨t, _, rfl⟩
  exact ⟨Circle.exp t, rfl⟩

/-- A high-rank collection of selected rows at zero forces a nonzero polynomial
minor. A single square compression by their adjoint at zero suffices. -/
theorem rank_at_zero_of_circle_bound
    (P : Matrix R K ℂ[X]) (select : M → R) (h : ℕ)
    (phaseRank : ∀ z : Circle, (evaluate P z).rank ≤ h)
    (independent : ((evaluate P 0).submatrix select id *
      ((evaluate P 0).submatrix select id)ᴴ).det ≠ 0) : Fintype.card M ≤ h := by
  classical
  let left := P.submatrix select id
  let right := ((evaluate P 0).submatrix select id)ᴴ
  let witness : ℂ[X] := (left * right.map Polynomial.C).det
  have determinant (z : ℂ) : witness.eval z = ((evaluate P z).submatrix select id * right).det := by
    change (Polynomial.evalRingHom z) ((left * right.map Polynomial.C).det) = _
    rw [RingHom.map_det]
    change ((left * right.map Polynomial.C).map (Polynomial.evalRingHom z)).det = _
    rw [Matrix.map_mul]
    congr 1
    ext i j
    simp [left, right, evaluate, Matrix.mul_apply]
  by_contra! bad
  have vanishes (z : Circle) : witness.eval (z : ℂ) = 0 := by
    rw [determinant]
    by_contra nonzero
    have lower := Matrix.rank_of_det_ne_zero nonzero
    have upper := ((Matrix.rank_mul_le_left ((evaluate P z).submatrix select id) right).trans
      ((Matrix.rank_submatrix_le (evaluate P z) select id).trans (phaseRank z)))
    exact (not_le_of_gt bad) (lower ▸ upper)
  have zero : witness = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply circle_infinite.mono
    rintro z ⟨u, rfl⟩
    simpa using vanishes u
  have hzero := determinant 0
  simp only [zero, eval_zero] at hzero
  exact independent hzero.symm

end FiniteCopyPolynomialRank

noncomputable section
open scoped Polynomial BigOperators ComplexConjugate

namespace FiniteCopyGramInterpolation
open Polynomial

private def amplitude {N : ℕ} (a : Fin (N+1) → ℂ) : ℂ[X] :=
  ∑ k, C (a k) * X ^ (k : ℕ)

private def reversedAdjoint {N : ℕ} (a : Fin (N+1) → ℂ) : ℂ[X] :=
  ∑ k, C (conj (a k)) * X ^ (N - (k : ℕ))

private theorem amplitude_degree {N : ℕ} (a : Fin (N+1) → ℂ) : (amplitude a).natDegree ≤ N := by
  exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)

private theorem reversed_degree {N : ℕ} (a : Fin (N+1) → ℂ) : (reversedAdjoint a).natDegree ≤ N := by
  exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

private theorem reversed_eval {N : ℕ} (a : Fin (N+1) → ℂ) (z : ℂ) (norm : ‖z‖ = 1) :
    (reversedAdjoint a).eval z = z^N * conj ((amplitude a).eval z) := by
  have unit : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm]
    norm_num
  simp only [reversedAdjoint, amplitude, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    map_sum, map_mul, map_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have kle : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  have pow : z ^ N * conj z ^ k.val = z ^ (N-k.val) := by
    calc
      _ = z ^ (N-k.val) * (z ^ k.val * conj z ^ k.val) := by
        conv_lhs => lhs; rw [← Nat.sub_add_cancel kle, pow_add]
        ring
      _ = _ := by rw [← mul_pow, unit, one_pow, mul_one]
  rw [mul_comm (conj (a k)) (conj z ^ k.val), ← mul_assoc, pow, mul_comm]

private def gram {N : ℕ} {C : Type*} [Fintype C]
    (a b : C → Fin (N+1) → ℂ) : ℂ[X] :=
  ∑ c, reversedAdjoint (a c) * amplitude (b c)

private theorem gram_degree {N : ℕ} {C : Type*} [Fintype C]
    (a b : C → Fin (N+1) → ℂ) : (gram a b).natDegree ≤ 2*N := by
  rw [two_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le_of_le (reversed_degree (a i)) (amplitude_degree (b i))

private theorem gram_eval {N : ℕ} {C : Type*} [Fintype C] (a b : C → Fin (N+1) → ℂ)
    (z : ℂ) (norm : ‖z‖ = 1) :
    (gram a b).eval z = z^N * ∑ i, conj ((amplitude (a i)).eval z) * (amplitude (b i)).eval z := by
  simp only [gram, eval_finsetSum, eval_mul, reversed_eval _ z norm, Finset.mul_sum, mul_assoc]

/-- Testing a cross-Gram entry at all specified roots forces its equality
on the full phase circle. The cleared polynomial has degree at most `2*N`. -/
theorem gram_entries_equal_on_circle {N : ℕ} {C : Type*} [Fintype C]
    (a b x y : C → Fin (N+1) → ℂ)
    (test : ∀ z : ℂ, z^(2*N+1) = 1 →
      (∑ i, conj ((amplitude (a i)).eval z) * (amplitude (b i)).eval z) =
        (∑ i, conj ((amplitude (x i)).eval z) * (amplitude (y i)).eval z)) :
    ∀ z : ℂ, ‖z‖ = 1 →
      (∑ i, conj ((amplitude (a i)).eval z) * (amplitude (b i)).eval z) =
        (∑ i, conj ((amplitude (x i)).eval z) * (amplitude (y i)).eval z) := by
  classical
  let m := 2*N+1
  have mpos : 0 < m := by dsimp [m]; omega
  haveI : NeZero m := ⟨mpos.ne'⟩
  letI := Fintype.ofFinite (rootsOfUnity m ℂ)
  let roots := (Finset.univ : Finset (rootsOfUnity m ℂ)).image
    (fun (u : rootsOfUnity m ℂ) => ((u : ℂˣ) : ℂ))
  have injective : Function.Injective (fun u : rootsOfUnity m ℂ => ((u : ℂˣ) : ℂ)) :=
    Units.val_injective.comp Subtype.coe_injective
  have root_card : roots.card = m := by
    unfold roots
    rw [Finset.card_image_of_injective _ injective, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Complex.card_rootsOfUnity m
  let p := gram a b - gram x y
  have degree : p.natDegree ≤ 2*N := by
    simpa [p] using natDegree_sub_le_of_le (gram_degree a b) (gram_degree x y)
  have p_zero : p = 0 := by
    by_contra nonzero
    have subset : roots ⊆ p.roots.toFinset := by
      intro z hz
      obtain ⟨u, _, equal⟩ := Finset.mem_image.mp hz
      subst z
      have pow : (((u : ℂˣ) : ℂ))^m = 1 := (mem_rootsOfUnity' _ _).mp u.property
      have norm := Complex.norm_eq_one_of_mem_rootsOfUnity u.property
      have eq := test _ pow
      rw [Multiset.mem_toFinset, mem_roots nonzero, IsRoot.def]
      simp only [p, eval_sub, gram_eval _ _ _ norm, eq, sub_self]
    have bound := (Finset.card_le_card subset).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans degree))
    rw [root_card] at bound
    omega
  intro z norm
  have eq : gram a b = gram x y := sub_eq_zero.mp p_zero
  have eval_eq := congrArg (Polynomial.eval z) eq
  rw [gram_eval a b z norm, gram_eval x y z norm] at eval_eq
  have nz : z ≠ 0 := fun hz => by simp [hz] at norm
  exact mul_left_cancel₀ (pow_ne_zero _ nz) eval_eq

end FiniteCopyGramInterpolation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate ComplexOrder
namespace FiniteCopyFlatGrams

variable {I H K : Type*} [Fintype I] [Fintype H] [Fintype K]

private def block (B : Matrix (I × H) K ℂ) (i : I) : Matrix H K ℂ :=
  B.submatrix (fun r => (i,r)) id

private def gram (B : Matrix (I × H) K ℂ) (i : I) : Matrix K K ℂ :=
  (block B i)ᴴ * block B i

def blockWeights (B : Matrix (I × H) K ℂ) (i j : I) : ℝ :=
  ∑ a : H, ∑ b : H, Complex.normSq ((B * Bᴴ) (i,a) (j,b))

private theorem block_entry (B : Matrix (I × H) K ℂ) (i j : I) (a b : H) :
    (B * Bᴴ) (i,a) (j,b) = (block B i * (block B j)ᴴ) a b := by
  rfl

private theorem trace_frobenius {L M : Type*} [Fintype L] [Fintype M]
    (A : Matrix L M ℂ) : (A * Aᴴ).trace = ((∑ i, ∑ j, Complex.normSq (A i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Complex.mul_conj (A i j)

/-- The squared weight of a parent block is the trace pairing of its Kraus Grams. -/
theorem block_weight_is_trace (B : Matrix (I × H) K ℂ) (i j : I) :
    ((blockWeights B i j : ℝ) : ℂ) = (gram B i * gram B j).trace := by
  rw [show ((blockWeights B i j : ℝ) : ℂ) =
      ((block B i * (block B j)ᴴ) * (block B i * (block B j)ᴴ)ᴴ).trace by
    simp only [blockWeights, block_entry]
    exact (trace_frobenius _).symm]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  unfold gram
  rw [← Matrix.mul_assoc (block B i * (block B j)ᴴ) (block B j) (block B i)ᴴ,
    Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

/-- Equal diagonal and cross weights force the same Gram at these two parent labels. -/
theorem grams_equal_of_flat_weights (B : Matrix (I × H) K ℂ) (i j : I)
    (left : blockWeights B i i = blockWeights B i j)
    (right : blockWeights B j j = blockWeights B i j) : gram B i = gram B j := by
  have adj (r : I) : (gram B r)ᴴ = gram B r := by
    simp [gram, Matrix.conjTranspose_mul]
  have zero : ((gram B i - gram B j) * (gram B i - gram B j)ᴴ).trace = 0 := by
    rw [Matrix.conjTranspose_sub, adj, adj]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
    rw [Matrix.trace_mul_comm (gram B j) (gram B i), ← block_weight_is_trace,
      ← block_weight_is_trace, ← block_weight_is_trace, left, right]
    ring
  have all_zero := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp zero
  exact sub_eq_zero.mp all_zero

private theorem sum_grams (B : Matrix (I × H) K ℂ) : (∑ i, gram B i) = Bᴴ * B := by
  ext r s
  simp only [gram, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, block,
    Matrix.submatrix_apply, id_eq, Fintype.sum_prod_type]

/-- A common Kraus Gram on all parent labels bounds the rank by the child dimension. -/
theorem rank_le_child_of_common_gram (B : Matrix (I × H) K ℂ) (ref : I)
    (eqs : ∀ i, gram B i = gram B ref) : B.rank ≤ Fintype.card H := by
  haveI : Nonempty I := ⟨ref⟩
  have nz : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have scaled : Bᴴ * B = (Fintype.card I : ℂ) • gram B ref := by
    rw [← sum_grams]
    simp [eqs, Nat.cast_smul_eq_nsmul]
  rw [← Matrix.rank_conjTranspose_mul_self B, scaled, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nz),
    gram, Matrix.rank_conjTranspose_mul_self]
  exact Matrix.rank_le_card_height _

end FiniteCopyFlatGrams

namespace FiniteCopyFlatGrams
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

variable {I H K M : Type*} [Fintype I] [Fintype H] [Fintype K] [Fintype M] [DecidableEq M]

private theorem entry_zero_of_block_weight_zero
    (B : Matrix (I × H) K ℂ) (i j : I) (zero : blockWeights B i j = 0) (a b : H) :
    (B*Bᴴ) (i,a) (j,b) = 0 := by
  unfold blockWeights at zero
  have row := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
    Finset.sum_nonneg fun t _ => Complex.normSq_nonneg ((B*Bᴴ) (i,r) (j,t)))).mp zero a (Finset.mem_univ a)
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
    Complex.normSq_nonneg ((B*Bᴴ) (i,a) (j,t)))).mp row b (Finset.mem_univ b))

/-- Every nonzero parent block in a block-diagonal basis output gives a row
whose Gram pairing vanishes with the rows selected from other blocks. -/
theorem basis_rows_independent_gram
    (B : Matrix (I × H) K ℂ) (shiftZero : M ↪ I)
    (positive : ∀ m, 0 < blockWeights B (shiftZero m) (shiftZero m))
    (off : ∀ i j, i ≠ j → blockWeights B i j = 0) :
    ∃ select : M → I × H, ((B.submatrix select id) * (B.submatrix select id)ᴴ).det ≠ 0 := by
  classical
  have nonzero (m : M) : ∃ a : H, ∃ k : K, B (shiftZero m,a) k ≠ 0 := by
    by_contra! absent
    have vanishes : blockWeights B (shiftZero m) (shiftZero m) = 0 := by
      unfold blockWeights
      simp [Matrix.mul_apply, absent]
    exact (positive m).ne' vanishes
  choose child kraus entry using nonzero
  let pick (m : M) : I × H := (shiftZero m,child m)
  let Q := B.submatrix pick id
  let diagonal (m : M) : ℂ := (Q * Qᴴ) m m
  have diag : Q * Qᴴ = Matrix.diagonal diagonal := by
    ext i j
    by_cases same : i = j
    · subst j
      simp [diagonal]
    · have labels : shiftZero i ≠ shiftZero j := fun f => same (shiftZero.injective f)
      rw [Matrix.diagonal_apply_ne _ same]
      exact entry_zero_of_block_weight_zero B _ _ (off _ _ labels) _ _
  have d_ne (m : M) : diagonal m ≠ 0 := by
    have pos : 0 < ∑ k, Complex.normSq (B (shiftZero m,child m) k) := by
      apply Finset.sum_pos' (fun k _ => Complex.normSq_nonneg _)
      exact ⟨kraus m, Finset.mem_univ _, lt_of_le_of_ne (Complex.normSq_nonneg _) (fun z =>
        entry m (Complex.normSq_eq_zero.mp z.symm))⟩
    have eq : diagonal m = ((∑ k, Complex.normSq (B (shiftZero m,child m) k) : ℝ) : ℂ) := by
      simp only [diagonal, Q, pick, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply, id_eq, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => Complex.mul_conj _
    rw [eq]
    exact Complex.ofReal_ne_zero.mpr pos.ne'
  refine ⟨pick, ?_⟩
  change (Q * Qᴴ).det ≠ 0
  rw [diag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun m _ => d_ne m)

end FiniteCopyFlatGrams

namespace FiniteCopyLowerBound
open scoped Matrix Polynomial BigOperators ComplexConjugate ComplexOrder
open Polynomial
open FiniteCopyPolynomialRank (evaluate rank_at_zero_of_circle_bound)
open FiniteCopyGramInterpolation (amplitude gram_entries_equal_on_circle)
open FiniteCopyFlatGrams (gram block blockWeights grams_equal_of_flat_weights
  rank_le_child_of_common_gram basis_rows_independent_gram)

variable {I H K M : Type*} [Fintype I] [Fintype H] [Fintype K] [Fintype M] [DecidableEq M]

private theorem amplitude_coefficients {N : ℕ} (p : ℂ[X]) (degree : p.natDegree ≤ N) :
    amplitude (fun k : Fin (N+1) => p.coeff k) = p := by
  unfold amplitude
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => C (p.coeff j) * X^j)]
  exact (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le degree)).symm

/-- On the specified phase probes, the common flat readout controls the
rank of the polynomial Kraus output. The diagonal basis output counts its nonzero blocks. -/
theorem lower_bound_from_phase_and_basis
    (P : Matrix (I × H) K ℂ[X]) (N : ℕ) (base : I) (shiftZero : M ↪ I)
    (degree : ∀ r k, (P r k).natDegree ≤ N)
    (flat : ∀ z : ℂ, z^(2*N+1) = 1 → ∀ i j,
      blockWeights (evaluate P z) i j = blockWeights (evaluate P z) base base)
    (positive : ∀ m, 0 < blockWeights (evaluate P 0) (shiftZero m) (shiftZero m))
    (off : ∀ i j, i ≠ j → blockWeights (evaluate P 0) i j = 0) :
    Fintype.card M ≤ Fintype.card H := by
  have test (z : ℂ) (hz : z^(2*N+1) = 1) (i : I) :
      gram (evaluate P z) i = gram (evaluate P z) base := by
    apply grams_equal_of_flat_weights _ _ _
    · exact (flat z hz i i).trans (flat z hz i base).symm
    · exact (flat z hz i base).symm
  have complete (z : ℂ) (hz : ‖z‖ = 1) (i : I) :
      gram (evaluate P z) i = gram (evaluate P z) base := by
    ext r s
    let ar (t : I) (k : K) (a : H) (n : Fin (N+1)) := (P (t,a) k).coeff n
    have polynomial (t : I) (k : K) (a : H) : amplitude (ar t k a) = P (t,a) k :=
      amplitude_coefficients _ (degree _ _)
    have interpolated := gram_entries_equal_on_circle (ar i r) (ar i s)
      (ar base r) (ar base s) (fun w hw => ?_) z hz
    · simpa only [polynomial, gram, block, evaluate, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply, Matrix.map_apply, id_eq, Complex.star_def] using interpolated
    · simp only [polynomial]
      exact congrArg (fun G : Matrix K K ℂ => G r s) (test w hw i)
  obtain ⟨select, independent⟩ := basis_rows_independent_gram _ shiftZero positive off
  refine rank_at_zero_of_circle_bound P select (Fintype.card H) (fun z => ?_) independent
  have circle : ‖(z : ℂ)‖ = 1 := z.norm_coe
  exact rank_le_child_of_common_gram _ base (complete _ circle)

end FiniteCopyLowerBound
