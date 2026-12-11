/- GID: D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Sharp cyclic labelings of simple graphs of power-of-two order. -/

import D5.S3.Combinatorics.Graph.Fourier.GuptaSharpSpectralEquality
import D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Scalar

/-! The power-of-two branch of Gupta et al., *Additive energy and Fourier complexity
of graphs*, Question 12.1. -/

open Finset
open scoped ComplexConjugate
open D5.S3.Quantum.Dynamics.PolygonalFourierCouplings (transform)

namespace D5.S3.Combinatorics.Graph.GuptaSharpTwoPower

open Fourier.GuptaSharpSpectralEquality

/-- The rational adjacency matrix in the chosen cyclic labeling. -/
noncomputable def cyclicAdjacency {V : Type*} {N : ℕ}
    (G : SimpleGraph V) (π : ZMod N ≃ V) : Matrix (ZMod N) (ZMod N) ℚ := by
  classical
  exact (G.comap π).adjMatrix ℚ

private theorem cyclicAdjacency_apply {V : Type*} {N : ℕ}
    (G : SimpleGraph V) (π : ZMod N ≃ V) (i j : ZMod N) :
    letI := Classical.propDecidable (G.Adj (π i) (π j))
    cyclicAdjacency G π i j = if G.Adj (π i) (π j) then 1 else 0 := by
  classical
  rw [cyclicAdjacency, SimpleGraph.adjMatrix_apply]
  rfl

private theorem zero_frequency_nonzero {N : ℕ} [NeZero N]
    (A : Matrix (ZMod N) (ZMod N) ℚ)
    (hA : ∀ x y, 0 ≤ A x y) {i j : ZMod N} (h : 0 < A i j) :
    fourierMatrix A 0 0 ≠ 0 := by
  simp only [fourierMatrix, zero_mul, sub_zero, AddChar.map_zero_eq_one, mul_one]
  apply mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  intro hz
  have hz' : (∑ x : ZMod N, ∑ y : ZMod N, A x y) = 0 := by exact_mod_cast hz
  have hpos : 0 < ∑ x : ZMod N, ∑ y : ZMod N, A x y :=
    sum_pos' (fun a _ ↦ sum_nonneg (fun b _ ↦ hA a b))
      ⟨i, mem_univ i, sum_pos' (fun b _ ↦ hA i b) ⟨j, mem_univ j, h⟩⟩
  exact hpos.ne' hz'

/-- At order two the only graph in scope is the complete graph. At every
higher power of two the four step sets obey the indicated scalar tests. -/
def PowerOfTwoClassification : (r : ℕ) →
    Matrix (ZMod (2 ^ (r + 1))) (ZMod (2 ^ (r + 1))) ℚ → Prop
  | 0, A => ∀ i j, A i j = if i = j then 0 else 1
  | r + 1, A => ∃ P : ParityStepSets r A, PassesScalarTests P

private theorem two_elements (i : ZMod 2) : i = 0 ∨ i = 1 := by
  have h : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  exact h i

private theorem sparse_complete_two (A : Matrix (ZMod 2) (ZMod 2) ℚ)
    (h : ∀ i j, A i j = if i = j then 0 else 1) : SparseColumns (fourierMatrix A) := by
  have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hchar : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    rw [← Int.cast_one, ZMod.stdAddChar_coe]
    push_cast
    rw [show (2 : ℂ) * Real.pi * Complex.I * 1 / 2 = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hone : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : fourierMatrix A 0 1 = 0 := by
    simp [fourierMatrix, huniv, h, hone, hchar, AddChar.map_zero_eq_one]
  have h10 : fourierMatrix A 1 0 = 0 := by
    simp [fourierMatrix, huniv, h, hone, hchar, AddChar.map_zero_eq_one]
  intro i j p hi hj
  have hz (x : ZMod 2) (hx : fourierMatrix A x p ≠ 0) : x = p := by
    rcases two_elements x with rfl | rfl <;> rcases two_elements p with rfl | rfl
    · rfl
    · exact (hx h01).elim
    · exact (hx h10).elim
    · rfl
  exact (hz i hi).trans (hz j hj).symm

open scoped Classical in
private theorem fourierAdjacency_eq_fourierMatrix {V : Type*} {N : ℕ} [NeZero N]
    (G : SimpleGraph V) (π : ZMod N ≃ V) :
    fourierAdjacency (G.comap π) = fourierMatrix (cyclicAdjacency G π) := by
  have hs : (Real.sqrt N : ℂ) * Real.sqrt N = N := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hs₀ : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  ext i j
  rw [fourierAdjacency, Matrix.mul_apply, fourierMatrix, mul_sum]
  simp_rw [Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset (ZMod N)))]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [transform, Matrix.conjTranspose_apply, Complex.star_def, map_div₀,
    ← AddChar.map_neg_eq_conj, neg_neg, Complex.conj_ofReal, SimpleGraph.adjMatrix_apply,
    cyclicAdjacency_apply, SimpleGraph.comap_adj]
  rw [sub_eq_neg_add, AddChar.map_add_eq_mul]
  split_ifs
  · push_cast
    rw [← hs]
    field_simp
  · simp

open scoped Classical in
private theorem columnSparse_iff_sparseColumns {V : Type*} {N : ℕ} [NeZero N]
    (G : SimpleGraph V) (π : ZMod N ≃ V) :
    ColumnSparse (fourierAdjacency (G.comap π)) ↔
      SparseColumns (fourierMatrix (cyclicAdjacency G π)) := by
  rw [fourierAdjacency_eq_fourierMatrix]
  rfl

private theorem sparseColumns_iff_classification {V : Type*} (r : ℕ)
    (G : SimpleGraph V) (π : ZMod (2 ^ (r + 1)) ≃ V) (hEdge : ∃ x y, G.Adj x y) :
    SparseColumns (fourierMatrix (cyclicAdjacency G π)) ↔
      PowerOfTwoClassification r (cyclicAdjacency G π) := by
  classical
  let A := cyclicAdjacency G π
  have hsym : A.IsSymm := by
    unfold A cyclicAdjacency
    exact SimpleGraph.isSymm_adjMatrix _
  have hdiag (i) : A i i = 0 := by simp [A, cyclicAdjacency_apply]
  have hBool (i j) : A i j = 0 ∨ A i j = 1 := by
    dsimp only [A]
    rw [cyclicAdjacency_apply]
    split_ifs <;> simp
  obtain ⟨x, y, hxy⟩ := hEdge
  let i := π.symm x
  let j := π.symm y
  have hij : A i j = 1 := by simp [A, cyclicAdjacency_apply, i, j, hxy]
  cases r with
  | zero =>
    have hne : i ≠ j := by
      intro he
      rw [he, hdiag] at hij
      exact zero_ne_one hij
    have hK : ∀ u v, A u v = if u = v then 0 else 1 := by
      have hsymm : A 0 1 = A 1 0 := (congrFun (congrFun hsym 0) 1).symm
      have h01 : A 0 1 = 1 := by
        rcases two_elements i with he | he <;> rcases two_elements j with hf | hf
        · exact (hne (he.trans hf.symm)).elim
        · simpa only [he, hf] using hij
        · rw [hsymm]
          simpa only [he, hf] using hij
        · exact (hne (he.trans hf.symm)).elim
      intro u v
      rcases two_elements u with rfl | rfl <;> rcases two_elements v with rfl | rfl
      · simp [hdiag]
      · exact h01
      · exact hsymm.symm.trans h01
      · simp [hdiag]
    exact ⟨fun _ ↦ hK, sparse_complete_two A⟩
  | succ r =>
    have h00 := zero_frequency_nonzero A
      (fun x y ↦ by rcases hBool x y with h | h <;> norm_num [h])
      (show 0 < A i j by rw [hij]; exact zero_lt_one)
    constructor
    · intro hs
      obtain ⟨P⟩ := exists_parity_step_sets A hsym hdiag hBool h00 hs
      exact ⟨P, (sparseColumns_iff_scalarTests P).1 hs⟩
    · rintro ⟨P, hP⟩
      exact (sparseColumns_iff_scalarTests P).2 hP

open scoped Classical in
/-- For each fixed bijective labeling at order 2^(r+1) and each graph with an
edge, Definition 3.12 and the natural-number equality in Theorem 3.15 both
characterize the same parity step-set classification, including K₂. -/
theorem result {V : Type*} (r : ℕ) (G : SimpleGraph V) (π : ZMod (2 ^ (r + 1)) ≃ V)
    (hEdge : ∃ x y, G.Adj x y) :
    (Sharp (G.comap π) ↔ PowerOfTwoClassification r (cyclicAdjacency G π)) ∧
    (edgeEnergy (G.comap π) = (2 ^ (r + 1)) ^ 2 * (((G.comap π).adjMatrix ℕ) ^ 4).trace ↔
      PowerOfTwoClassification r (cyclicAdjacency G π)) := by
  have hG : 0 < (G.comap π).edgeFinset.card := by
    rw [Finset.card_pos, SimpleGraph.edgeFinset_nonempty]
    obtain ⟨x, y, hxy⟩ := hEdge
    intro h
    have hadj : (G.comap π).Adj (π.symm x) (π.symm y) := by simpa using hxy
    simp [h] at hadj
  have hspectral := (edgeEnergy_eq_trace_fourth_iff_columnSparse (G.comap π)).trans
    ((columnSparse_iff_sparseColumns G π).trans (sparseColumns_iff_classification r G π hEdge))
  exact ⟨(sharp_iff_spectralEquality (G.comap π) hG).trans hspectral, hspectral⟩

end D5.S3.Combinatorics.Graph.GuptaSharpTwoPower
