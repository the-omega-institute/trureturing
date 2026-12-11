/- GID: D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Sharp cyclic labelings of simple graphs of power-of-two order. -/

module

public import D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Energy
public import D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Scalar
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The power-of-two branch of Gupta et al., *Additive energy and Fourier complexity
of graphs*, Question 12.1. -/

@[expose] public section

open Finset

namespace D5.S3.Combinatorics.Graph.GuptaSharpTwoPower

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

/-- For a prescribed sum, count the ordered pairs of directed edges in the
cyclic labeling. The second ordered edge is determined by the first. -/
noncomputable def directedEdgePairCount {V : Type*} {N : ℕ} [NeZero N]
    (G : SimpleGraph V) (π : ZMod N ≃ V) (z : ZMod N × ZMod N) : ℕ := by
  classical
  exact (univ.filter (fun w : ZMod N × ZMod N ↦
    G.Adj (π w.1) (π w.2) ∧ G.Adj (π (z.1 - w.1)) (π (z.2 - w.2)))).card

/-- The directed-edge additive energy in Theorem 3.15. -/
noncomputable def labeledEdgeEnergy {V : Type*} {N : ℕ} [NeZero N]
    (G : SimpleGraph V) (π : ZMod N ≃ V) : ℝ :=
  ∑ z : ZMod N × ZMod N, (directedEdgePairCount G π z : ℝ) ^ 2

private theorem labeledEdgeEnergy_eq_edgeAdditiveEnergy {V : Type*} {N : ℕ} [NeZero N]
    (G : SimpleGraph V) (π : ZMod N ≃ V) :
    labeledEdgeEnergy G π = edgeAdditiveEnergy (cyclicAdjacency G π) := by
  classical
  have hcount (u v : ZMod N) :
      (directedEdgePairCount G π (u, v) : ℚ) = edgeConvolution (cyclicAdjacency G π) u v := by
    unfold directedEdgePairCount
    rw [← sum_boole]
    rw [Fintype.sum_prod_type, edgeConvolution]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [cyclicAdjacency_apply, cyclicAdjacency_apply]
    by_cases hx : G.Adj (π x) (π y) <;>
      by_cases hy : G.Adj (π (u - x)) (π (v - y)) <;> simp [hx, hy]
  rw [labeledEdgeEnergy, edgeAdditiveEnergy, Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by
    rw [← hcount, Rat.cast_natCast]

/-- The exact classification of a fixed power-of-two labeling under the
spectral equality for directed-edge additive energy. -/
theorem result {V : Type*} (r : ℕ) (G : SimpleGraph V) (π : ZMod (2 ^ (r + 1)) ≃ V)
    (hEdge : ∃ x y, G.Adj x y) :
    labeledEdgeEnergy G π = (2 ^ (r + 1) : ℕ) ^ 2 *
      (complexMatrix (cyclicAdjacency G π) ^ 4).trace.re ↔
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
  rw [labeledEdgeEnergy_eq_edgeAdditiveEnergy]
  change SpectralSharp A ↔ _
  rw [spectralSharp_iff_sparseColumns _ hsym]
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
      (fun x y ↦ by rcases hBool x y with h | h <;> rw [h] <;> norm_num)
      (show 0 < A i j by rw [hij]; exact zero_lt_one)
    constructor
    · intro hs
      obtain ⟨P⟩ := exists_parity_step_sets A hsym hdiag hBool h00 hs
      exact ⟨P, (sparseColumns_iff_scalarTests P).1 hs⟩
    · rintro ⟨P, hP⟩
      exact (sparseColumns_iff_scalarTests P).2 hP

end D5.S3.Combinatorics.Graph.GuptaSharpTwoPower
