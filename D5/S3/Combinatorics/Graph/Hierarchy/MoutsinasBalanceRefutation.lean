/- GID: D5/S3/Combinatorics/Graph/Hierarchy/MoutsinasBalanceRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Hierarchy/MoutsinasBalanceRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Hierarchy/MoutsinasBalanceRefutation.claim; result=D5/S3/Combinatorics/Graph/Hierarchy/MoutsinasBalanceRefutation.result; claim=D5/S3/Combinatorics/Graph/Hierarchy/MoutsinasBalanceRefutation.claim
   digest: An unbalanced weakly connected weighted digraph has both democracy coefficients equal to one. -/

/-
proof_shape: result: bind-only (evaluation at an explicit real matrix and level vector,
  using residual square identities, constant nullspaces and finite sums)
escape_witness: null
admission_basis: open-problem-resolution (issue #41838; Refuted)
Direct frozen dependencies: D5/S3/Combinatorics/Graph/HierarchyDemocracyRefutation
  (indeg, lapT, residual, IsForwardLevels, forwardDemocracy, WeaklyConnected)
-/

import D5.S3.Combinatorics.Graph.HierarchyDemocracyRefutation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Hierarchy.MoutsinasBalanceRefutation

/-!
G. Moutsinas, C. Shuaib, W. Guo, S. Jarvis, *Graph Hierarchy: A novel approach to
understanding hierarchical structures in complex networks*, arXiv:1908.04358v4,
Conjecture 3.6, second bullet (p. 9). The backward quantities are the forward
quantities on the transposed graph, as in Section 3.
-/

open Matrix
open D5.S3.Combinatorics.Graph.HierarchyDemocracyRefutation
  (indeg lapT IsForwardLevels forwardDemocracy WeaklyConnected)

/-- Conjecture 3.6, second bullet: both democracy coefficients of a weakly connected
weighted simple directed graph equal one if and only if every weighted in-degree equals
the corresponding weighted out-degree. -/
def claim : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0 ≤ A i j) → (∀ i, A i i = 0) →
    WeaklyConnected A → ∀ g γ, IsForwardLevels A g → IsForwardLevels Aᵀ γ →
      ((forwardDemocracy A g = 1 ∧ forwardDemocracy Aᵀ γ = 1) ↔
        ∀ i, indeg A i = indeg Aᵀ i)

/-- The three-vertex graph with weights 7 on 0→1, 1 on 0→2, 6 on 1→0 and 1 on 2→1
has forward and backward levels `(7, 7, −14)/6` and both democracy coefficients equal
to one, although its in-degree and out-degree vectors differ. -/
theorem result : ¬ claim := by
  intro h
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 7, 1; 6, 0, 0; 0, 1, 0]
  let g : Fin 3 → ℝ := ![7 / 6, 7 / 6, -14 / 6]
  have hnn : ∀ i j, 0 ≤ A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hdiag : ∀ i, A i i = 0 := by
    intro i
    fin_cases i <;> simp [A]
  have hd : indeg A = ![6, 8, 1] := by
    funext j
    fin_cases j <;> norm_num [indeg, A, Fin.sum_univ_three]
  have hdt : indeg Aᵀ = ![8, 6, 1] := by
    funext j
    fin_cases j <;> norm_num [indeg, A, Matrix.transpose_apply, Fin.sum_univ_three]
  have hL : lapT A = !![6, -6, 0; -7, 8, -1; -1, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lapT, hd, A, Matrix.transpose_apply]
  have hLt : lapT Aᵀ = !![8, -7, -1; -6, 6, 0; 0, -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lapT, hdt, A, Matrix.transpose_apply]
  have hnormv : ∀ v : Fin 3 → ℝ,
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ = √(∑ i, v i ^ 2) := by
    intro v
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  let Sq (B : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : ℝ :=
    ∑ i, ((lapT B *ᵥ x) i - indeg B i) ^ 2
  -- Both orientations have the same minimum-norm witness.
  have hlev : ∀ B : Matrix (Fin 3) (Fin 3) ℝ, B = A ∨ B = Aᵀ → IsForwardLevels B g := by
    intro B hB
    have hnormr : ∀ x, HierarchyDemocracyRefutation.residual B x = √(Sq B x) := by
      intro x
      rw [HierarchyDemocracyRefutation.residual, hnormv]
      simp [Sq]
    -- Expansion of the residual squares uses orthogonality of M g - d to the image of M.
    have hres : ∀ x : Fin 3 → ℝ,
        Sq B x = Sq B g + ∑ i, ((lapT B *ᵥ (x - g)) i) ^ 2 := by
      intro x
      rcases hB with rfl | rfl
      · simp [Sq, hL, hd, Matrix.mulVec, dotProduct, Fin.sum_univ_three, g]
        ring
      · simp [Sq, hLt, hdt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, g]
        ring
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [hnormr, hnormr]
      apply Real.sqrt_le_sqrt
      rw [hres x]
      linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
        sq_nonneg ((lapT B *ᵥ (x - g)) i))]
    have hle := hx g
    rw [hnormr, hnormr] at hle
    have hSqNonneg : 0 ≤ Sq B g := by
      change 0 ≤ ∑ i, ((lapT B *ᵥ g) i - indeg B i) ^ 2
      exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    rw [Real.sqrt_le_sqrt_iff hSqNonneg, hres x] at hle
    have hzero : ∀ i, (lapT B *ᵥ (x - g)) i = 0 := by
      have hsum : ∑ i, ((lapT B *ᵥ (x - g)) i) ^ 2 = 0 := by
        have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
          sq_nonneg ((lapT B *ᵥ (x - g)) i))
        linarith
      intro i
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 hsum i
          (Finset.mem_univ i))
    -- The nullspace consists of constant vectors in either orientation.
    have hdiff : x 0 = x 2 + 7 / 2 ∧ x 1 = x 2 + 7 / 2 := by
      rcases hB with rfl | rfl
      · have e0 := hzero 0
        have e2 := hzero 2
        simp [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three, g] at e0 e2
        constructor <;> linarith only [e0, e2]
      · have e1 := hzero 1
        have e2 := hzero 2
        simp [hLt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, g] at e1 e2
        constructor <;> linarith only [e1, e2]
    -- The coordinates of g sum to zero, so every constant shift increases its squared norm.
    rw [hnormv, hnormv]
    apply Real.sqrt_le_sqrt
    simp only [Fin.sum_univ_three]
    simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val, g]
    rw [hdiff.1, hdiff.2]
    nlinarith only [sq_nonneg (x 2 + 7 / 3)]
  have hconn : WeaklyConnected A := by
    have adj : ∀ i j : Fin 3, 0 < A i j →
        (SimpleGraph.fromRel fun i j : Fin 3 => 0 < A i j).Adj i j := by
      intro i j hij
      rw [SimpleGraph.fromRel_adj]
      refine ⟨fun hne => ?_, Or.inl hij⟩
      subst hne
      rw [hdiag] at hij
      exact lt_irrefl _ hij
    have hall : ∀ k : Fin 3,
        (SimpleGraph.fromRel fun i j : Fin 3 => 0 < A i j).Reachable 0 k := by
      intro k
      fin_cases k
      · exact SimpleGraph.Reachable.refl _
      · exact (adj 0 1 (by simp [A])).reachable
      · exact (adj 0 2 (by simp [A])).reachable
    exact ⟨fun i j => (hall i).symm.trans (hall j)⟩
  have hf : forwardDemocracy A g = 1 := by
    simp [forwardDemocracy, A, g, Fin.sum_univ_three]
  have hb : forwardDemocracy Aᵀ g = 1 := by
    simp [forwardDemocracy, A, g, Matrix.transpose_apply, Fin.sum_univ_three]
  have hbalanced := (h 3 A hnn hdiag hconn g g
    (hlev A (Or.inl rfl)) (hlev Aᵀ (Or.inr rfl))).mp ⟨hf, hb⟩
  have h0 := hbalanced 0
  rw [hd, hdt] at h0
  norm_num at h0

end D5.S3.Combinatorics.Graph.Hierarchy.MoutsinasBalanceRefutation
