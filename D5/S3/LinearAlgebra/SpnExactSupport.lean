/- GID: D5/S3/LinearAlgebra/SpnExactSupport
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/SpnExactSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relate exact matrix graph realization to the weak-support SPN graph property. -/

module

public import D5.S3.LinearAlgebra.SpnReductions
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-!
# Exact matrix graph realization and SPN graphs

The equivalence uses the perturbation and closedness
argument underlying Shaked-Monderer, *SPN graphs: when copositive = SPN*,
arXiv:1604.02172v1, Lemma 4.2, PDF p. 11 (LAA 509 (2016), 82–113).
The exact realization convention is that of Hogben–Shaked-Monderer,
*SPN Graphs*, ELA 35 (2019), 376–386, DOI 10.13001/1081-3810.3747, p. 376.
-/

@[expose] public section

open Matrix Set

namespace D5.S3.LinearAlgebra.Copositive

noncomputable section

universe u

variable {V : Type u}

/-- The off-diagonal nonzero pattern of a real matrix is exactly the edge
relation of the graph. The diagonal and the signs on edges are unrestricted. -/
def ExactSupportedOn (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop :=
  ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)

/-- A positive lower bound for the magnitudes of all negative entries.
Including one in the finite set ensures existence even for empty matrices
and for matrices with no negative entries. -/
private theorem exists_perturbation_bound [Fintype V] (A : Matrix V V ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, A i j < 0 → δ ≤ -A i j := by
  classical
  let negativePairs : Finset (V × V) :=
    Finset.univ.filter (fun p => A p.1 p.2 < 0)
  let values : Finset ℝ := insert 1 (negativePairs.image (fun p => -A p.1 p.2))
  have hvalues : values.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := values.min' hvalues
  have hmem : δ ∈ values := Finset.min'_mem values hvalues
  have hpos : 0 < δ := by
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp h
      rw [← heq]
      exact neg_pos.mpr (Finset.mem_filter.mp hp).2
  refine ⟨δ, hpos, fun i j hij => ?_⟩
  apply Finset.min'_le
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr
    ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

/-- The weak-support property SPNGraph is equivalent to the paper's exact
realization convention. For the reverse implication, perturb a weakly
supported COP matrix by a small positive multiple of the adjacency matrix.
The finite bound excludes cancellation at negative edges. Closedness of
the SPN cone then gives the unperturbed matrix. -/
theorem spnGraph_iff_exactSupportedOn [Fintype V] (G : SimpleGraph V) :
    SPNGraph G ↔
      ∀ A : Matrix V V ℝ, ExactSupportedOn G A → COP A → SPN A := by
  classical
  constructor
  · intro hG A hAs hA
    apply hG A _ hA
    intro i j hij hn
    by_contra hne
    exact hn ((hAs i j hij).mp hne)
  · intro hG A hAs hA
    obtain ⟨δ, hδ, hbound⟩ := exists_perturbation_bound A
    let D : Matrix V V ℝ := G.adjMatrix ℝ
    let F : ℝ → Matrix V V ℝ := fun t => A + t • D
    have hD : D.IsSymm := G.isSymm_adjMatrix
    have hDnonneg (i j : V) : 0 ≤ D i j := by
      by_cases h : G.Adj i j <;> simp [D, h]
    have hF : Continuous F := by
      apply continuous_matrix
      intro i j
      change Continuous (fun t : ℝ => A i j + t * D i j)
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hclosed : IsClosed (F ⁻¹' {B : Matrix V V ℝ | SPN B}) :=
      isClosed_SPN.preimage hF
    have hsubset : Ioo (0 : ℝ) δ ⊆ F ⁻¹' {B : Matrix V V ℝ | SPN B} := by
      intro t ht
      have hpert : COP (F t) := by
        apply hA.of_le
        · exact Matrix.isHermitian_iff_isSymm.mpr
            (hA.isHermitian.isSymm.add (hD.smul t))
        · intro i j
          change A i j ≤ A i j + t * D i j
          exact le_add_of_nonneg_right (mul_nonneg ht.1.le (hDnonneg i j))
      have hexact : ExactSupportedOn G (F t) := by
        intro i j hij
        change (A i j + t * D i j ≠ 0 ↔ G.Adj i j)
        by_cases hadj : G.Adj i j
        · have hone : D i j = 1 := by simp [D, hadj]
          rw [hone, mul_one]
          constructor
          · intro _
            exact hadj
          · intro _ hzero
            have hneg : A i j < 0 := by linarith [ht.1]
            have hle := hbound i j hneg
            linarith [ht.2]
        · have hzero : D i j = 0 := by simp [D, hadj]
          rw [hzero, mul_zero, add_zero, hAs i j hij hadj]
          simp [hadj]
      exact hG (F t) hexact hpert
    have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) δ) := by
      rw [closure_Ioo hδ.ne]
      exact ⟨le_rfl, hδ.le⟩
    have hsp : SPN (F 0) := closure_minimal hsubset hclosed hzero
    simpa [F] using hsp

end

end D5.S3.LinearAlgebra.Copositive
