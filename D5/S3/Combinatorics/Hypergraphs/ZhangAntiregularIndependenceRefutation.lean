/- GID: D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.claim; result=D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.result; claim=D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.claim
   digest: An antiregular 3-hypergraph shares its independence polynomial with a non-isomorphic T2 hypergraph. -/

import D5.S3.Combinatorics.Hypergraphs.ZhangThresholdIndependenceRefutation

/-!
# Independence-polynomial uniqueness for antiregular hypergraphs

E. Zhang, arXiv:2303.01024v1, poses the question within the T2 class in §4
immediately before Example 3 and repeats it in §5. The construction below uses
Definition 1.1 and Equation (5), with threshold and polynomial meanings from
Definition 4.1(T2) and Equation (8).
-/

namespace D5.S3.Combinatorics.Hypergraphs.ZhangAntiregularIndependenceRefutation

open ZhangThresholdIndependenceRefutation (KHypergraph IsT2Threshold indepPoly Isomorphic)

/-- A nonempty initial segment of either antiregular building string gives the
edges in the introduction order `f`. Positions before `k - 1` have bit zero.
At position `k - 1` the bit is `oneAtK`, and successive bits alternate. A
`k`-subset becomes an edge exactly when its last vertex has bit one. -/
def IsAntiregular {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (A : KHypergraph k V) : Prop :=
  ∃ (n : ℕ) (f : Fin n ≃ V) (oneAtK : Bool), 0 < n ∧
    ∀ S : Finset (Fin n), S.card = k →
      (S.map f.toEmbedding ∈ A.edges ↔
        ∃ i : Fin n, i ∈ S ∧ (∀ j ∈ S, j ≤ i) ∧ k - 1 ≤ i.val ∧
          (i.val - (k - 1)) % 2 = (if oneAtK then 0 else 1))

/-- The positive answer to Zhang's question about a finite antiregular
`k`-hypergraph within the T2-threshold class, for `k ≥ 3`. -/
def claim : Prop :=
  ∀ (k : ℕ) (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : KHypergraph k V) (H : KHypergraph k W),
    3 ≤ k → IsAntiregular A → IsT2Threshold A → IsT2Threshold H →
      indepPoly A = indepPoly H → Isomorphic A H

section
open ZhangThresholdIndependenceRefutation.Witnesses
  (H5 K5 h5_threshold k5_threshold polynomials_equal not_isomorphic)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The building string `00101` in order `3, 1, 2, 0, 4` gives exactly `K5`. -/
private theorem k5_antiregular : IsAntiregular K5 := by
  refine ⟨5, Equiv.swap (0 : Fin 5) 3, true, by decide, ?_⟩
  intro S
  fin_cases S <;> simp only [K5] <;> decide

/-- The five-vertex pair refutes the antiregular uniqueness question. -/
theorem result : ¬ claim := by
  intro h
  rcases h 3 (Fin 5) (Fin 5) K5 H5 (by decide) k5_antiregular
      k5_threshold h5_threshold polynomials_equal.symm with ⟨σ, hσ⟩
  apply not_isomorphic
  refine ⟨σ.symm, ?_⟩
  intro e
  have hm : (e.map σ.symm.toEmbedding).map σ.toEmbedding = e :=
    (Equiv.finsetCongr σ).apply_symm_apply e
  simpa only [hm] using (hσ (e.map σ.symm.toEmbedding)).symm

end
end D5.S3.Combinatorics.Hypergraphs.ZhangAntiregularIndependenceRefutation
