/- GID: D5/S3/Combinatorics/Graph/UniDomination/EncodedPadding
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/UniDomination/EncodedPadding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The adjacency-word padding reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.ExplicitPolarity

namespace GraphDomination45946

/-- Explicit labels for the input block, polarity block, and isolates. -/
abbrev PaddedVertex (m q t : ℕ) := (Fin m ⊕ NormalizedPoint q) ⊕ Fin t

def paddedVertexEquivFin (m q t : ℕ) : PaddedVertex m q t ≃ Fin (paddedOrder m q t) :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) (normalizedPointEquivFin q)).trans
    finSumFinEquiv) (Equiv.refl _)).trans finSumFinEquiv

def normalizedPaddedGraph {m : ℕ} (A : AdjacencyMatrix m) (q t : ℕ) :
    SimpleGraph (PaddedVertex m q t) :=
  (A.graph.sum (normalizedPolarityGraph q)).sum (⊥ : SimpleGraph (Fin t))

instance {m : ℕ} (A : AdjacencyMatrix m) (q t : ℕ) :
    DecidableRel (normalizedPaddedGraph A q t).Adj := by
  rintro ((i | i) | i) ((j | j) | j)
  · change Decidable (A.edge i j = true)
    infer_instance
  · exact isFalse (by simp [normalizedPaddedGraph])
  · exact isFalse (by simp [normalizedPaddedGraph])
  · exact isFalse (by simp [normalizedPaddedGraph])
  · change Decidable ((normalizedPolarityGraph q).Adj i j)
    infer_instance
  · exact isFalse (by simp [normalizedPaddedGraph])
  · exact isFalse (by simp [normalizedPaddedGraph])
  · exact isFalse (by simp [normalizedPaddedGraph])
  · exact isFalse (by simp [normalizedPaddedGraph])

def normalizedPaddingMatrix {m : ℕ} (A : AdjacencyMatrix m) (q t : ℕ) :
    AdjacencyMatrix (paddedOrder m q t) :=
  let e := (paddedVertexEquivFin m q t).symm
  letI : DecidableRel ((normalizedPaddedGraph A q t).comap e).Adj := fun i j =>
    inferInstanceAs (Decidable ((normalizedPaddedGraph A q t).Adj (e i) (e j)))
  AdjacencyMatrix.ofGraph ((normalizedPaddedGraph A q t).comap e)

theorem normalizedPaddingMatrix_value {m : ℕ} (A : AdjacencyMatrix m) (q t : ℕ)
    [Fact q.Prime] :
    packingValue (normalizedPaddingMatrix A q t).graph = packingValue A.graph + (q + 2) + t := by
  unfold normalizedPaddingMatrix
  rw [AdjacencyMatrix.graph_ofGraph]
  rw [packingValue_iso (SimpleGraph.Iso.comap _ _)]
  rw [normalizedPaddedGraph, packingValue_padding, packingValue_normalizedPolarityGraph]

/-- The graph encoding with prime and isolate counts determined by the input order. -/
def padMatrix (a d : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) {m : ℕ} (A : AdjacencyMatrix m) :
    AdjacencyMatrix (paddedOrder m (paddingPrime d m) (paddingIsolates a d m hd h₁ h₄)) :=
  normalizedPaddingMatrix A (paddingPrime d m) (paddingIsolates a d m hd h₁ h₄)

theorem padMatrix_threshold_iff (a d : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) {m : ℕ} (A : AdjacencyMatrix m) :
    thresholdLanguage 4 1 A.encode ↔ thresholdLanguage a d (padMatrix a d hd h₁ h₄ A).encode := by
  let q := paddingPrime d m
  let t := paddingIsolates a d m hd h₁ h₄
  let : Fact q.Prime := ⟨(paddingPrime_spec d m).2.1⟩
  have hceil := (paddingIsolates_spec a d m hd h₁ h₄).2.2.2.2
  rw [thresholdLanguage_encode_iff 4 1 (by decide), thresholdLanguage_encode_iff a d hd,
    ← Nat.ceil_le, ← Nat.ceil_le, hceil]
  have hsource : (4 : ℚ) / 1 = 4 := by norm_num
  rw [show ((4 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = 4 from hsource]
  change sourceCutoff m ≤ packingValue A.graph ↔
    paddedCutoff m q t ≤ packingValue (normalizedPaddingMatrix A q t).graph
  rw [normalizedPaddingMatrix_value]
  unfold paddedCutoff
  omega

/-- Total word map. A malformed source word maps to a malformed target word. -/
def padWord (a d : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) (word : List Bool) : List Bool :=
  match AdjacencyMatrix.decode word with
  | none => []
  | some ⟨_, A⟩ => (padMatrix a d hd h₁ h₄ A).encode

theorem padWord_correct (a d : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) (word : List Bool) :
    thresholdLanguage 4 1 word ↔ thresholdLanguage a d (padWord a d hd h₁ h₄ word) := by
  unfold padWord
  cases h : AdjacencyMatrix.decode word with
  | none =>
    have hempty : AdjacencyMatrix.decode [] = none := rfl
    simp [thresholdLanguage, h, hempty]
  | some entry =>
    obtain ⟨m, A⟩ := entry
    rw [← AdjacencyMatrix.encode_of_decode h]
    exact padMatrix_threshold_iff a d hd h₁ h₄ A

theorem padWord_length (a d : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) (word : List Bool) :
    (padWord a d hd h₁ h₄ word).length ≤
      2 * (paddingOrderCoefficient d + 1) ^ 2 * word.length := by
  unfold padWord
  cases h : AdjacencyMatrix.decode word with
  | none => exact Nat.zero_le _
  | some entry =>
    obtain ⟨m, A⟩ := entry
    rw [← AdjacencyMatrix.encode_of_decode h]
    exact paddedEncoding_length_le_linear d _ (paddingIsolates_spec a d m hd h₁ h₄).2.1
      A (padMatrix a d hd h₁ h₄ A)

end GraphDomination45946
