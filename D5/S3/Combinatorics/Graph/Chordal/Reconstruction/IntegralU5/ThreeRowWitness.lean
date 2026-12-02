/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5/ThreeRowWitness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The explicit integral three-row witness and its six-letter difference words. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.GroupAndMetric

set_option autoImplicit false

namespace IntegralU5

def A : U5 := ⟨0, 1, -1, 0, 1, 0, 1, 1, 0, 2⟩
def B : U5 := ⟨0, 1, 1, 0, 2, 0, -1, 4, -1, -2⟩
def C : U5 := ⟨0, 0, 0, 1, 1, 3, 0, 0, 0, 0⟩

private def letter (i : Fin 4) (positive : Bool) (a b c : ℤ) : U5 :=
  rectangle i (sign positive) a b c

private def wordAB : List U5 :=
  [letter 1 false 0 1 1,
   letter 1 false 0 0 0,
   letter 3 true 1 0 1,
   letter 3 true 0 0 0,
   letter 3 true 0 0 0,
   letter 3 true 1 0 0]

private def wordAC : List U5 :=
  [letter 3 true 1 1 0,
   letter 3 true 0 0 0,
   letter 2 false 4 (-3) 0,
   letter 2 false 0 0 0,
   letter 2 false 0 0 0,
   letter 1 false (-1) 0 0]

private def wordBC : List U5 :=
  [letter 3 false 1 (-4) 1,
   letter 3 false 0 0 0,
   letter 2 false 4 2 0,
   letter 2 false 0 0 0,
   letter 2 false 0 0 0,
   letter 1 true 1 0 0]

theorem three_row_witness_pairwise_dist_le_six :
    WordDistLe 6 A B ∧ WordDistLe 6 A C ∧ WordDistLe 6 B C := by
  refine ⟨⟨wordAB, by decide, ?_, rfl⟩, ⟨wordAC, by decide, ?_, rfl⟩,
    ⟨wordBC, by decide, ?_, rfl⟩⟩
  all_goals
    intro L hL
    simp only [wordAB, wordAC, wordBC, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with h | h | h | h | h | h
    all_goals
      subst L
      apply rectangle_isConjElem

end IntegralU5
