/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/MostafaResidualCover
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Reduce the finite cover by excluding cut and triangle cases. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaTriangle

open MostafaSubdivision SimpleGraph MostafaPerfectReversal

namespace MostafaLeaf

def skipCode {k : ℕ} (c : Code k (k+1)) : Bool :=
  hasCoreCut (endpointTuple c) || !passesTriangleGuard c

theorem fastCheckCode_of_skipCode {k : ℕ} (c : Code k (k+1))
    (h : skipCode c = true) : fastCheckCode c = true := by
  simp only [skipCode, Bool.or_eq_true, Bool.not_eq_true'] at h
  exact h.elim (fastCheckCode_of_coreCut c) (fastCheckCode_of_triangleGuard c)

def residualCoreCover (k : ℕ) : List (Code k (k+1)) :=
  (connectedCoreCover k).filter passesTriangleGuard

theorem residualCoreCover_eq_filter (k : ℕ) :
    residualCoreCover k = (cover k).filter (fun c => !skipCode c) := by
  unfold residualCoreCover
  rw [connectedCoreCover_eq_filter, List.filter_filter]
  simp only [skipCode, Bool.not_or, Bool.not_not, Bool.and_comm]

theorem all_residualCoreCover (k : ℕ) :
    (residualCoreCover k).all fastCheckCode = (cover k).all fastCheckCode := by
  rw [residualCoreCover_eq_filter]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  constructor
  · intro h c hc
    cases hs : skipCode c
    · exact h c (List.mem_filter.mpr ⟨hc, by simp [hs]⟩)
    · exact fastCheckCode_of_skipCode c hs
  · exact fun h c hc => h c (List.mem_filter.mp hc).1

def residualCoreCheck : Bool :=
  (List.finRange 7).all fun k => (residualCoreCover k.val).all fastCheckCode

theorem residualCoreCheck_eq : residualCoreCheck = coverCheck := by
  trans fastCoverCheck
  · exact congrArg ((List.finRange 7).all) (funext fun k => all_residualCoreCover k.val)
  · exact fastCoverCheck_eq

theorem residualCoreCheck_iff :
    residualCoreCheck = true ↔ ∀ k (c : Code k (k+1)), Candidate c →
      4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  rw [residualCoreCheck_eq, coverCheck_iff]

def guardSlice (k start count : ℕ) : Bool :=
  (((cover k).drop start).take count).all skipCode

theorem coverSlice_of_guardSlice {k start count : ℕ} (h : guardSlice k start count = true) :
    coverSlice k start count = true := by
  apply List.all_eq_true.mpr
  exact fun c hc => fastCheckCode_of_skipCode c (List.all_eq_true.mp h c hc)

theorem strict_small_leaves_of_residualCoreCheck
    {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcheck : residualCoreCheck = true)
    (hG : G.Connected) (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 10 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 16)
    (hleaf : ∃ v, G.degree v = 1) :
    4 * discordant (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) <
      (Fintype.card V - 6) * concordant (fun v => G.degree v)
        (MostafaSpearmanGraph.betweenness G) := by
  rw [residualCoreCheck_eq] at hcheck
  exact strict_small_leaves_of_cover G hcheck hG hm hn hn' hleaf

end MostafaLeaf
