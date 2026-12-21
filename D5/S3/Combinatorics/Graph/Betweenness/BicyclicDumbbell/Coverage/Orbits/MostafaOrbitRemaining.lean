/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitRemaining
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Relate the orbit score checks to the finite cover check. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbitInvariant
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.OrbitCount3
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.OrbitCount5
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.PermCounts

open SimpleGraph MostafaSubdivision MostafaPerfectReversal

namespace MostafaLeaf

theorem orbitSample_decode :
    decodeKey 3 (orbitKey representative) = some representative := by
  have hs : orbitKey representative = serialCode representative := by decide +kernel
  rw [hs]
  exact decodeKey_serial representative (by decide) (by decide +kernel)

theorem orbitCoverThree_head : (orbitCover 3).head? = some representative := by
  have hh := residualThree_head
  cases h : residualCoreCover 3 with
  | nil => simp [h] at hh
  | cons c cs =>
    have he : c = representative := by simpa [h] using hh
    unfold orbitCover orbitKeys
    rw [h,he,List.map_cons,List.eraseDups_cons,List.filterMap_cons,orbitSample_decode]
    rfl

theorem orbitCover_zero : orbitCover 0 = [] := by rfl
theorem orbitCover_one : orbitCover 1 = [] := by rfl
theorem orbitCover_two : orbitCover 2 = [] := by rfl

def remainingOrbitCheck : Bool :=
  (orbitCover 3).tail.all fastCheckCode &&
  (orbitCover 4).all fastCheckCode &&
  (orbitCover 5).all fastCheckCode &&
  (orbitCover 6).all fastCheckCode

theorem remainingOrbitCheck_eq : remainingOrbitCheck = orbitCheck := by
  have h3 : (orbitCover 3).all fastCheckCode =
      (orbitCover 3).tail.all fastCheckCode := by
    have hh := orbitCoverThree_head
    cases h : orbitCover 3 with
    | nil => simp [h] at hh
    | cons c cs =>
      have he : c = representative := by simpa [h] using hh
      simp [he,connected_sample]
  have hlist : List.finRange 7 = [0,1,2,3,4,5,6] := by decide
  unfold orbitCheck
  rw [hlist]
  simp only [List.all_cons,List.all_nil,Bool.and_true]
  change remainingOrbitCheck =
    ((orbitCover 0).all fastCheckCode &&
      ((orbitCover 1).all fastCheckCode &&
      ((orbitCover 2).all fastCheckCode &&
      ((orbitCover 3).all fastCheckCode &&
      ((orbitCover 4).all fastCheckCode &&
      ((orbitCover 5).all fastCheckCode && (orbitCover 6).all fastCheckCode))))))
  rw [orbitCover_zero,orbitCover_one,orbitCover_two,h3]
  simp only [remainingOrbitCheck,List.all_nil,Bool.true_and,Bool.and_assoc]

theorem remainingOrbitCheck_iff :
    remainingOrbitCheck = true ↔ remainingCoreCheck = true := by
  rw [remainingOrbitCheck_eq, orbitCheck_iff]

theorem remainingOrbitCount3 : (orbitCover 3).tail.length = 363 := by
  rw [List.length_tail, orbitCover_length,orbitCount3]

theorem orbitCoverCount5 : (orbitCover 5).length = 150 := by
  rw [orbitCover_length,orbitCount5]

theorem strict_small_leaves_of_remainingOrbitCheck {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcheck : remainingOrbitCheck = true) (hG : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 10 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 15)
    (hleaf : ∃ v, G.degree v = 1) :
    4 * discordant (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) <
      (Fintype.card V - 6) * concordant (fun v => G.degree v)
        (MostafaSpearmanGraph.betweenness G) := by
  rw [remainingOrbitCheck_eq] at hcheck
  exact strict_small_leaves_of_orbitCheck G hcheck hG hm hn hn' hleaf

end MostafaLeaf
