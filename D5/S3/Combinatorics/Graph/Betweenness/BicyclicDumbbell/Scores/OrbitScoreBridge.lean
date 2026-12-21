/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/OrbitScoreBridge
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Transfer Boolean score checks to decoded representative lists. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbitUse

open MostafaLeaf MostafaSubdivision

namespace MostafaCompletion

def keyCheck (k : Nat) (key : List Nat) : Bool :=
  ((decodeKey k key).map fastCheckCode).getD false

theorem keyCheck_of_serial {k : Nat} (c : Code k (k+1)) (key : List Nat)
    (hserial : serialCode c = key) (hk : k ≤ 16) (hx : ∀ i, c.extra i < 16)
    (hcheck : fastCheckCode c = true) : keyCheck k key = true := by
  rw [← hserial, keyCheck, decodeKey_serial c hk hx]
  exact hcheck

def keyRange (k : Nat) (keys : List (List Nat)) (start count : Nat) : Prop :=
  ((keys.drop start).take count).all (keyCheck k) = true

theorem cover_checked_of_keys {k : Nat} {keys : List (List Nat)}
    (hcover : orbitCover k = keys.filterMap (decodeKey k))
    (hkeys : keys.all (keyCheck k) = true) : (orbitCover k).all fastCheckCode = true := by
  rw [hcover]
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨key, hmem, hdecode⟩ := List.mem_filterMap.mp hc
  have h := List.all_eq_true.mp hkeys key hmem
  simpa only [keyCheck, hdecode, Option.map_some, Option.getD_some] using h


end MostafaCompletion
