/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalCapDeficitInventory
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/PhysicalCapDeficitInventory
   mirror-E: none(waiver:literal-signed-diamond-sampler)
   anchors: []
   utility: none
   digest: An exterior cap makes the literal physical mark-score histogram independent of the exterior word. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDiamondMarkInventory
import Mathlib.Tactic.FinCases

open DiamondExterior DiamondDirectedJoin DiamondLiteralMarkTable DiamondLiteralPartition
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalCapDeficitInventory

private theorem cap_encoded (w : Fin 64) (ws : List (Fin 64))
    (hc : caps ((w::ws).map returnType) ≠ 0) :
    encoded (caps ((w::ws).map returnType)) (swaps ((w::ws).map returnType)) = 2 := by
  unfold encoded
  rw [if_neg hc]

/-- Literal center score depends only on the cap exterior state when any
exterior tile is a cap. This retains the actual six owned-mark observations. -/
theorem physical_score_cap_exterior (c w : Fin 64) (ws : List (Fin 64))
    (hc : caps ((w::ws).map returnType) ≠ 0) :
    ownedMarkCount c (rawConsWord w ws) = ownedMarkCount c (state 2) := by
  have h := ownedMarkCountExact c w ws
  dsimp only at h
  rw [cap_encoded w ws hc] at h
  exact h

/-- Local census by literal center return class and its physical six-probe
score. Reverse the seven mark columns to read deficit relative to six. -/
theorem physical_cap_exterior_inventory (w : Fin 64) (ws : List (Fin 64))
    (hc : caps ((w::ws).map returnType) ≠ 0) (t : Kind) (b : Fin 7) :
    (Finset.univ.filter fun c : Fin 64 =>
      returnType c=t ∧ ownedMarkCount c (rawConsWord w ws)=b.val).card =
      (![![0,7,4,8,0,0,4],![0,7,4,8,0,0,4],![0,18,0,0,0,0,0]] :
        Kind → Fin 7 → Nat) t b := by
  classical
  have h := inventory_of_exterior t w ws b
  dsimp only at h
  rw [cap_encoded w ws hc] at h
  fin_cases t <;> fin_cases b <;> exact h

/-- Group the two through types, without discarding the separate cap row.
In deficit order 0,…,6, the through weights are 8,0,0,16,8,14,0 and the cap
weight 18 is supported only at deficit five. -/
theorem grouped_deficit_census (w : Fin 64) (ws : List (Fin 64))
    (hc : caps ((w::ws).map returnType) ≠ 0) (d : Fin 7) :
    (let b := d.rev
     let size := fun t : Kind =>
        (Finset.univ.filter fun c : Fin 64 =>
          returnType c=t ∧ ownedMarkCount c (rawConsWord w ws)=b.val).card
     (size 0 + size 1,size 2)) =
      ((![8,0,0,16,8,14,0] : Fin 7 → Nat) d,
       (![0,0,0,0,0,18,0] : Fin 7 → Nat) d) := by
  classical
  dsimp only
  rw [physical_cap_exterior_inventory w ws hc 0,physical_cap_exterior_inventory w ws hc 1,
      physical_cap_exterior_inventory w ws hc 2]
  fin_cases d <;> decide

/-- Puncturing a cyclic word can remove at most one of its literal caps. -/
theorem two_caps_force_capped_puncture (left right : List (Fin 64)) (c : Fin 64)
    (h : 2 ≤ caps ((left ++ c::right).map returnType)) :
    caps ((right ++ left).map returnType) ≠ 0 := by
  simp only [caps,List.map_append,List.map_cons,List.count_append,List.count_cons] at h ⊢
  split at h <;> omega

/-- Cutting the original word at any center leaves a capped exterior if
there are at least two physical caps. -/
theorem two_caps_give_physical_local_score
    (left right : List (Fin 64)) (c w : Fin 64) (ws : List (Fin 64))
    (h : 2 ≤ caps ((left ++ c::right).map returnType))
    (he : right ++ left = w::ws) :
    ownedMarkCount c (rawConsWord w ws) = ownedMarkCount c (state 2) := by
  apply physical_score_cap_exterior
  rw [←he]
  exact two_caps_force_capped_puncture left right c h

#print axioms two_caps_give_physical_local_score
#print axioms physical_score_cap_exterior
#print axioms physical_cap_exterior_inventory
#print axioms grouped_deficit_census
end D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalCapDeficitInventory
