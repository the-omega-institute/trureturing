/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase27LeafProfiles
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-case27-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six receiver parity constraints leave two free-axis orbits. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43LeafCounts

/-! In the Case 27 red support, two leaf rows and four centre rows leave only
two unordered profiles. The parity argument uses the same five-axis action as Case 43. -/

set_option autoImplicit false

namespace Q9ThirteenCase27LeafProfiles

open Q9ThirteenCase43LeafCounts (Pair coefficient receiver)
open private complete_sym profiles alphabet mem_alphabet allUsed from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43LeafCounts

/-- The leaf rows at transverse masks 2 and 4. -/
def leafRow (k : Fin 2) : Fin 4 × List (Fin 4) :=
  ![(0, [0, 2, 3, 0]), (1, [1, 3, 2, 1])] k

/-- The centre rows at transverse masks 0, 6, 10 and 12. -/
def centreRow (k : Fin 4) : Fin 4 × List (Fin 4) :=
  ![(2, [0, 1]), (3, [0, 1]), (0, [0]), (1, [1])] k

/-- At the free centre, the free neighbours are the leaves with nonzero
coefficient. A transverse neighbour is present when its sum is nonzero. -/
def centreDegree (m : Multiset Pair) (k : Fin 4) (incoming : List (Fin 4)) : Nat :=
  (m.map (fun a => if coefficient k a ≠ 0 then 1 else 0)).sum +
    incoming.countP (fun j => decide ((m.map (coefficient j)).sum ≠ 0))

def axialProfile : Multiset Pair :=
  ([(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)] : List Pair)

def diagonalProfile : Multiset Pair :=
  ([(0, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)] : List Pair)

private def overfull (n : Nat) : Bool := decide (3 < n ∧ n % 2 = 1)

private def rejects (m : Multiset Pair) : Bool :=
  ((List.finRange 4).any fun k =>
    let row := centreRow k
    overfull (centreDegree m row.1 row.2)) ||
  (alphabet.any fun a => decide (a ∈ m) && (List.finRange 2).any fun k =>
    let row := leafRow k
    overfull (receiver m a row.1 row.2))

private def isRemaining (m : Multiset Pair) : Bool :=
  decide (m = axialProfile) || decide (m = diagonalProfile)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check :
    ((profiles 5 alphabet).all fun m =>
      !allUsed m.val || rejects m.val || isRemaining m.val) = true := by
  decide +kernel

/-- The receiver parities for the Case 27 transverse support leave an axial
profile and a diagonal profile. These are complete (S_5)-orbit invariants. -/
theorem remaining_profiles (m : Sym Pair 5)
    (hused : ∀ k : Fin 4, ∃ a ∈ m.val, coefficient k a ≠ 0)
    (hc : ∀ k : Fin 4, let d := centreDegree m.val (centreRow k).1 (centreRow k).2
      ¬(3 < d ∧ d % 2 = 1))
    (hl : ∀ a ∈ m.val, ∀ k : Fin 2, let d := receiver m.val a (leafRow k).1 (leafRow k).2
      ¬(3 < d ∧ d % 2 = 1)) :
    m.val = axialProfile ∨ m.val = diagonalProfile := by
  have hm := complete_sym 5 alphabet m (fun a _ => mem_alphabet a.1 a.2)
  have hu : allUsed m.val = true := by
    apply List.all_eq_true.mpr
    intro k _
    obtain ⟨a, ha, hn⟩ := hused k
    apply decide_eq_true
    rw [Multiset.countP_eq_card_filter]
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨a, Multiset.mem_filter.mpr ⟨ha, hn⟩⟩
  have hreject : rejects m.val = false := by
    unfold rejects
    have hcenter : ((List.finRange 4).any fun k =>
        overfull (centreDegree m.val (centreRow k).1 (centreRow k).2)) = false := by
      apply List.any_eq_false.mpr
      intro k _
      simpa only [overfull, decide_eq_true_eq] using hc k
    rw [hcenter, Bool.false_or]
    apply List.any_eq_false.mpr
    intro a _
    by_cases ha : a ∈ m.val
    · rw [show decide (a ∈ m.val) = true from decide_eq_true ha, Bool.true_and]
      have hrows : ((List.finRange 2).any fun k =>
          overfull (receiver m.val a (leafRow k).1 (leafRow k).2)) = false :=
        List.any_eq_false.mpr fun k _ => by
          simpa only [overfull, decide_eq_true_eq] using hl a ha k
      rw [hrows]
      decide
    · rw [show decide (a ∈ m.val) = false from decide_eq_false ha, Bool.false_and]
      decide
  have hcheck := List.all_eq_true.mp check m hm
  have hremain : isRemaining m.val = true := by
    simpa only [hu, hreject, Bool.not_true, Bool.false_or] using hcheck
  simpa only [isRemaining, Bool.or_eq_true, decide_eq_true_eq] using hremain

end Q9ThirteenCase27LeafProfiles
