import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenThreeEmpty

/-! The case of thirteen pure banks, two empty banks and one mixed bank.
The cube action normalizes the three exceptional masks while retaining the
distinguished mixed mask. Every empty bank needs a monochromatic triple of
incoming directions. Signed exterior rows exclude the remaining supports. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ThirteenTwoEmpty

open Finset
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ThreeMixedMaskOrbits (representative)
open Q9ThirteenThreeEmpty (Receivable)
open Q9FourteenPureIncidenceRows (incoming)
open Q9FourteenPureOrbitData (Obstruction)
open Q9FifteenPureOrbitCover (ExteriorCondition)
open Q9ModThreeRowCovariance (RowSupported)
open private pureBanks available ValidFor excludes_support from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenThreeEmpty
open private decode supportCode decode_supportCode from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureOrbitCover
open private noSingleton bit_noSingleton from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FifteenPureOrbitCover

private def mixedMask (k : Fin 6) (m : Fin 3) : Mask :=
  (((List.finRange 16).filter fun p => p ∈ representative k)[m.val]?).getD 0

private theorem index_mixed (k : Fin 6) (p : Mask) (hp : p ∈ representative k) :
    ∃ m : Fin 3, mixedMask k m = p := by
  have h : ∀ x : Mask, x ∈ representative k → ∃ m : Fin 3, mixedMask k m = x := by
    fin_cases k <;> decide +kernel
  exact h p hp

private def redSupport (k : Fin 6) (m : Fin 3) (R : Finset Mask) : Finset Mask :=
  insert (mixedMask k m) R

private def blueSupport (k : Fin 6) (m : Fin 3) (R : Finset Mask) : Finset Mask :=
  insert (mixedMask k m) ((pureBanks k) \ R)

private def emptyBanks (k : Fin 6) (m : Fin 3) : Finset Mask :=
  (representative k).erase (mixedMask k m)

private def passes (k : Fin 6) (m : Fin 3) (r : Finset Mask) : Bool :=
  let R := redSupport k m r
  let B := blueSupport k m r
  noSingleton (supportCode R) && noSingleton (supportCode B) &&
    ((List.finRange 16).all fun p =>
      decide (p ∈ emptyBanks k m → 3 ≤ (incoming R p).card ∨ 3 ≤ (incoming B p).card))

private def certs (k : Fin 6) (m : Fin 3) : List (Nat × Obstruction) :=
  match k.val, m.val with
  | 0, 0 => [
      (2456, ⟨false, 0, [(1, 2), (2, 1)]⟩),
      (36968, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (37928, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (37448, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (38408, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (50224, ⟨false, 0, [(2, 1), (8, 1)]⟩),
      (41552, ⟨false, 0, [(1, 2), (8, 1)]⟩),
      (26128, ⟨true, 0, [(4, 1), (13, 1), (14, 2)]⟩),
      (24928, ⟨true, 0, [(8, 2), (13, 2), (14, 1)]⟩),
      (5728, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (34400, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (37472, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (37984, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (42272, ⟨false, 0, [(1, 2), (4, 2)]⟩),
      (38432, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (49984, ⟨false, 0, [(2, 1), (4, 2)]⟩),
      (38464, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (50232, ⟨false, 0, [(1, 2), (7, 2), (8, 1), (11, 1)]⟩),
      (41560, ⟨false, 0, [(2, 1), (7, 1), (8, 1), (11, 2)]⟩),
      (10648, ⟨false, 0, [(1, 2), (2, 1)]⟩),
      (18840, ⟨false, 0, [(1, 2), (2, 1)]⟩),
      (57624, ⟨false, 0, [(1, 2), (2, 1)]⟩),
      (42280, ⟨false, 0, [(2, 1), (4, 2), (7, 1), (11, 2)]⟩),
      (49992, ⟨false, 0, [(1, 2), (4, 2), (7, 2), (11, 1)]⟩),
      (30856, ⟨false, 0, [(1, 2), (2, 1)]⟩),
      (1904, ⟨true, 0, [(1, 2), (2, 1)]⟩),
      (50736, ⟨false, 0, [(1, 1), (7, 2), (13, 1)]⟩),
      (42576, ⟨false, 0, [(2, 2), (7, 1), (14, 2)]⟩),
      (7824, ⟨false, 0, [(1, 2), (2, 2), (8, 2), (13, 1)]⟩),
      (6624, ⟨false, 0, [(1, 2), (2, 2), (4, 1), (13, 2)]⟩),
      (3808, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (50016, ⟨false, 0, [(1, 2), (2, 1), (7, 1), (13, 2)]⟩),
      (42336, ⟨false, 0, [(1, 2), (2, 1), (7, 2), (14, 1)]⟩),
      (38496, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (26208, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (45664, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (54368, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (46624, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (54848, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
    ]
  | 1, 0 => [
      (10536, ⟨true, 0, [(8, 2), (11, 2), (13, 1)]⟩),
      (37928, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (39176, ⟨false, 0, [(1, 2), (2, 1)]⟩),
      (38408, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (42272, ⟨false, 0, [(1, 2), (4, 2)]⟩),
      (38432, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (49812, ⟨false, 0, [(1, 2), (8, 1)]⟩),
      (42280, ⟨false, 0, [(2, 1), (4, 2), (7, 1), (11, 2)]⟩),
      (39208, ⟨false, 0, [(2, 1), (4, 2), (7, 2), (13, 1)]⟩),
      (15400, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (40456, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (46624, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
    ]
  | 1, 1 => [
      (18580, ⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩),
      (24724, ⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩),
      (42248, ⟨true, 1, [(3, 1), (10, 2), (15, 2)]⟩),
      (39200, ⟨true, 1, [(5, 2), (12, 1), (15, 1)]⟩),
      (26772, ⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩),
      (5928, ⟨true, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩),
    ]
  | 1, 2 => [
      (5672, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
      (34344, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
      (37416, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
      (15488, ⟨true, 6, [(1, 1), (7, 1), (11, 2)]⟩),
      (18836, ⟨false, 8, [(0, 1), (3, 2), (5, 1), (10, 2), (12, 1)]⟩),
      (24980, ⟨false, 8, [(0, 1), (3, 2), (5, 1), (10, 2), (12, 1)]⟩),
      (43284, ⟨false, 2, [(0, 2), (5, 2), (12, 2)]⟩),
      (36392, ⟨false, 5, [(1, 2), (4, 1), (7, 1), (13, 2)]⟩),
      (38440, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
      (26152, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
      (23080, ⟨false, 3, [(1, 2), (2, 2), (4, 1), (13, 2)]⟩),
      (45608, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
      (31872, ⟨false, 14, [(3, 1), (5, 1), (15, 1)]⟩),
    ]
  | 2, 0 => [
      (2724, ⟨true, 0, [(2, 2), (7, 2), (11, 1)]⟩),
      (8856, ⟨true, 0, [(4, 1), (7, 1), (13, 2)]⟩),
      (10536, ⟨true, 0, [(8, 2), (11, 2), (13, 1)]⟩),
      (37960, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (37984, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (38464, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (2460, ⟨true, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (8628, ⟨true, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (11028, ⟨true, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (37992, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (38472, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (38496, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
    ]
  | 2, 1 => [
      (10388, ⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩),
      (10628, ⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩),
      (10640, ⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩),
      (10300, ⟨true, 1, [(3, 2), (5, 1)]⟩),
      (9100, ⟨true, 1, [(3, 2), (9, 2)]⟩),
      (2992, ⟨true, 1, [(5, 1), (9, 2)]⟩),
    ]
  | 2, 2 => [
      (2452, ⟨false, 2, [(0, 2), (3, 1), (6, 2), (10, 1)]⟩),
      (8596, ⟨false, 2, [(0, 2), (3, 1), (6, 2), (10, 1)]⟩),
      (10516, ⟨false, 2, [(0, 2), (3, 1), (6, 2), (10, 1)]⟩),
      (10644, ⟨false, 2, [(0, 2), (3, 1), (6, 2), (10, 1)]⟩),
      (9832, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
      (6760, ⟨false, 3, [(1, 2), (2, 2), (4, 1), (13, 2)]⟩),
      (5800, ⟨false, 3, [(1, 1), (4, 2), (13, 1)]⟩),
      (15552, ⟨false, 14, [(3, 1), (5, 1), (15, 1)]⟩),
    ]
  | 3, 0 => [
      (49984, ⟨false, 0, [(2, 1), (4, 2)]⟩),
      (38464, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (54848, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
    ]
  | 3, 1 => [
      (38464, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
      (23104, ⟨false, 3, [(2, 2), (7, 2)]⟩),
      (54848, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
    ]
  | 3, 2 => [
      (38464, ⟨false, 5, [(1, 2), (4, 1), (7, 1), (13, 2)]⟩),
      (26176, ⟨false, 5, [(4, 2), (7, 2)]⟩),
      (54848, ⟨false, 5, [(1, 2), (4, 1), (7, 1), (13, 2)]⟩),
    ]
  | 4, 0 => [
      (34400, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
    ]
  | 4, 1 => [
      (34400, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
      (3808, ⟨true, 1, [(0, 1), (6, 1), (10, 2)]⟩),
    ]
  | 4, 2 => [
      (34400, ⟨false, 5, [(1, 2), (4, 1), (7, 1), (13, 2)]⟩),
      (26208, ⟨true, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩),
    ]
  | 5, 0 => [
      (37472, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (38432, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
      (2454, ⟨false, 7, [(3, 1), (9, 2), (10, 2)]⟩),
      (38496, ⟨false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩),
    ]
  | 5, 1 => [
      (37472, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
      (38432, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
      (2454, ⟨false, 4, [(0, 1), (9, 2), (10, 1)]⟩),
      (38496, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
    ]
  | 5, 2 => [
      (18016, ⟨false, 5, [(4, 2), (7, 2)]⟩),
      (2454, ⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩),
      (38496, ⟨false, 6, [(2, 2), (4, 2), (7, 1), (14, 2)]⟩),
    ]
  | _, _ => []

private def cover (k : Fin 6) (m : Fin 3) : Bool :=
  let codes := (certs k m).map Prod.fst
  ((available k).sublistsLen 5 ++ (available k).sublistsLen 6).all fun l =>
    !passes k m l.toFinset || codes.contains (supportCode l.toFinset)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
-- Check the two possible cardinalities of the smaller pure colour class.
private theorem cover_true (k : Fin 6) (m : Fin 3) : cover k m = true := by
  fin_cases k <;> fin_cases m <;> decide +kernel

private def obstructionSupport (k : Fin 6) (m : Fin 3) (e : Nat × Obstruction) :
    Finset Mask :=
  if e.2.blueSide then blueSupport k m (decode e.1) else redSupport k m (decode e.1)

private theorem certs_valid (k : Fin 6) (m : Fin 3) :
    (certs k m).all (fun e => decide (ValidFor (obstructionSupport k m e) e.2)) = true := by
  fin_cases k <;> fin_cases m <;> decide +kernel

/-- Every normalized thirteen-pure layout with two empty banks and one mixed bank
fails the receiver condition or the signed exterior equations. -/
theorem not_receivable (k : Fin 6) {R : Finset Mask} {p : Mask}
    (hp : p ∈ representative k) (hsub : R ⊆ univ \ representative k)
    (hlo : 5 ≤ R.card) (hhi : R.card ≤ 6)
    (hR : ExteriorCondition (insert p R))
    (hB : ExteriorCondition (insert p ((univ \ representative k) \ R)))
    (hmR : RowSupported ((insert p R).map cubeMask.toEmbedding))
    (hmB : RowSupported ((insert p ((univ \ representative k) \ R)).map cubeMask.toEmbedding)) :
    ¬ Receivable ((representative k).erase p) (insert p R)
      (insert p ((univ \ representative k) \ R)) := by
  obtain ⟨m, rfl⟩ := index_mixed k p hp
  intro hrec
  change Receivable (emptyBanks k m) (redSupport k m R) (blueSupport k m R) at hrec
  have hr : noSingleton (supportCode (redSupport k m R)) = true :=
    bit_noSingleton (by rw [decode_supportCode]; exact hR)
  have hb : noSingleton (supportCode (blueSupport k m R)) = true :=
    bit_noSingleton (by rw [decode_supportCode]; exact hB)
  have hin : ((List.finRange 16).all fun p =>
      decide (p ∈ emptyBanks k m →
        3 ≤ (incoming (redSupport k m R) p).card ∨
        3 ≤ (incoming (blueSupport k m R) p).card)) = true := by
    apply List.all_eq_true.mpr
    intro p _
    exact decide_eq_true (hrec p)
  have hpass : passes k m R = true := by
    change (noSingleton (supportCode (redSupport k m R)) &&
      noSingleton (supportCode (blueSupport k m R)) && _) = true
    rw [hr, hb, hin]
    rfl
  let l := (available k).filter fun p => p ∈ R
  have hlist : l.toFinset = R := by
    ext p
    have hnot : p ∈ R → p ∉ representative k := fun hp => (mem_sdiff.mp (hsub hp)).2
    simpa [l, available] using hnot
  have hnodup : l.Nodup := ((List.nodup_finRange 16).filter _).filter _
  have hlen : l.length = R.card := by rw [← List.toFinset_card_of_nodup hnodup, hlist]
  have hmem : l ∈ (available k).sublistsLen 5 ++ (available k).sublistsLen 6 := by
    rw [List.mem_append, List.mem_sublistsLen, List.mem_sublistsLen]
    have hsublist : List.Sublist l (available k) := List.filter_sublist
    rcases (show l.length = 5 ∨ l.length = 6 by omega) with h | h
    · exact Or.inl ⟨hsublist, h⟩
    · exact Or.inr ⟨hsublist, h⟩
  have hcov := List.all_eq_true.mp (cover_true k m) l hmem
  change (!passes k m l.toFinset ||
    ((certs k m).map Prod.fst).contains (supportCode l.toFinset)) = true at hcov
  rw [hlist, hpass, Bool.not_true, Bool.false_or] at hcov
  obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hcov)
  apply excludes_support _ _ (of_decide_eq_true (List.all_eq_true.mp (certs_valid k m) e he))
  cases hside : e.2.blueSide
  · simpa only [obstructionSupport, hside, Bool.false_eq_true, ite_false, heq,
      decode_supportCode, redSupport] using hmR
  · simpa only [obstructionSupport, hside, ite_true, heq, decode_supportCode,
      blueSupport, pureBanks] using hmB

#print axioms not_receivable

end Q9ThirteenTwoEmpty
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
