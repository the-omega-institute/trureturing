/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenThreeEmpty
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-pure-three-empty-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed Huang rows obstruct the seven receivable three-empty colourings. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedMaskOrbits
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureIncidenceRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.FourteenPureOrbitTable.Types
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FifteenPureOrbitCover

/-! For thirteen pure fibres and three empty chosen fibres, the global count
requires all three empty fibres to receive opposite vertices. The transverse
cube action reduces the empty masks to six triples. Exterior Huang rows then
exclude the layouts with two nonempty colours. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ThirteenThreeEmpty

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9FourteenPureOrbitData (Obstruction)
open Q9FourteenPureIncidenceRows (incoming)
open Q9FifteenPureOrbitCover (ExteriorCondition)
open Q9ModThreeRowCovariance (RowSupported not_rowSupported_of_row_certificate)
open Q9IsotropicHuang (flipSign)
open Q9ThreeMixedMaskOrbits (representative)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private decode supportCode decode_supportCode from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureOrbitCover
open private noSingleton bit_noSingleton from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FifteenPureOrbitCover

def Receivable (E R B : Finset Mask) : Prop :=
  ∀ p ∈ E, 3 ≤ (incoming R p).card ∨ 3 ≤ (incoming B p).card

private def pureBanks (k : Fin 6) : Finset Mask := univ \ representative k

private def passes (k : Fin 6) (r : Finset Mask) : Bool :=
  let b := (pureBanks k) \ r
  noSingleton (supportCode r) && noSingleton (supportCode b) &&
    ((List.finRange 16).all fun p =>
      decide (p ∈ representative k → 3 ≤ (incoming r p).card ∨ 3 ≤ (incoming b p).card))

private def certs (k : Fin 6) : List (Nat × Obstruction) :=
  match k.val with
  | 0 => [
    ]
  | 1 => [
      (18836, ⟨false, 2, [(0, 2), (3, 1), (6, 2), (10, 1)]⟩),
      (24980, ⟨false, 2, [(0, 2), (3, 1), (6, 2), (10, 1)]⟩),
      (38440, ⟨false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩),
    ]
  | 2 => [
      (828, ⟨true, 15, [(2, 1), (4, 1), (14, 1)]⟩),
      (10644, ⟨false, 2, [(0, 2), (3, 1), (6, 2), (10, 1)]⟩),
    ]
  | 3 => [
    ]
  | 4 => [
    ]
  | 5 => [
      (2454, ⟨false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩),
      (38496, ⟨false, 5, [(1, 2), (4, 1), (7, 1), (13, 2)]⟩),
    ]
  | _ => []

private def available (k : Fin 6) : List Mask :=
  (List.finRange 16).filter fun p => p ∉ representative k

private def cover (k : Fin 6) : Bool :=
  let codes := (certs k).map Prod.fst
  ((available k).sublistsLen 6).all fun l =>
    !passes k l.toFinset || codes.contains (supportCode l.toFinset)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
-- Exhaust the six-subsets of the complement of each empty triple.
private theorem cover_true (k : Fin 6) : cover k = true := by
  fin_cases k <;> decide +kernel

private def side (k : Fin 6) (e : Nat × Obstruction) : Finset Mask :=
  if e.2.blueSide then pureBanks k \ decode e.1 else decode e.1

private def rows (c : Obstruction) : Finset Mask := (c.rows.map Prod.fst).toFinset

private def weight (c : Obstruction) (p : Mask) : ZMod 3 :=
  (c.rows.lookup p).getD 0

private def Valid (k : Fin 6) (e : Nat × Obstruction) : Prop :=
  e.2.target ∈ side k e ∧ Disjoint (rows e.2) (side k e) ∧
    ∀ r ∈ side k e, (∑ p ∈ rows e.2, ∑ i : Fin 4, if maskFlip p i = r then
      weight e.2 p * (flipSign i (cubeMask p) : ZMod 3) else 0) =
      if r = e.2.target then 1 else 0

private instance (k : Fin 6) (e : Nat × Obstruction) : Decidable (Valid k e) := by
  unfold Valid
  infer_instance

private theorem certs_valid (k : Fin 6) : (certs k).all (fun e => decide (Valid k e)) = true := by
  fin_cases k <;> decide +kernel

private theorem excludes (k : Fin 6) (e : Nat × Obstruction) (h : Valid k e) :
    ¬ RowSupported ((side k e).map cubeMask.toEmbedding) := by
  classical
  refine not_rowSupported_of_row_certificate
    (T := (rows e.2).map cubeMask.toEmbedding)
    (q := cubeMask e.2.target) (mem_map.mpr ⟨_, h.1, rfl⟩) ?_
    (fun p => weight e.2 (cubeMask.symm p)) ?_
  · rw [disjoint_left]
    intro r ht hs
    exact disjoint_left.mp h.2.1 (mem_map_equiv.mp ht) (mem_map_equiv.mp hs)
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hr
    simpa [sum_map, ← decode_flip, Equiv.apply_eq_iff_eq] using h.2.2 q hq

/-- A normalized layout with three empty banks and thirteen pure banks has
an empty bank that cannot receive either colour, provided both colours satisfy
the signed exterior equations and occupy at least six chosen banks. -/
theorem not_receivable (k : Fin 6) {R : Finset Mask}
    (hsub : R ⊆ univ \ representative k) (hcard : R.card = 6)
    (hR : ExteriorCondition R) (hB : ExteriorCondition ((univ \ representative k) \ R))
    (hmR : RowSupported (R.map cubeMask.toEmbedding))
    (hmB : RowSupported (((univ \ representative k) \ R).map cubeMask.toEmbedding)) :
    ¬ Receivable (representative k) R ((univ \ representative k) \ R) := by
  intro hreceive
  let z := supportCode R
  have hz : decode z = R := decode_supportCode R
  have hblue : decode (supportCode (pureBanks k \ R)) = pureBanks k \ R := decode_supportCode _
  have hr : noSingleton z = true := bit_noSingleton (hz.symm ▸ hR)
  have hb : noSingleton (supportCode (pureBanks k \ R)) = true :=
    bit_noSingleton (hblue.symm ▸ hB)
  have hin : ((List.finRange 16).all fun p =>
      decide (p ∈ representative k →
        3 ≤ (incoming R p).card ∨ 3 ≤ (incoming (pureBanks k \ R) p).card)) = true := by
    apply List.all_eq_true.mpr
    intro p _
    exact decide_eq_true (hreceive p)
  have hpass : passes k R = true := by
    change (noSingleton z && noSingleton (supportCode (pureBanks k \ R)) && _) = true
    rw [hr, hb, hin]
    rfl
  let l := (available k).filter fun p => p ∈ R
  have hlist : l.toFinset = R := by
    ext p
    have hnot : p ∈ R → p ∉ representative k := fun hp => (mem_sdiff.mp (hsub hp)).2
    simpa [l, available] using hnot
  have hnodup : l.Nodup := ((List.nodup_finRange 16).filter _).filter _
  have hlen : l.length = 6 := by rw [← List.toFinset_card_of_nodup hnodup, hlist, hcard]
  have hmem : l ∈ (available k).sublistsLen 6 := List.mem_sublistsLen.mpr
    ⟨List.filter_sublist, hlen⟩
  have hcov := List.all_eq_true.mp (cover_true k) l hmem
  change (!passes k l.toFinset || ((certs k).map Prod.fst).contains (supportCode l.toFinset)) =
    true at hcov
  rw [hlist, hpass, Bool.not_true, Bool.false_or] at hcov
  have hm := List.contains_iff_mem.mp hcov
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
  have hc := excludes k e (of_decide_eq_true (List.all_eq_true.mp (certs_valid k) e he))
  apply hc
  cases hside : e.2.blueSide
  · simpa only [side, hside, Bool.false_eq_true, ite_false, heq, decode_supportCode] using hmR
  · simpa only [side, hside, ite_true, heq, decode_supportCode, pureBanks] using hmB

#print axioms not_receivable

end Q9ThirteenThreeEmpty
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
