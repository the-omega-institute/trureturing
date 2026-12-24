/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison
   mirror-E: none(waiver:kernel-checked-computation)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison.result; instance=D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison/VisibilityCertificate.witnessB_mobile
   digest: Mobile visibility is incomparable with outer and dual visibility on five-point segment disjointness graphs. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityWalkBridge
import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.GeometricSegmentIso
import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityIsoTransfer
import Mathlib.Data.List.Chain
import Batteries.Tactic.OpenPrivate

/-! The two strict directions of the mobile versus outer and dual visibility
comparisons on five-point segment disjointness graphs. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison

open VisibilityGeometry (PointIndex Vertex RPoint pointsA pointsB closedSegment)
open VisibilitySourceBridge

open private FivePointVisibility.mem_vertices FivePointVisibility.occupied_pack
  FivePointVisibility.ordered_walkA FivePointVisibility.ordered_walkB
  FivePointVisibility.comparisonA FivePointVisibility.comparisonB
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityCertificate
open private VisibilityGeometry.pointsA_injective VisibilityGeometry.pointsB_injective
  VisibilityGeometry.pointsA_no_three_collinear VisibilityGeometry.pointsB_no_three_collinear
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityGeometry
open private segment_index_A segment_index_B from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilitySourceBridge
open private segmentGraph_A_certificate segmentGraph_B_certificate
  mem_occupiedVertices occupiedVertices_surjective walk_iff mutual_iff_visible outer_iff dual_iff
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityWalkBridge

local notation "Mask" => FivePointVisibility.Mask

/-- Every pair with at least one occupied endpoint is visible in the host. -/
def Outer (G : SimpleGraph Vertex) (S : Finset Vertex) : Prop :=
  ∀ u v, u ≠ v → (u ∈ S ∨ v ∈ S) → Sees G S u v

/-- Every pair in the same occupancy class is visible in the host. -/
def Dual (G : SimpleGraph Vertex) (S : Finset Vertex) : Prop :=
  ∀ u v, u ≠ v → (u ∈ S ↔ v ∈ S) → Sees G S u v

/-- Replace an occupied vertex by a vacant neighbor of that vertex. -/
def Slide (G : SimpleGraph Vertex) (S T : Finset Vertex) : Prop :=
  ∃ u v, G.Adj u v ∧ u ∈ S ∧ v ∉ S ∧ T = insert v (S.erase u)

/-- Start at `S`, preserve mutual visibility at every slide, and visit every vertex. -/
def Mobile (G : SimpleGraph Vertex) (S : Finset Vertex) : Prop :=
  ∃ tail : List (Finset Vertex),
    (S :: tail).IsChain (Slide G) ∧
    (∀ T ∈ S :: tail, Visible G T) ∧
    (S :: tail).toFinset.biUnion id = Finset.univ

private theorem card_occupiedVertices (m : Mask) :
    (occupiedVertices m).card = FivePointVisibility.size m := by
  have h : occupiedVertices m =
      (FivePointVisibility.vertices.filter (FivePointVisibility.occupied m)).toFinset := by
    ext v
    simp [FivePointVisibility.mem_vertices]
  rw [h]
  exact List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter _)

private theorem occupiedVertices_injective : Function.Injective occupiedVertices := by
  intro m n h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let v : Vertex := ⟨i, hi⟩
  apply Bool.eq_iff_iff.mpr
  change FivePointVisibility.occupied m v = true ↔ FivePointVisibility.occupied n v = true
  rw [← mem_occupiedVertices, ← mem_occupiedVertices, h]

private theorem occupiedVertices_difference (m n : Mask) :
    occupiedVertices (m &&& ~~~n) = occupiedVertices m \ occupiedVertices n := by
  ext v
  simp [FivePointVisibility.occupied, v.isLt]

private theorem occupiedVertices_singleton (u : Vertex) :
    occupiedVertices (FivePointVisibility.singletonMask u) = {u} := by
  ext v
  rw [Finset.mem_singleton, mem_occupiedVertices]
  simpa [FivePointVisibility.pack] using FivePointVisibility.occupied_pack [u] v

private theorem slide_iff_differences {G : SimpleGraph Vertex} {S T : Finset Vertex} :
    Slide G S T ↔ ∃ u v, G.Adj u v ∧ S \ T = {u} ∧ T \ S = {v} := by
  constructor
  · rintro ⟨u, v, huv, hu, hv, rfl⟩
    refine ⟨u, v, huv, ?_, ?_⟩
    · ext w
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      grind
    · ext w
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      grind
  · rintro ⟨u, v, huv, hu, hv⟩
    have hu' : u ∈ S \ T := hu.symm ▸ Finset.mem_singleton_self u
    have hv' : v ∈ T \ S := hv.symm ▸ Finset.mem_singleton_self v
    obtain ⟨huS, huT⟩ := Finset.mem_sdiff.mp hu'
    obtain ⟨hvT, hvS⟩ := Finset.mem_sdiff.mp hv'
    refine ⟨u, v, huv, huS, hvS, Finset.ext fun w => ?_⟩
    by_cases hwu : w = u
    · subst w
      simp [huT, huv.ne]
    by_cases hwv : w = v
    · subst w
      simp [hvT]
    have hST : w ∈ S ↔ w ∈ T := by
      constructor
      · intro hwS
        by_contra hwT
        have he : w ∈ S \ T := Finset.mem_sdiff.mpr ⟨hwS, hwT⟩
        rw [hu, Finset.mem_singleton] at he
        exact hwu he
      · intro hwT
        by_contra hwS
        have he : w ∈ T \ S := Finset.mem_sdiff.mpr ⟨hwT, hwS⟩
        rw [hv, Finset.mem_singleton] at he
        exact hwv he
    simpa [hwu, hwv] using hST.symm

private theorem slide_card_eq {G : SimpleGraph Vertex} {S T : Finset Vertex}
    (h : Slide G S T) : S.card = T.card := by
  obtain ⟨u, v, _, hu, hv, rfl⟩ := h
  have hv' : v ∉ S.erase u := fun hm => hv (Finset.mem_of_mem_erase hm)
  rw [Finset.card_insert_of_notMem hv', Finset.card_erase_add_one hu]

private theorem card_eq_of_chain {G : SimpleGraph Vertex} {S : Finset Vertex}
    {tail : List (Finset Vertex)} (h : (S :: tail).IsChain (Slide G)) :
    ∀ T ∈ S :: tail, T.card = S.card := by
  induction tail generalizing S with
  | nil =>
    intro T hT
    simpa using congrArg Finset.card (List.mem_singleton.mp hT)
  | cons U tail ih =>
    rw [List.isChain_cons_cons] at h
    intro T hT
    rcases List.mem_cons.mp hT with rfl | hT
    · rfl
    · exact (ih h.2 T hT).trans (slide_card_eq h.1).symm

private theorem chain_iff_isChain {α : Type} {R : α → α → Prop} {a : α} {tail : List α} :
    FivePointVisibility.Chain R a tail ↔ (a :: tail).IsChain R := by
  induction tail generalizing a with
  | nil => exact ⟨fun _ => .singleton _, fun _ => .nil _⟩
  | cons b tail ih =>
    rw [List.isChain_cons_cons, ← ih]
    exact ⟨fun h => by cases h with | cons hab htail => exact ⟨hab, htail⟩,
      fun ⟨hab, htail⟩ => .cons hab htail⟩

private theorem cover_iff (states : List (Finset Vertex)) :
    states.toFinset.biUnion id = Finset.univ ↔ ∀ v, ∃ S ∈ states, v ∈ S := by
  simp [Finset.ext_iff]

section Transfer

open FivePointVisibility (edge occupied pack)

variable {es : List (Vertex × Vertex)} {G : SimpleGraph Vertex}
  (hEdge : ∀ u v, edge es u v = true ↔ G.Adj u v)

include hEdge

private theorem slide_iff {m n : Mask} :
    FivePointVisibility.Slide es m n ↔ Slide G (occupiedVertices m) (occupiedVertices n) := by
  rw [slide_iff_differences]
  unfold FivePointVisibility.Slide
  simp only [← hEdge, ← occupiedVertices_difference, ← occupiedVertices_singleton,
    occupiedVertices_injective.eq_iff]

private theorem mobile_iff (m : Mask) :
    FivePointVisibility.Mobile es m ↔ Mobile G (occupiedVertices m) := by
  have hmem (n : Mask) (v : Vertex) := (mem_occupiedVertices n v).symm
  constructor
  · rintro ⟨tail, hchain, hstates, hcover⟩
    refine ⟨tail.map occupiedVertices, ?_, ?_, (cover_iff _).mpr ?_⟩
    · exact List.isChain_cons_map_of_isChain_cons occupiedVertices
        (fun _ _ => (slide_iff hEdge).mp) (chain_iff_isChain.mp hchain)
    · intro T hT
      change T ∈ (m :: tail).map occupiedVertices at hT
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hT
      exact (mutual_iff_visible hEdge (hmem n)).mp (hstates n hn).2
    · intro v
      obtain ⟨n, hn, hv⟩ := hcover v
      exact ⟨occupiedVertices n, List.mem_map_of_mem hn, (hmem n v).mp hv⟩
  · rintro ⟨tail, hchain, hvisible, hcovered⟩
    let encode (T : Finset Vertex) := pack T.toList
    have hencode (T : Finset Vertex) : occupiedVertices (encode T) = T := by
      ext v
      simp [encode, FivePointVisibility.occupied_pack]
    have hstart : encode (occupiedVertices m) = m :=
      occupiedVertices_injective (hencode (occupiedVertices m))
    have hchain' := List.isChain_cons_map_of_isChain_cons encode
      (fun T U h => (slide_iff hEdge).mpr (by simpa only [hencode] using h)) hchain
    rw [hstart] at hchain'
    refine ⟨tail.map encode, chain_iff_isChain.mpr hchain', ?_, ?_⟩
    · intro n hn
      rw [← hstart] at hn
      change n ∈ (occupiedVertices m :: tail).map encode at hn
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hn
      refine ⟨?_, (mutual_iff_visible hEdge (hmem (encode T))).mpr ?_⟩
      · rw [← card_occupiedVertices, ← card_occupiedVertices, hencode]
        exact card_eq_of_chain hchain T hT
      · rw [hencode]
        exact hvisible T hT
    · intro v
      obtain ⟨T, hT, hv⟩ := (cover_iff _).mp hcovered v
      refine ⟨encode T, ?_, (hmem (encode T) v).mpr ?_⟩
      · rw [← hstart]
        exact List.mem_map_of_mem hT
      · simpa only [hencode] using hv

private theorem connected_of_ordered_walks
    (h : ∀ u v, u < v → ∃ n l, FivePointVisibility.Walk es u v n l) :
    G.Connected := by
  refine ⟨fun u v => ?_⟩
  rcases lt_trichotomy u v with huv | rfl | hvu
  · obtain ⟨_, _, hw⟩ := h u v huv
    obtain ⟨p, _, _⟩ := (walk_iff hEdge).mp hw
    exact ⟨p⟩
  · exact ⟨.nil⟩
  · obtain ⟨_, _, hw⟩ := h v u hvu
    obtain ⟨p, _, _⟩ := (walk_iff hEdge).mp hw
    exact ⟨p.reverse⟩

end Transfer

/-- Two five-point configurations in general position witness both strict
directions. A static witness of size five beats every mobile set in the
first graph, and a mobile witness of size four beats every outer or dual
set in the second graph. -/
private theorem indexedResult :
    ∃ A B : PointIndex → RPoint,
      (∀ p, p = A ∨ p = B →
        Function.Injective p ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          ¬ Collinear ℝ ({p i, p j, p k} : Set RPoint)) ∧
        Function.Injective (closedSegment p) ∧
        Set.range (closedSegment p) = geometricSegments p ∧
        (segmentGraph p).Connected) ∧
      (∃ S : Finset Vertex, S.card = 5 ∧ Outer (segmentGraph A) S ∧
        Dual (segmentGraph A) S ∧
        ∀ T : Finset Vertex, Mobile (segmentGraph A) T → T.card < S.card) ∧
      (∃ S : Finset Vertex, S.card = 4 ∧ Mobile (segmentGraph B) S ∧
        (∀ T : Finset Vertex, Outer (segmentGraph B) T → T.card < S.card) ∧
        (∀ T : Finset Vertex, Dual (segmentGraph B) T → T.card < S.card)) := by
  have hA (u v : Vertex) :
      FivePointVisibility.edge FivePointVisibility.edgesA u v = true ↔
        (segmentGraph pointsA).Adj u v := by rw [segmentGraph_A_certificate]; rfl
  have hB (u v : Vertex) :
      FivePointVisibility.edge FivePointVisibility.edgesB u v = true ↔
        (segmentGraph pointsB).Adj u v := by rw [segmentGraph_B_certificate]; rfl
  have hmem (m : Mask) (v : Vertex) := (mem_occupiedVertices m v).symm
  refine ⟨pointsA, pointsB, ?_, ?_, ?_⟩
  · rintro p (rfl | rfl)
    · exact ⟨VisibilityGeometry.pointsA_injective, VisibilityGeometry.pointsA_no_three_collinear,
        segment_index_A.1, segment_index_A.2,
        connected_of_ordered_walks hA FivePointVisibility.ordered_walkA⟩
    · exact ⟨VisibilityGeometry.pointsB_injective, VisibilityGeometry.pointsB_no_three_collinear,
        segment_index_B.1, segment_index_B.2,
        connected_of_ordered_walks hB FivePointVisibility.ordered_walkB⟩
  · obtain ⟨m, hm, ho, hd, hlt⟩ := FivePointVisibility.comparisonA
    refine ⟨occupiedVertices m, (card_occupiedVertices m).trans hm,
      (outer_iff hA (hmem m)).mp ho, (dual_iff hA (hmem m)).mp hd, ?_⟩
    intro T hT
    obtain ⟨n, rfl⟩ := occupiedVertices_surjective T
    simpa only [card_occupiedVertices] using hlt n ((mobile_iff hA n).mpr hT)
  · obtain ⟨m, hm, hmob, ho, hd⟩ := FivePointVisibility.comparisonB
    refine ⟨occupiedVertices m, (card_occupiedVertices m).trans hm, (mobile_iff hB m).mp hmob,
      ?_, ?_⟩
    · intro T hT
      obtain ⟨n, rfl⟩ := occupiedVertices_surjective T
      simpa only [card_occupiedVertices] using ho n ((outer_iff hB (hmem n)).mpr hT)
    · intro T hT
      obtain ⟨n, rfl⟩ := occupiedVertices_surjective T
      simpa only [card_occupiedVertices] using hd n ((dual_iff hB (hmem n)).mpr hT)

open VisibilityIsoTransfer (mapSet)
open private VisibilityIsoTransfer.card_mapSet VisibilityIsoTransfer.forall_card_lt_map
  VisibilityIsoTransfer.cover_iff VisibilityIsoTransfer.outer_iff
  VisibilityIsoTransfer.dual_iff VisibilityIsoTransfer.mobile_iff
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityIsoTransfer
open scoped Classical

private theorem indexedMobile_iff (G : SimpleGraph Vertex) (S : Finset Vertex) :
    Mobile G S ↔ VisibilityIsoTransfer.Mobile G S := by
  unfold Mobile VisibilityIsoTransfer.Mobile
  apply exists_congr
  intro tail
  rw [VisibilityIsoTransfer.cover_iff]
  rfl

/-- Both strict comparisons hold on graphs whose vertices are the actual closed
segments of the corresponding five-point configuration. -/
theorem result :
    ∃ A B : PointIndex → RPoint,
      (∀ p, p = A ∨ p = B →
        Function.Injective p ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          ¬ Collinear ℝ ({p i, p j, p k} : Set RPoint)) ∧
        (geometricSegmentGraph p).Connected) ∧
      (∃ S : Finset (VisibilitySourceBridge.GeometricSegment A), S.card = 5 ∧
        VisibilityIsoTransfer.Outer (geometricSegmentGraph A) S ∧
        VisibilityIsoTransfer.Dual (geometricSegmentGraph A) S ∧
        ∀ T : Finset (VisibilitySourceBridge.GeometricSegment A),
          VisibilityIsoTransfer.Mobile (geometricSegmentGraph A) T → T.card < S.card) ∧
      (∃ S : Finset (VisibilitySourceBridge.GeometricSegment B), S.card = 4 ∧
        VisibilityIsoTransfer.Mobile (geometricSegmentGraph B) S ∧
        (∀ T : Finset (VisibilitySourceBridge.GeometricSegment B),
          VisibilityIsoTransfer.Outer (geometricSegmentGraph B) T → T.card < S.card) ∧
        (∀ T : Finset (VisibilitySourceBridge.GeometricSegment B),
          VisibilityIsoTransfer.Dual (geometricSegmentGraph B) T → T.card < S.card)) := by
  obtain ⟨A, B, hgeometry, hstatic, hmobile⟩ := indexedResult
  have iso (p : PointIndex → RPoint) (hp : p = A ∨ p = B) :
      segmentGraph p ≃g geometricSegmentGraph p :=
    VisibilitySourceBridge.geometricSegmentIso p (hgeometry p hp).2.2.1
      (hgeometry p hp).2.2.2.1
  let eA := iso A (.inl rfl)
  let eB := iso B (.inr rfl)
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hinj, hcol, _, _, hconn⟩ := hgeometry p hp
    exact ⟨hinj, hcol, (iso p hp).connected_iff.mp hconn⟩
  · obtain ⟨S, hcard, houter, hdual, hbound⟩ := hstatic
    refine ⟨mapSet eA S, (VisibilityIsoTransfer.card_mapSet eA S).trans hcard,
      (VisibilityIsoTransfer.outer_iff eA S).mpr houter,
      (VisibilityIsoTransfer.dual_iff eA S).mpr hdual, ?_⟩
    exact (VisibilityIsoTransfer.forall_card_lt_map eA (fun T =>
      (VisibilityIsoTransfer.mobile_iff eA T).trans (indexedMobile_iff _ T).symm) S).mpr hbound
  · obtain ⟨S, hcard, hmob, houter, hdual⟩ := hmobile
    exact ⟨mapSet eB S, (VisibilityIsoTransfer.card_mapSet eB S).trans hcard,
      (VisibilityIsoTransfer.mobile_iff eB S).mpr ((indexedMobile_iff _ S).mp hmob),
      (VisibilityIsoTransfer.forall_card_lt_map eB (VisibilityIsoTransfer.outer_iff eB) S).mpr houter,
      (VisibilityIsoTransfer.forall_card_lt_map eB (VisibilityIsoTransfer.dual_iff eB) S).mpr hdual⟩

end D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison
