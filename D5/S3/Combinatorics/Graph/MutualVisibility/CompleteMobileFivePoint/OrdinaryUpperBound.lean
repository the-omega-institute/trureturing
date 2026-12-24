/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/OrdinaryUpperBound
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint.result; instance=D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/OrdinaryUpperBound.componentsB_valid
   digest: Kernel-checked ordinary mobility upper bound on the three representative graphs. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.RepresentativeEdges
import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison
import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityCertificate
import Batteries.Tactic.OpenPrivate

/-! Finite upper bound for ordinary and complete mobility on the three
five-point representative graphs. -/

set_option autoImplicit false

namespace CompleteMobileUpper

open CompleteMobileFivePoint (edgesC)

open FivePointVisibility
open private mem_vertices no_large_mobileA Distances Internals table
  lowerCheck lowerB allPairs rowCheck rowsB rowsB_spec mutual_spec
  checkVisibility checkBlock checkMasks_spec allBlocks blockZero blockSucc
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityCertificate

private def distC : Distances := table #[
  #[0, 2, 2, 2, 2, 3, 2, 1, 1, 1],
  #[2, 0, 3, 3, 2, 4, 4, 3, 3, 1],
  #[2, 3, 0, 2, 1, 3, 1, 2, 1, 2],
  #[2, 3, 2, 0, 1, 1, 2, 1, 3, 2],
  #[2, 2, 1, 1, 0, 2, 2, 2, 2, 1],
  #[3, 4, 3, 1, 2, 0, 3, 2, 4, 3],
  #[2, 4, 1, 2, 2, 3, 0, 1, 2, 3],
  #[1, 3, 2, 1, 2, 2, 1, 0, 2, 2],
  #[1, 3, 1, 3, 2, 4, 2, 2, 0, 2],
  #[1, 1, 2, 2, 1, 3, 3, 2, 2, 0]
]

private def rowsC : Internals := table #[
  #[[], [512], [256], [128], [512], [136], [128], [0], [0], [0]],
  #[[], [], [528], [528], [512], [536], [641, 532], [513], [513], [0]],
  #[[], [], [], [16], [0], [24], [0], [64], [0], [16]],
  #[[], [], [], [], [0], [0], [128], [0], [20, 129], [16]],
  #[[], [], [], [], [], [8], [4], [8], [4], [0]],
  #[[], [], [], [], [], [], [136], [8], [28, 137], [24]],
  #[[], [], [], [], [], [], [], [0], [4], [20, 129]],
  #[[], [], [], [], [], [], [], [], [1], [1]],
  #[[], [], [], [], [], [], [], [], [], [1]],
  #[[], [], [], [], [], [], [], [], [], []]
]

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem lowerC : lowerCheck edgesC distC = true := by decide
private theorem rowsC_spec : allPairs (rowCheck edgesC distC rowsC) = true := by decide

private abbrev Component := List Mask × V

/-- Slide-closed groups of large mutual masks, each paired with an absent vertex. -/
private def componentsB : List Component :=
  [([55, 182], 3), ([151, 181], 3), ([167], 3), ([179], 2),
   ([331, 339], 2), ([557, 617], 1), ([654, 906], 0), ([496, 992], 0)]

private def masks (components : List Component) : List Mask :=
  components.flatMap Prod.fst

/-- Compare the supplied list with all mutual masks of size five or greater. -/
private def checkLarge (rows : Internals) (large : List Mask) (m : Mask) : Bool :=
  (decide (5 ≤ size m) && checkVisibility (· && ·) rows m) == large.contains m

private theorem mem_large_iff {es : List (V × V)} {d : Distances} {rows : Internals}
    {large : List Mask}
    (hd : lowerCheck es d = true) (hr : allPairs (rowCheck es d rows) = true)
    (h : ∀ i, checkBlock (checkLarge rows large) i = true) (m : Mask) :
    m ∈ large ↔ 5 ≤ size m ∧ Mutual es m := by
  have hc := checkMasks_spec h m
  simp only [checkLarge, beq_iff_eq] at hc
  rw [← List.contains_iff_mem, ← hc, Bool.and_eq_true, decide_eq_true_eq,
    mutual_spec hd hr m]

private theorem checkLargeB_0 : checkBlock (checkLarge rowsB (masks componentsB)) 0 = true := by decide
private theorem checkLargeB_1 : checkBlock (checkLarge rowsB (masks componentsB)) 1 = true := by decide
private theorem checkLargeB_2 : checkBlock (checkLarge rowsB (masks componentsB)) 2 = true := by decide
private theorem checkLargeB_3 : checkBlock (checkLarge rowsB (masks componentsB)) 3 = true := by decide
private theorem checkLargeB_4 : checkBlock (checkLarge rowsB (masks componentsB)) 4 = true := by decide
private theorem checkLargeB_5 : checkBlock (checkLarge rowsB (masks componentsB)) 5 = true := by decide
private theorem checkLargeB_6 : checkBlock (checkLarge rowsB (masks componentsB)) 6 = true := by decide
private theorem checkLargeB_7 : checkBlock (checkLarge rowsB (masks componentsB)) 7 = true := by decide

private theorem checkLargeB_valid : ∀ i, checkBlock (checkLarge rowsB (masks componentsB)) i = true := by
  apply allBlocks
  refine blockSucc _ ?_ checkLargeB_7
  refine blockSucc _ ?_ checkLargeB_6
  refine blockSucc _ ?_ checkLargeB_5
  refine blockSucc _ ?_ checkLargeB_4
  refine blockSucc _ ?_ checkLargeB_3
  refine blockSucc _ ?_ checkLargeB_2
  refine blockSucc _ ?_ checkLargeB_1
  refine blockSucc _ ?_ checkLargeB_0
  exact blockZero _

private theorem checkLargeC_0 : checkBlock (checkLarge rowsC []) 0 = true := by decide
private theorem checkLargeC_1 : checkBlock (checkLarge rowsC []) 1 = true := by decide
private theorem checkLargeC_2 : checkBlock (checkLarge rowsC []) 2 = true := by decide
private theorem checkLargeC_3 : checkBlock (checkLarge rowsC []) 3 = true := by decide
private theorem checkLargeC_4 : checkBlock (checkLarge rowsC []) 4 = true := by decide
private theorem checkLargeC_5 : checkBlock (checkLarge rowsC []) 5 = true := by decide
private theorem checkLargeC_6 : checkBlock (checkLarge rowsC []) 6 = true := by decide
private theorem checkLargeC_7 : checkBlock (checkLarge rowsC []) 7 = true := by decide

private theorem checkLargeC_valid : ∀ i, checkBlock (checkLarge rowsC []) i = true := by
  apply allBlocks
  refine blockSucc _ ?_ checkLargeC_7
  refine blockSucc _ ?_ checkLargeC_6
  refine blockSucc _ ?_ checkLargeC_5
  refine blockSucc _ ?_ checkLargeC_4
  refine blockSucc _ ?_ checkLargeC_3
  refine blockSucc _ ?_ checkLargeC_2
  refine blockSucc _ ?_ checkLargeC_1
  refine blockSucc _ ?_ checkLargeC_0
  exact blockZero _

private def checkSlide (es : List (V × V)) (m n : Mask) : Bool :=
  let removed := m &&& ~~~n
  let added := n &&& ~~~m
  vertices.any fun u =>
    removed == singletonMask u &&
      vertices.any fun v => added == singletonMask v && edge es u v

private theorem checkSlide_of_slide {es : List (V × V)} {m n : Mask}
    (h : Slide es m n) : checkSlide es m n = true := by
  obtain ⟨u, v, huv, hu, hv⟩ := h
  unfold checkSlide
  exact List.any_eq_true.mpr ⟨u, mem_vertices u, Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr hu, List.any_eq_true.mpr
      ⟨v, mem_vertices v, Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hv, huv⟩⟩⟩⟩

private def checkComponent (es : List (V × V)) (large : List Mask) (c : Component) : Bool :=
  c.1.all fun m =>
    (size m == 5) && !occupied m c.2 &&
      large.all fun n => !checkSlide es m n || c.1.contains n

theorem componentsB_valid :
    componentsB.all (checkComponent edgesB (masks componentsB)) = true := by decide

private theorem component_facts {es : List (V × V)} {large : List Mask}
    {c : Component} {m : Mask} (hc : checkComponent es large c = true) (hm : m ∈ c.1) :
    size m = 5 ∧ occupied m c.2 = false ∧
      ∀ n ∈ large, Slide es m n → n ∈ c.1 := by
  have h := List.all_eq_true.mp hc m hm
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  intro n hn hs
  have hstep := List.all_eq_true.mp h.2 n hn
  simpa [checkSlide_of_slide hs, List.contains_iff_mem] using hstep

/-- A chain whose states satisfy `P` stays in a set closed under steps into `P`. -/
private theorem chain_invariant {α : Type} {R : α → α → Prop} {P Q : α → Prop}
    {m : α} {tail : List α} (hchain : Chain R m tail)
    (hstates : ∀ t ∈ m :: tail, P t) (hstart : Q m)
    (hstep : ∀ a b, Q a → P b → R a b → Q b) :
    ∀ t ∈ m :: tail, Q t := by
  induction hchain with
  | nil a =>
    intro t ht
    have he : t = a := List.mem_singleton.mp ht
    exact he.symm ▸ hstart
  | @cons a b ts hab _ ih =>
    have hrest : ∀ t ∈ b :: ts, P t :=
      fun t ht => hstates t (List.mem_cons_of_mem _ ht)
    have hb := hstep a b hstart (hrest b (List.mem_cons_self ..)) hab
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hstart
    · exact ih hrest hb t ht

private theorem no_large_mobile_of_components {es : List (V × V)}
    {components : List Component}
    (hlarge : ∀ m, 5 ≤ size m → Mutual es m → m ∈ masks components)
    (hcheck : components.all (checkComponent es (masks components)) = true)
    {m : Mask} (hs : 5 ≤ size m) (hm : Mobile es m) : False := by
  obtain ⟨tail, hchain, hstates, hcover⟩ := hm
  have hlisted (t : Mask) (ht : t ∈ m :: tail) : t ∈ masks components := by
    obtain ⟨hsize, hmutual⟩ := hstates t ht
    exact hlarge t (hsize ▸ hs) hmutual
  have hstart := hlisted m (List.mem_cons_self ..)
  unfold masks at hstart
  obtain ⟨c, hc, hmc⟩ := List.mem_flatMap.mp hstart
  have hvalid := List.all_eq_true.mp hcheck c hc
  have hstay : ∀ t ∈ m :: tail, t ∈ c.1 :=
    chain_invariant hchain hlisted hmc
      (fun a b ha hb hab => (component_facts hvalid ha).2.2 b hb hab)
  obtain ⟨t, ht, hocc⟩ := hcover c.2
  rw [(component_facts hvalid (hstay t ht)).2.1] at hocc
  contradiction

private theorem no_large_mobile_B {m : Mask} (hs : 5 ≤ size m) (hm : Mobile edgesB m) : False :=
  no_large_mobile_of_components
    (fun t ht hvis => (mem_large_iff lowerB rowsB_spec checkLargeB_valid t).mpr ⟨ht, hvis⟩)
    componentsB_valid hs hm

private theorem no_large_mobile_C {m : Mask} (hs : 5 ≤ size m) (hm : Mobile edgesC m) : False := by
  obtain ⟨tail, _, hstates, _⟩ := hm
  have h := (mem_large_iff (large := []) lowerC rowsC_spec checkLargeC_valid m).mpr
    ⟨hs, (hstates m (List.mem_cons_self ..)).2⟩
  exact List.not_mem_nil h

/-- The finite upper bound on the three disjointness graphs. -/
private theorem size_le_four {es : List (V × V)}
    (hrep : es = edgesA ∨ es = edgesB ∨ es = edgesC) {m : Mask}
    (hm : Mobile es m) : size m ≤ 4 := by
  by_contra! hs
  have hlarge : 5 ≤ size m := by omega
  rcases hrep with rfl | rfl | rfl
  · exact no_large_mobileA m hlarge hm
  · exact no_large_mobile_B hlarge hm
  · exact no_large_mobile_C hlarge hm


open FivePointVisibility (V)
open VisibilitySourceBridge (certificateGraph occupiedVertices)
open SimpleGraph

local notation "GraphMobile" => D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.Mobile

open private mobile_iff card_occupiedVertices cover_iff
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison
open private occupiedVertices_surjective
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityWalkBridge

/-- Read the finite certificate as a bound on the occupied sets of a simple graph. -/
private theorem card_le_four {es : List (V × V)}
    (hrep : es = FivePointVisibility.edgesA ∨ es = FivePointVisibility.edgesB ∨ es = edgesC)
    {S : Finset V} (hm : VisibilityIsoTransfer.Mobile (certificateGraph es) S) :
    S.card ≤ 4 := by
  obtain ⟨m, rfl⟩ := occupiedVertices_surjective S
  obtain ⟨tail, hchain, hvis, hcover⟩ := hm
  have hm' : GraphMobile (certificateGraph es) (occupiedVertices m) :=
    ⟨tail, hchain, hvis, (cover_iff _).mpr hcover⟩
  have hmask :=
    (mobile_iff (es := es) (G := certificateGraph es) (fun _ _ => Iff.rfl) m).mpr hm'
  rw [card_occupiedVertices]
  exact size_le_four hrep hmask

section Iso

variable {W : Type*} [DecidableEq W]

open private mobile_map card_mapSet
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityIsoTransfer

/-- Apply the bound to a host with a graph isomorphism to any representative. -/
theorem card_le_four_of_iso {G : SimpleGraph W} {es : List (V × V)}
    (hrep : es = FivePointVisibility.edgesA ∨ es = FivePointVisibility.edgesB ∨ es = edgesC)
    (e : G ≃g certificateGraph es) {S : Finset W}
    (hm : VisibilityIsoTransfer.Mobile G S) : S.card ≤ 4 := by
  simpa only [card_mapSet] using card_le_four hrep (mobile_map e hm)

end Iso
end CompleteMobileUpper
