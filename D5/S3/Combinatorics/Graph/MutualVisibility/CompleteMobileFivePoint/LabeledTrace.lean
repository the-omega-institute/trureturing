/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/LabeledTrace
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: none
   digest: Labeled covering traces, transport, and projection to ordinary mobility. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityIsoTransfer
import Batteries.Tactic.OpenPrivate

/-! Labeled complete mobility and its invariance under graph isomorphism. -/

set_option autoImplicit false

namespace CompleteMobileTransport

open SimpleGraph

open private dist_eq
  from D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityIsoTransfer

section Transport

variable {L V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Exactly one label slides along an edge into a vertex vacant before the move. -/
def LegalMove (G : SimpleGraph V) (s t : L → V) : Prop :=
  ∃ i : L, G.Adj (s i) (t i) ∧
    (∀ j : L, s j ≠ t i) ∧
    (∀ j : L, j ≠ i → s j = t j)

/-- Each pair of labels has an ambient geodesic avoiding every other label. -/
def LabelVisible (G : SimpleGraph V) (s : L → V) : Prop :=
  ∀ i j : L, i ≠ j →
    ∃ p : G.Walk (s i) (s j), p.length = G.dist (s i) (s j) ∧
      ∀ k : L, k ≠ i → k ≠ j → s k ∉ p.support

/-- A trace includes its launch and takes each label to every host vertex. -/
structure FullyCoveringTrace (G : SimpleGraph V) (launch : L → V)
    (trace : List (L → V)) : Prop where
  start : trace.head? = some launch
  moves : (launch :: trace.tail).IsChain (LegalMove G)
  distinct : ∀ s ∈ trace, Function.Injective s
  visible : ∀ s ∈ trace, LabelVisible G s
  coverage : ∀ (i : L) (v : V), ∃ s ∈ trace, s i = v

theorem FullyCoveringTrace.eq_cons {launch : L → V} {trace : List (L → V)}
    (h : FullyCoveringTrace G launch trace) : ∃ tail, trace = launch :: tail := by
  have hs := h.start
  cases trace with
  | nil => simp at hs
  | cons first tail =>
    change some first = some launch at hs
    exact ⟨tail, congrArg (fun s => s :: tail) (Option.some.inj hs)⟩

/-- Relabel the vertices while keeping the robot labels fixed. -/
def mapConfig (e : G ≃g H) (s : L → V) : L → W :=
  fun i => e (s i)

private theorem legalMove_map (e : G ≃g H) {s t : L → V} (h : LegalMove G s t) :
    LegalMove H (mapConfig e s) (mapConfig e t) := by
  obtain ⟨i, hadj, hvacant, hstay⟩ := h
  exact ⟨i, e.map_adj_iff.mpr hadj,
    fun j heq => hvacant j (e.injective heq),
    fun j hji => congrArg (fun v => e v) (hstay j hji)⟩

private theorem labelVisible_map (e : G ≃g H) {s : L → V} (h : LabelVisible G s) :
    LabelVisible H (mapConfig e s) := by
  intro i j hij
  obtain ⟨p, hlength, hclear⟩ := h i j hij
  refine ⟨p.map e.toHom, ?_, ?_⟩
  · change (p.map e.toHom).length = H.dist (e (s i)) (e (s j))
    rw [Walk.length_map, dist_eq, hlength]
  · intro k hki hkj hmem
    change e.toHom (s k) ∈ (p.map e.toHom).support at hmem
    rw [Walk.support_map] at hmem
    obtain ⟨v, hv, hveq⟩ := List.mem_map.mp hmem
    have heq : v = s k := e.injective hveq
    exact hclear k hki hkj (heq ▸ hv)

theorem fullyCoveringTrace_map (e : G ≃g H) {launch : L → V}
    {trace : List (L → V)} (h : FullyCoveringTrace G launch trace) :
    FullyCoveringTrace H (mapConfig e launch) (trace.map (mapConfig e)) := by
  obtain ⟨tail, rfl⟩ := h.eq_cons
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · exact List.isChain_cons_map_of_isChain_cons (mapConfig e)
      (fun _ _ => legalMove_map e) h.moves
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact e.injective.comp (h.distinct s hs)
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact labelVisible_map e (h.visible s hs)
  · intro i w
    obtain ⟨s, hs, hpos⟩ := h.coverage i (e.symm w)
    refine ⟨mapConfig e s, List.mem_map_of_mem hs, ?_⟩
    change e (s i) = w
    rw [hpos]
    exact e.right_inv w

/-- Existence for a specified label type and host. -/
def HasFullyCoveringTrace (L : Type*) (G : SimpleGraph V) : Prop :=
  ∃ (launch : L → V) (trace : List (L → V)), FullyCoveringTrace G launch trace

end Transport

section Projection

/-- The occupied vertices of a finite labeled configuration. -/
def occupiedBy {V : Type*} [DecidableEq V] {k : Nat} (s : Fin k → V) : Finset V :=
  Finset.univ.image s

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Nat}

private theorem mem_occupiedBy {s : Fin k → V} {v : V} :
    v ∈ occupiedBy s ↔ ∃ i, s i = v := by
  simp [occupiedBy, Finset.mem_image]

private theorem slide_occupiedBy {s t : Fin k → V} (hs : Function.Injective s)
    (h : LegalMove G s t) : VisibilityIsoTransfer.Slide G (occupiedBy s) (occupiedBy t) := by
  obtain ⟨i, hadj, hvacant, hstay⟩ := h
  refine ⟨s i, t i, hadj, mem_occupiedBy.mpr ⟨i, rfl⟩, ?_, ?_⟩
  · intro hm
    obtain ⟨j, hj⟩ := mem_occupiedBy.mp hm
    exact hvacant j hj
  · apply Finset.ext
    intro v
    rw [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hv
      obtain ⟨j, rfl⟩ := mem_occupiedBy.mp hv
      by_cases hji : j = i
      · exact Or.inl (congrArg t hji)
      · have hj := hstay j hji
        exact Or.inr ⟨fun heq => hji (hs (hj.trans heq)),
          mem_occupiedBy.mpr ⟨j, hj⟩⟩
    · rintro (rfl | ⟨hne, hv⟩)
      · exact mem_occupiedBy.mpr ⟨i, rfl⟩
      · obtain ⟨j, hj⟩ := mem_occupiedBy.mp hv
        have hji : j ≠ i := fun heq => hne (hj.symm.trans (congrArg s heq))
        exact mem_occupiedBy.mpr ⟨j, (hstay j hji).symm.trans hj⟩

private theorem visible_occupiedBy {s : Fin k → V} (h : LabelVisible G s) :
    VisibilityIsoTransfer.Visible G (occupiedBy s) := by
  intro u hu v hv huv
  obtain ⟨i, rfl⟩ := mem_occupiedBy.mp hu
  obtain ⟨j, rfl⟩ := mem_occupiedBy.mp hv
  obtain ⟨p, hp, hclear⟩ := h i j (fun hij => huv (congrArg s hij))
  refine ⟨p, hp, ?_⟩
  intro z hz hm
  obtain ⟨l, rfl⟩ := mem_occupiedBy.mp hm
  by_cases hli : l = i
  · exact Or.inl (congrArg s hli)
  by_cases hlj : l = j
  · exact Or.inr (congrArg s hlj)
  exact False.elim (hclear l hli hlj hz)

private theorem chain_occupiedBy {trace : List (Fin k → V)}
    (hdistinct : ∀ s ∈ trace, Function.Injective s)
    (hmoves : trace.IsChain (LegalMove G)) :
    (trace.map occupiedBy).IsChain (VisibilityIsoTransfer.Slide G) := by
  induction trace with
  | nil => exact List.isChain_nil
  | cons s tail ih =>
    cases tail with
    | nil => exact List.IsChain.singleton _
    | cons t tail =>
      obtain ⟨hmove, htail⟩ := List.isChain_cons_cons.mp hmoves
      apply List.isChain_cons_cons.mpr
      refine ⟨slide_occupiedBy (hdistinct s (List.mem_cons_self ..)) hmove, ?_⟩
      exact ih (fun u hu => hdistinct u (List.mem_cons_of_mem _ hu)) htail

/-- A covering labeled trace projects to ordinary mobility when at least one label exists. -/
theorem FullyCoveringTrace.toOrdinaryMobile {launch : Fin k → V}
    {trace : List (Fin k → V)} (h : FullyCoveringTrace G launch trace) (i : Fin k) :
    VisibilityIsoTransfer.Mobile G (occupiedBy launch) := by
  obtain ⟨tail, rfl⟩ := h.eq_cons
  refine ⟨tail.map occupiedBy, chain_occupiedBy h.distinct h.moves, ?_, ?_⟩
  · intro T hT
    change T ∈ (launch :: tail).map occupiedBy at hT
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hT
    exact visible_occupiedBy (h.visible s hs)
  · intro v
    obtain ⟨s, hs, hpos⟩ := h.coverage i v
    refine ⟨occupiedBy s, ?_, mem_occupiedBy.mpr ⟨i, hpos⟩⟩
    change occupiedBy s ∈ (launch :: tail).map occupiedBy
    exact List.mem_map_of_mem hs

end Projection

end CompleteMobileTransport
