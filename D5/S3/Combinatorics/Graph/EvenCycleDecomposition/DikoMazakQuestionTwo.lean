/- GID: D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.List.Nodup, mathlib/module/Mathlib.Data.List.Pairwise, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Finite]
   utility: none
   digest: A connected simple 6-regular graph on 138 vertices with colored even cycle decomposition index five. -/

import D5.S3.Combinatorics.Graph.EvenCycleDecomposition.CycleColoring
import D5.S3.Combinatorics.Graph.EvenCycleDecomposition.ColorParity
import D5.S3.Combinatorics.Graph.EvenCycleDecomposition.PetersenExpansion
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace D5.S3.Combinatorics.Graph.EvenCycleDecomposition

namespace DikoMazakQuestionTwo.BaseColorReduction

open PetersenExpansion.Base ColorParity

theorem no_base_color_assignment (a b : EdgeId → Fin 4)
    (hDifferent : ∀ e : EdgeId, a e ≠ b e)
    (hVertex : ∀ v : Vertex, ∃ e1 e2 e3 : EdgeId,
      (∀ e : EdgeId, IncidentAt v e ↔ e = e1 ∨ e = e2 ∨ e = e3) ∧
      (∀ d : Fin 4, evenOccurrences d (a e1) (b e1) (a e2) (b e2) (a e3) (b e3))) :
    False := by
  let label (e : EdgeId) : Fin 4 := colorXor (a e) (b e)
  have hNonzero (e : EdgeId) : label e ≠ 0 := by
    obtain ⟨e1, e2, e3, hCover, hEven⟩ := hVertex (baseEdge e).1
    obtain ⟨h1, h2, h3, _, _, _⟩ :=
      cubic_xor (a e1) (b e1) (a e2) (b e2) (a e3) (b e3)
        (hDifferent e1) (hDifferent e2) (hDifferent e3) hEven
    have he : IncidentAt (baseEdge e).1 e := Or.inl rfl
    rcases (hCover e).mp he with h | h | h
    · rw [h]
      exact h1
    · rw [h]
      exact h2
    · rw [h]
      exact h3
  have hValNonzero (e : EdgeId) : (label e).val ≠ 0 := by
    intro h
    apply hNonzero e
    exact Fin.ext h
  let color (e : EdgeId) : Fin 3 :=
    ⟨(label e).val - 1, by have h := (label e).isLt; omega⟩
  have hLabelEq (e f : EdgeId) (h : color e = color f) : label e = label f := by
    have hVal := congrArg Fin.val h
    change (label e).val - 1 = (label f).val - 1 at hVal
    have he := hValNonzero e
    have hf := hValNonzero f
    apply Fin.ext
    omega
  apply no_proper_coloring color
  intro v e f he hf hne hColor
  obtain ⟨e1, e2, e3, hCover, hEven⟩ := hVertex v
  obtain ⟨_, _, _, h12, h13, h23⟩ :=
    cubic_xor (a e1) (b e1) (a e2) (b e2) (a e3) (b e3)
      (hDifferent e1) (hDifferent e2) (hDifferent e3) hEven
  have hEq := hLabelEq e f hColor
  rcases (hCover e).mp he with he' | he' | he' <;>
    rcases (hCover f).mp hf with hf' | hf' | hf' <;>
    rw [he', hf'] at hne hEq <;>
    first
    | exact hne rfl
    | exact h12 hEq
    | exact h12 hEq.symm
    | exact h13 hEq
    | exact h13 hEq.symm
    | exact h23 hEq
    | exact h23 hEq.symm

end DikoMazakQuestionTwo.BaseColorReduction

/-! The checked five-color witness for Diko–Mazák Question 2. -/

namespace DikoMazakQuestionTwo.Upper

open CycleColoring
open PetersenExpansion.Data (upperCycles upperCycleEdges distinct edgeKey)
open CycleColoring.CycleWord (val_next)

abbrev graphEdges : Finset (Edge 138) := PetersenExpansion.Data.edges.toFinset

private def wordOfList {n : ℕ} (xs : List (Fin n)) (h : 4 ≤ xs.length) :
    CycleWord n where
  extra := xs.length - 4
  vertex i := xs.get (Fin.cast (Nat.sub_add_cancel h) i)

private theorem word_length {n : ℕ} (xs : List (Fin n)) (h : 4 ≤ xs.length) :
    (wordOfList xs h).length = xs.length :=
  Nat.sub_add_cancel h

private theorem word_isEvenCycle {n : ℕ} (xs : List (Fin n)) (h : 4 ≤ xs.length)
    (heven : xs.length % 2 = 0) (hn : xs.Nodup) : (wordOfList xs h).IsEvenCycle := by
  refine ⟨by rw [word_length]; exact Nat.even_iff.mpr heven, ?_⟩
  intro i j hij
  have hcast : Fin.cast (word_length xs h) i = Fin.cast (word_length xs h) j :=
    (List.nodup_iff_injective_get.mp hn) hij
  exact Fin.ext (congrArg (fun k : Fin xs.length => k.val) hcast)

private theorem word_vertices {n : ℕ} (xs : List (Fin n)) (h : 4 ≤ xs.length) :
    (wordOfList xs h).vertices = xs.toFinset := by
  ext v
  rw [CycleWord.mem_vertices, List.mem_toFinset, List.mem_iff_get]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨Fin.cast (word_length xs h) i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨Fin.cast (word_length xs h).symm i, hi⟩

private theorem cycleEdges_length {n : ℕ} (xs : List (Fin n)) :
    (PetersenExpansion.Data.cycleEdges xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons a rest =>
      simp [PetersenExpansion.Data.cycleEdges]

private theorem word_next_val {n : ℕ} (xs : List (Fin n)) (h : 4 ≤ xs.length)
    (i : Fin (wordOfList xs h).length) :
    ((wordOfList xs h).next i).val =
      if i.val + 1 < xs.length then i.val + 1 else 0 := by
  simpa only [word_length] using val_next (wordOfList xs h) i

/-- The cyclic successor agrees with the tail followed by the first vertex. -/
private theorem word_edgeAt_get {n : ℕ} (xs : List (Fin n)) (h : 4 ≤ xs.length)
    (i : Fin (wordOfList xs h).length) :
    (wordOfList xs h).edgeAt i =
      (PetersenExpansion.Data.cycleEdges xs).get
        (Fin.cast ((word_length xs h).trans (cycleEdges_length xs).symm) i) := by
  cases xs with
  | nil => simp at h
  | cons a rest =>
      let xs := a :: rest
      let w := wordOfList xs h
      have hi : i.val < xs.length :=
        Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq (word_length xs h))
      have hs : i.val < (rest ++ [a]).length := by simpa [xs] using hi
      have hzip : i.val < (xs.zipWith PetersenExpansion.Data.orderedEdge (rest ++ [a])).length := by
        change i.val < (PetersenExpansion.Data.cycleEdges xs).length
        rwa [cycleEdges_length]
      have hshift :
          (rest ++ [a])[i.val]'hs = xs.get (Fin.cast (word_length xs h) (w.next i)) := by
        have hn := word_next_val xs h i
        by_cases ht : i.val < rest.length
        · have hnext : i.val + 1 < xs.length := Nat.succ_lt_succ ht
          rw [ite_eq_left hnext] at hn
          calc
            (rest ++ [a])[i.val]'hs = xs.get ⟨i.val + 1, hnext⟩ :=
              List.getElem_append_left ht
            _ = _ := congrArg xs.get (Fin.ext hn.symm)
        · have hnext : ¬ i.val + 1 < xs.length := fun hlt => ht (Nat.lt_of_succ_lt_succ hlt)
          rw [ite_eq_right hnext] at hn
          have hzero : 0 < xs.length := Nat.zero_lt_succ _
          calc
            (rest ++ [a])[i.val]'hs = xs.get ⟨0, hzero⟩ :=
              (List.getElem_append_right (Nat.le_of_not_gt ht)).trans (List.getElem_singleton _)
            _ = _ := congrArg xs.get (Fin.ext hn.symm)
      change PetersenExpansion.Data.orderedEdge (xs.get (Fin.cast (word_length xs h) i))
          (xs.get (Fin.cast (word_length xs h) (w.next i))) =
        (xs.zipWith PetersenExpansion.Data.orderedEdge (rest ++ [a]))[i.val]'hzip
      rw [List.getElem_zipWith]
      exact congrArg (PetersenExpansion.Data.orderedEdge (xs.get (Fin.cast (word_length xs h) i)))
        hshift.symm

private theorem word_edges {n : ℕ} (xs : List (Fin n)) (h : 4 ≤ xs.length) :
    (wordOfList xs h).edges = (PetersenExpansion.Data.cycleEdges xs).toFinset := by
  ext e
  rw [CycleWord.mem_edges, List.mem_toFinset, List.mem_iff_get]
  have hlen := (word_length xs h).trans (cycleEdges_length xs).symm
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨Fin.cast hlen i, (word_edgeAt_get xs h i).symm.trans hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨Fin.cast hlen.symm j, (word_edgeAt_get xs h (Fin.cast hlen.symm j)).trans hj⟩

private theorem nodup_of_distinct {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (h : distinct xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
      change (!(xs.contains a) && distinct xs) = true at h
      obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp h
      refine List.nodup_cons.mpr ⟨?_, ih ht⟩
      intro hm
      rw [List.contains_iff_mem.mpr hm] at ha
      cases ha

theorem cycle_shape_of_check (h : PetersenExpansion.Data.cycleShapesOK = true)
    (i : Fin upperCycles.length) :
    4 ≤ (upperCycles.get i).2.length ∧
      (upperCycles.get i).2.length % 2 = 0 ∧ (upperCycles.get i).2.Nodup := by
  unfold PetersenExpansion.Data.cycleShapesOK at h
  have hi := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ (List.get_mem _ i)
  simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq, beq_iff_eq] at hi
  exact ⟨hi.1, hi.2.1, nodup_of_distinct _ hi.2.2⟩

private theorem pairwise_of_adjacent_keys {α : Type} (key : α → ℕ) (xs : List α)
    (h : (xs.zipWith (fun a b => decide (key a < key b)) xs.tail).all id = true) :
    xs.Pairwise (fun a b => key a < key b) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
      cases xs with
      | nil => exact List.pairwise_singleton _ _
      | cons b rest =>
          change (decide (key a < key b) &&
            ((b :: rest).zipWith (fun x y => decide (key x < key y)) rest).all id) = true at h
          obtain ⟨hab, htail⟩ := Bool.and_eq_true_iff.mp h
          have hab' : key a < key b := of_decide_eq_true hab
          have ht := ih htail
          refine List.pairwise_cons.mpr ⟨?_, ht⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hab'
          · exact hab'.trans ((List.pairwise_cons.mp ht).1 c hc)

theorem edge_list_nodup_of_check {n : ℕ} (xs : List (Edge n))
    (h : PetersenExpansion.Data.edgeListOK xs = true) : xs.Nodup := by
  unfold PetersenExpansion.Data.edgeListOK at h
  have hp := pairwise_of_adjacent_keys edgeKey xs (Bool.and_eq_true_iff.mp h).2
  exact hp.imp (fun hlt he => (Nat.ne_of_lt hlt) (congrArg edgeKey he))

private theorem flatMap_get_disjoint {α β : Type} {xs : List α} {f : α → List β}
    (h : (xs.flatMap f).Nodup) {i j : Fin xs.length} (hij : i ≠ j) :
    List.Disjoint (f (xs.get i)) (f (xs.get j)) := by
  have hp := (List.nodup_flatMap.mp h).2
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · exact hp.rel_get_of_lt hij'
  · have hd := hp.rel_get_of_lt hji'
    exact List.disjoint_left.mpr fun {_} hi hj => (List.disjoint_left.mp hd) hj hi

private theorem flatMap_filter_eq {α β : Type} (p : α → Bool) (f : α → List β)
    (xs : List α) :
    (xs.filter p).flatMap f = xs.flatMap (fun a => if p a then f a else []) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases ha : p a <;> simp [ha, ih]

private def colorVertices (c : Fin 5) : List (Fin 138) :=
  (upperCycles.filter fun cycle => cycle.1.val == c.val).flatMap Prod.snd

private theorem color_vertices_of_check (h : PetersenExpansion.Data.colorClassesOK = true) (c : Fin 5) :
    !(colorVertices c).isEmpty = true ∧ (colorVertices c).Nodup := by
  unfold PetersenExpansion.Data.colorClassesOK at h
  have hc := List.all_eq_true.mp h c.val (List.mem_range.mpr c.isLt)
  change (!(colorVertices c).isEmpty && distinct (colorVertices c)) = true at hc
  obtain ⟨hnonempty, hdistinct⟩ := Bool.and_eq_true_iff.mp hc
  exact ⟨hnonempty, nodup_of_distinct _ hdistinct⟩

private theorem checked_components :
    PetersenExpansion.Data.edgeOrderOK = true ∧ PetersenExpansion.Data.degreesOK = true ∧
    PetersenExpansion.Data.cycleShapesOK = true ∧ PetersenExpansion.Data.colorClassesOK = true ∧
    PetersenExpansion.Data.edgeCoverageOK = true := by
  have h := PetersenExpansion.UpperCheck.upperCertificateOK_checked
  simp only [PetersenExpansion.Data.upperCertificateOK, Bool.and_eq_true, and_assoc] at h
  exact h.2

/-- Keep the certificate's row order, vertex order, and palette labels. -/
def upperFamily : ColoredCycleFamily 138 5 where
  count := upperCycles.length
  cycle i := wordOfList (upperCycles.get i).2 (cycle_shape_of_check checked_components.2.2.1 i).1
  color i := (upperCycles.get i).1

theorem upper_shape_of_check (h : PetersenExpansion.Data.cycleShapesOK = true) (i : Fin upperFamily.count) :
    (upperFamily.cycle i).IsEvenCycle := by
  obtain ⟨hlen, heven, hnodup⟩ := cycle_shape_of_check h i
  exact word_isEvenCycle _ hlen heven hnodup

theorem upper_cycle_vertices (i : Fin upperFamily.count) :
    (upperFamily.cycle i).vertices = (upperCycles.get i).2.toFinset :=
  word_vertices _ (cycle_shape_of_check checked_components.2.2.1 i).1

theorem upper_cycle_edges (i : Fin upperFamily.count) :
    (upperFamily.cycle i).edges = (PetersenExpansion.Data.cycleEdges (upperCycles.get i).2).toFinset :=
  word_edges _ (cycle_shape_of_check checked_components.2.2.1 i).1

theorem upper_coverage_of_perm (h : List.Perm upperCycleEdges PetersenExpansion.Data.edges) :
    (Finset.univ.biUnion fun i => (upperFamily.cycle i).edges) = graphEdges := by
  ext e
  rw [Finset.mem_biUnion]
  change (∃ i ∈ (Finset.univ : Finset (Fin upperFamily.count)),
    e ∈ (upperFamily.cycle i).edges) ↔ e ∈ PetersenExpansion.Data.edges.toFinset
  rw [List.mem_toFinset, ← h.mem_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    rw [upper_cycle_edges, List.mem_toFinset] at hi
    exact List.mem_flatMap.mpr ⟨upperCycles.get i, List.get_mem _ i, hi⟩
  · intro he
    obtain ⟨row, hrow, hedge⟩ := List.mem_flatMap.mp he
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hrow
    let j : Fin upperFamily.count := i
    refine ⟨j, Finset.mem_univ j, ?_⟩
    rw [upper_cycle_edges j, List.mem_toFinset]
    exact hedge

theorem upper_edge_disjoint_of_perm (h : List.Perm upperCycleEdges PetersenExpansion.Data.edges)
    (hn : PetersenExpansion.Data.edges.Nodup) (i j : Fin upperFamily.count) (hij : i ≠ j) :
    Disjoint (upperFamily.cycle i).edges (upperFamily.cycle j).edges := by
  have hflat : (upperCycles.flatMap fun row => PetersenExpansion.Data.cycleEdges row.2).Nodup :=
    h.nodup_iff.mpr hn
  have hd := flatMap_get_disjoint hflat hij
  rw [upper_cycle_edges i, upper_cycle_edges j, Finset.disjoint_left]
  intro e hi hj
  exact (List.disjoint_left.mp hd) (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)

theorem upper_color_disjoint_of_check (h : PetersenExpansion.Data.colorClassesOK = true)
    (i j : Fin upperFamily.count) (hij : i ≠ j) (hc : upperFamily.color i = upperFamily.color j) :
    Disjoint (upperFamily.cycle i).vertices (upperFamily.cycle j).vertices := by
  let c := upperFamily.color i
  let p : Fin 5 × List (Fin 138) → Bool := fun row => row.1.val == c.val
  have hn := (color_vertices_of_check h c).2
  change ((upperCycles.filter p).flatMap Prod.snd).Nodup at hn
  rw [flatMap_filter_eq] at hn
  have hi : p (upperCycles.get i) = true := beq_self_eq_true _
  have hj : p (upperCycles.get j) = true := by
    change ((upperFamily.color j).val == (upperFamily.color i).val) = true
    simpa only [hc] using beq_self_eq_true (upperFamily.color j).val
  have hd := flatMap_get_disjoint hn hij
  simp only [ite_eq_left hi, ite_eq_left hj] at hd
  rw [upper_cycle_vertices i, upper_cycle_vertices j, Finset.disjoint_left]
  intro v hvi hvj
  exact (List.disjoint_left.mp hd) (List.mem_toFinset.mp hvi) (List.mem_toFinset.mp hvj)

theorem upper_decomposition_of_checks
    (hshape : PetersenExpansion.Data.cycleShapesOK = true)
    (horder : PetersenExpansion.Data.edgeOrderOK = true)
    (hcolors : PetersenExpansion.Data.colorClassesOK = true)
    (hcoverage : PetersenExpansion.Data.edgeCoverageOK = true) :
    upperFamily.IsDecomposition graphEdges := by
  have hperm := PetersenExpansion.Data.edgeCoverageOK_iff.mp hcoverage
  exact ⟨upper_shape_of_check hshape, upper_coverage_of_perm hperm,
    upper_edge_disjoint_of_perm hperm (edge_list_nodup_of_check _ horder),
    upper_color_disjoint_of_check hcolors⟩

theorem upperFamily_isDecomposition : upperFamily.IsDecomposition graphEdges := by
  obtain ⟨horder, _, hshape, hcolors, hcoverage⟩ := checked_components
  exact upper_decomposition_of_checks hshape horder hcolors hcoverage

theorem exists_five_color_decomposition : HasColoredEvenCycleDecomposition graphEdges 5 :=
  ⟨upperFamily, upperFamily_isDecomposition⟩

theorem degree_six_of_check (h : PetersenExpansion.Data.degreesOK = true)
    (hn : PetersenExpansion.Data.edges.Nodup) (v : Fin 138) :
    (graphEdges.filter (Incident v)).card = 6 := by
  let p : Edge 138 → Bool := fun e => e.1.val == v.val || e.2.val == v.val
  unfold PetersenExpansion.Data.degreesOK at h
  have hlength : (PetersenExpansion.Data.edges.filter p).length = 6 :=
    beq_iff_eq.mp (List.all_eq_true.mp h v.val (List.mem_range.mpr v.isLt))
  have hp (e : Edge 138) : p e = true ↔ Incident v e := by
    change (e.1.val == v.val || e.2.val == v.val) = true ↔ v = e.1 ∨ v = e.2
    simp only [Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (hv | hv)
      · exact Or.inl (Fin.ext hv.symm)
      · exact Or.inr (Fin.ext hv.symm)
    · rintro (hv | hv)
      · exact Or.inl (congrArg Fin.val hv.symm)
      · exact Or.inr (congrArg Fin.val hv.symm)
  have hfilter : (PetersenExpansion.Data.edges.filter p).toFinset = graphEdges.filter (Incident v) := by
    change (PetersenExpansion.Data.edges.filter p).toFinset =
      PetersenExpansion.Data.edges.toFinset.filter (Incident v)
    ext e
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, hp]
  rw [← hfilter, List.toFinset_card_of_nodup (hn.filter p)]
  exact hlength

theorem graph_degree_six (v : Fin 138) : (graphEdges.filter (Incident v)).card = 6 :=
  degree_six_of_check checked_components.2.1 (edge_list_nodup_of_check _ checked_components.1) v

end DikoMazakQuestionTwo.Upper

namespace DikoMazakQuestionTwo.Lower

open PetersenExpansion.Topology
open PetersenExpansion.Data (baseVertex)
open PetersenExpansion.Base (baseEdge IncidentAt)
open ColorParity (ColoringParity Incident Crosses colorEdges crossing degree internal
  attachment_colors_eq direct_color_ne_attachment evenOccurrences)

private def gadgetVertices (k : GadgetId) : Finset Vertex :=
  Finset.univ.filter (InGadget k)

private theorem mem_gadgetVertices {k : GadgetId} {v : Vertex} :
    v ∈ gadgetVertices k ↔ InGadget k v := by
  simp [gadgetVertices]

private theorem gadget_cut (k : GadgetId) :
    crossing id edgeSet (gadgetVertices k) = {leftAttachment k, rightAttachment k} := by
  rw [← crossing_filter_eq k]
  ext e
  simp only [crossing, Finset.mem_filter, Crosses, id_eq, mem_gadgetVertices, Crossing]
  exact and_congr Iff.rfl (or_congr Iff.rfl and_comm)

private theorem gadget_internal_even (k : GadgetId) :
    Even (internal id edgeSet (gadgetVertices k)).card := by
  have hInternal :
      internal id edgeSet (gadgetVertices k) = edgeSet.filter (PetersenExpansion.Topology.Inside k) := by
    ext e
    simp only [internal, Finset.mem_filter, ColorParity.Inside, id_eq,
      mem_gadgetVertices, PetersenExpansion.Topology.Inside]
  rw [hInternal, inside_card k]
  exact ⟨10, rfl⟩

private theorem attachments_ne (k : GadgetId) : leftAttachment k ≠ rightAttachment k := by
  intro h
  have hVal := congrArg (fun e : Edge => e.1.val) h
  change (baseEdge k).1.val = (baseEdge k).2.val at hVal
  exact (ne_of_lt (baseEdge_increasing k)) hVal

private theorem loopless (e : Edge) (he : e ∈ edgeSet) : (id e).1 ≠ (id e).2 := by
  intro h
  exact (ne_of_lt (edgeSet_normalized he)) (congrArg Fin.val h)

private theorem incidentEdgeIds_triple (v : BaseVertex) :
    ∃ e1 e2 e3 : GadgetId, incidentEdgeIds v = [e1, e2, e3] := by
  have hLength := (incidentEdgeIds_spec v).1
  generalize incidentEdgeIds v = ids at hLength ⊢
  rcases ids with _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, tail⟩⟩⟩⟩ <;>
    first
    | exact ⟨e1, e2, e3, rfl⟩
    | simp only [List.length_cons, List.length_nil] at hLength
      omega

private theorem degree_eq_count (color : Edge → Fin 4) (v : BaseVertex) (d : Fin 4) :
    degree id (colorEdges edgeSet color d) (baseVertex v) =
      (incidentEdges v).countP (fun e => decide (color e = d)) := by
  have hFilter :
      (colorEdges edgeSet color d).filter (Incident id (baseVertex v)) =
        (incidentEdges v).toFinset.filter (fun e => color e = d) := by
    ext e
    simp only [colorEdges, Finset.mem_filter, List.mem_toFinset, mem_incidentEdges,
      Incident, id_eq, AtVertex]
    exact and_right_comm
  rw [degree, hFilter, List.filter_toFinset,
    List.toFinset_card_of_nodup ((incidentEdges_nodup v).filter _),
    List.countP_eq_length_filter]

/-- The parity and degree bounds alone rule out a four-color labeling of the witness. -/
theorem no_four_edge_labeling (color : Edge → Fin 4)
    (hParity : ColoringParity id edgeSet color)
    (hDegree : ∀ d v, degree id (colorEdges edgeSet color d) v ≤ 2) : False := by
  let a (k : GadgetId) := color (directEdge k)
  let b (k : GadgetId) := color (leftAttachment k)
  have hSame (k : GadgetId) : color (leftAttachment k) = color (rightAttachment k) :=
    attachment_colors_eq id loopless hParity (gadget_cut k)
  have hAt (v : BaseVertex) (k : GadgetId) : color (attachmentAt v k) = b k := by
    unfold attachmentAt
    split
    · rfl
    · exact (hSame k).symm
  have hDifferent (k : GadgetId) : a k ≠ b k := by
    have hu : baseVertex (baseEdge k).1 ∉ gadgetVertices k := by
      simpa only [mem_gadgetVertices] using baseVertex_not_inGadget k (baseEdge k).1
    have hv : baseVertex (baseEdge k).2 ∉ gadgetVertices k := by
      simpa only [mem_gadgetVertices] using baseVertex_not_inGadget k (baseEdge k).2
    exact direct_color_ne_attachment id loopless hParity (gadget_cut k)
      (attachments_ne k) (gadget_internal_even k) hu hv (Or.inl rfl) (Or.inl rfl)
      (directEdge_mem k) (Or.inl rfl)
      (hDegree (b k) (baseVertex (baseEdge k).1))
      (hDegree (b k) (baseVertex (baseEdge k).2))
  apply DikoMazakQuestionTwo.BaseColorReduction.no_base_color_assignment a b hDifferent
  intro v
  obtain ⟨e1, e2, e3, hIds⟩ := incidentEdgeIds_triple v
  refine ⟨e1, e2, e3, ?_, ?_⟩
  · intro e
    rw [← mem_incidentEdgeIds, hIds]
    simp
  · intro d
    have hEven := hParity.even_degree d (baseVertex v)
    rw [degree_eq_count color v d, incidentEdges_eq, expectedIncidentEdges, hIds,
      Nat.even_iff] at hEven
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.countP_cons, List.countP_nil, decide_eq_true_eq, Nat.zero_add,
      hAt] at hEven
    simpa only [evenOccurrences, a, b, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hEven

/-- The witness graph admits no four-color even cycle decomposition. -/
theorem no_four_color_decomposition :
    ¬ CycleColoring.HasColoredEvenCycleDecomposition edgeSet 4 := by
  rintro ⟨D, hD⟩
  exact no_four_edge_labeling (ColorParity.Bridge.edgeColor D hD)
    (ColorParity.Bridge.coloringParity D hD) (ColorParity.Bridge.degree_le_two D hD)

end DikoMazakQuestionTwo.Lower

/-! A connected simple 6-regular graph with colored even cycle decomposition index five. -/

namespace DikoMazakQuestionTwo

open CycleColoring
open PetersenExpansion.Topology (edgeSet edgeSet_normalized mem_edgeSet)

private theorem orderedEdge_comm (u v : Fin 138) : orderedEdge u v = orderedEdge v u := by
  rcases lt_trichotomy u v with h | rfl | h
  · simp only [orderedEdge, ite_eq_left h.le, ite_eq_right (not_le.mpr h)]
  · rfl
  · simp only [orderedEdge, ite_eq_left h.le, ite_eq_right (not_le.mpr h)]

/-- The graph with the normalized pairs in `edgeSet` as its edges. -/
def graph : SimpleGraph (Fin 138) where
  Adj u v := orderedEdge u v ∈ edgeSet
  symm := ⟨by
    intro u v huv
    rw [orderedEdge_comm v u]
    exact huv⟩
  loopless := ⟨by
    intro v hv
    change orderedEdge v v ∈ edgeSet at hv
    have hmem : (v, v) ∈ edgeSet := by
      simpa only [orderedEdge, ite_eq_left (le_rfl : v ≤ v)] using hv
    exact (lt_irrefl v.val) (edgeSet_normalized hmem)⟩

instance graphDecidableAdj : DecidableRel graph.Adj := fun u v =>
  inferInstanceAs (Decidable (orderedEdge u v ∈ edgeSet))

theorem graph_adj_iff (u v : Fin 138) : graph.Adj u v ↔ orderedEdge u v ∈ edgeSet :=
  Iff.rfl

-- The table is indexed by vertex and stores its parent and distance to the root.
private def spanningTree : List (Fin 138 × ℕ) :=
  [(0, 0), (0, 1), (1, 2), (2, 3), (6, 3), (0, 1), (1, 2), (5, 2), (5, 2),
  (0, 1), (9, 2), (9, 2), (0, 1), (1, 2), (12, 2), (12, 2), (12, 2), (12, 2),
  (12, 2), (0, 1), (5, 2), (19, 2), (19, 2), (19, 2), (19, 2), (19, 2), (0, 1),
  (9, 2), (26, 2), (26, 2), (26, 2), (26, 2), (26, 2), (1, 2), (2, 3), (33, 3),
  (33, 3), (33, 3), (33, 3), (33, 3), (1, 2), (6, 3), (40, 3), (40, 3), (40, 3),
  (40, 3), (40, 3), (2, 3), (3, 4), (47, 4), (47, 4), (47, 4), (47, 4), (47, 4),
  (2, 3), (7, 3), (54, 4), (54, 4), (54, 4), (54, 4), (54, 4), (3, 4), (8, 3),
  (62, 4), (62, 4), (62, 4), (62, 4), (62, 4), (3, 4), (10, 3), (69, 4), (69, 4),
  (69, 4), (69, 4), (69, 4), (4, 4), (6, 3), (76, 4), (76, 4), (76, 4), (76, 4),
  (76, 4), (4, 4), (7, 3), (83, 4), (83, 4), (83, 4), (83, 4), (83, 4), (4, 4),
  (11, 3), (90, 4), (90, 4), (90, 4), (90, 4), (90, 4), (5, 2), (7, 3), (96, 3),
  (96, 3), (96, 3), (96, 3), (96, 3), (5, 2), (8, 3), (103, 3), (103, 3), (103, 3),
  (103, 3), (103, 3), (6, 3), (8, 3), (110, 4), (110, 4), (110, 4), (110, 4), (110, 4),
  (9, 2), (10, 3), (117, 3), (117, 3), (117, 3), (117, 3), (117, 3), (9, 2), (11, 3),
  (124, 3), (124, 3), (124, 3), (124, 3), (124, 3), (10, 3), (11, 3), (131, 4), (131, 4),
  (131, 4), (131, 4), (131, 4)]

private def treeEntry (v : Fin 138) : Fin 138 × ℕ :=
  spanningTree[v.val]?.getD (0, 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem spanningTree_step :
    ∀ v : Fin 138, v ≠ 0 →
      orderedEdge (treeEntry v).1 v ∈ PetersenExpansion.Data.edges ∧
        (treeEntry (treeEntry v).1).2 < (treeEntry v).2 := by
  decide +kernel

/-- Every vertex is reachable from zero along the certified parent edges. -/
theorem graph_connected : graph.Connected := by
  apply graph.connected_iff_exists_forall_reachable.mpr
  refine ⟨0, fun v => ?_⟩
  have reach (n : ℕ) : ∀ w : Fin 138, (treeEntry w).2 = n → graph.Reachable 0 w := by
    refine Nat.strong_induction_on n ?_
    intro rank ih w hw
    by_cases hroot : w = 0
    · subst w
      exact SimpleGraph.Reachable.refl 0
    · obtain ⟨hedge, hdecrease⟩ := spanningTree_step w hroot
      rw [hw] at hdecrease
      have hparent : graph.Adj (treeEntry w).1 w :=
        (graph_adj_iff _ _).mpr ((mem_edgeSet _).mpr hedge)
      exact (ih _ hdecrease _ rfl).trans hparent.reachable
  exact reach _ v rfl

theorem graph_neighborFinset_card (v : Fin 138) : (graph.neighborFinset v).card = 6 := by
  let other (e : Edge 138) := if v = e.1 then e.2 else e.1
  have edge_of_other (e : Edge 138) (he : e ∈ edgeSet.filter (Incident v)) :
      orderedEdge v (other e) = e := by
    obtain ⟨he, hv⟩ := Finset.mem_filter.mp he
    have hlt : e.1 < e.2 := edgeSet_normalized he
    have hordered : orderedEdge e.1 e.2 = e := ite_eq_left hlt.le
    rcases hv with hv | hv
    · rw [show other e = e.2 from ite_eq_left hv, hv]
      exact hordered
    · have hne : v ≠ e.1 := fun h => hlt.ne (h.symm.trans hv)
      rw [show other e = e.1 from ite_eq_right hne, hv]
      exact (orderedEdge_comm e.2 e.1).trans hordered
  calc
    (graph.neighborFinset v).card = (edgeSet.filter (Incident v)).card := by
      refine Finset.card_nbij' (orderedEdge v) other ?_ ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_filter.mpr
          ⟨(graph_adj_iff v w).mp ((graph.mem_neighborFinset v w).mp hw),
            (incident_orderedEdge v v w).mpr (Or.inl rfl)⟩
      · intro e he
        apply (graph.mem_neighborFinset v (other e)).mpr
        apply (graph_adj_iff v (other e)).mpr
        rw [edge_of_other e he]
        exact (Finset.mem_filter.mp he).1
      · intro w hw
        have hne := graph.ne_of_adj ((graph.mem_neighborFinset v w).mp hw)
        by_cases hle : v ≤ w
        · simp only [orderedEdge, ite_eq_left hle, other, ite_eq_left (rfl : v = v)]
        · simp only [orderedEdge, ite_eq_right hle, other, ite_eq_right hne]
      · intro e he
        exact edge_of_other e he
    _ = 6 := DikoMazakQuestionTwo.Upper.graph_degree_six v

private theorem enlarge_palette {n k l : ℕ} {edges : Finset (Edge n)} (hkl : k ≤ l)
    (h : HasColoredEvenCycleDecomposition edges k) :
    HasColoredEvenCycleDecomposition edges l := by
  obtain ⟨family, heven, hcover, hdisjoint, hcolors⟩ := h
  let enlarged : ColoredCycleFamily n l :=
    { count := family.count
      cycle := family.cycle
      color := fun i => Fin.castLE hkl (family.color i) }
  refine ⟨enlarged, ?_⟩
  exact ⟨heven, hcover, hdisjoint, fun i j hij heq =>
    hcolors i j hij (Fin.castLE_injective hkl heq)⟩

/-- With unused colors allowed, precisely the palettes of size at least five work. -/
theorem has_decomposition_iff (k : ℕ) :
    HasColoredEvenCycleDecomposition edgeSet k ↔ 5 ≤ k := by
  constructor
  · intro h
    by_contra hsmall
    have hk : k ≤ 4 := by omega
    exact DikoMazakQuestionTwo.Lower.no_four_color_decomposition (enlarge_palette hk h)
  · intro hk
    exact enlarge_palette hk DikoMazakQuestionTwo.Upper.exists_five_color_decomposition

/-- Diko–Mazák Question 2 has a witness on 138 vertices. -/
theorem result :
    ∃ (edges : Finset (Edge 138)) (G : SimpleGraph (Fin 138)) (decAdj : DecidableRel G.Adj),
      letI : DecidableRel G.Adj := decAdj
      (∀ e ∈ edges, e.1 < e.2) ∧
      (∀ u v, G.Adj u v ↔ orderedEdge u v ∈ edges) ∧
      G.Connected ∧
      (∀ v, (G.neighborFinset v).card = 6) ∧
      HasColoredEvenCycleDecomposition edges 5 ∧
      ¬ HasColoredEvenCycleDecomposition edges 4 :=
  ⟨edgeSet, graph, graphDecidableAdj, fun _ he => edgeSet_normalized he, graph_adj_iff, graph_connected,
    graph_neighborFinset_card, DikoMazakQuestionTwo.Upper.exists_five_color_decomposition,
    DikoMazakQuestionTwo.Lower.no_four_color_decomposition⟩

end DikoMazakQuestionTwo

end D5.S3.Combinatorics.Graph.EvenCycleDecomposition
