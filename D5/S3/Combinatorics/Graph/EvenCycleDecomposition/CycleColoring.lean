/- GID: D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset, mathlib/module/Mathlib.Algebra.Group.Nat.Even, mathlib/module/Mathlib.Algebra.Ring.Parity, mathlib/module/Mathlib.Data.Fintype.Card, mathlib/module/Mathlib.Logic.Equiv.Fin.Rotate]
   utility: none
   digest: Cyclic words, exact colored even cycle covers and their degree and internal-edge parity. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Rotate

namespace D5.S3.Combinatorics.Graph.EvenCycleDecomposition

/-!
# Colored even cycle decompositions for Diko–Mazák Question 2

For the simple-graph case of arXiv:2611.41240v1, §1, list the vertices of
each connected 2-regular subgraph around its cycle, omitting the repeated
initial vertex. Closing each injective word cyclically gives the edges of
that subgraph. Evenness and simplicity give length at least four. The
palette has `k` colors and some can be unused.
-/

namespace CycleColoring

abbrev Edge (n : ℕ) := Fin n × Fin n

/-- Store the smaller endpoint first. Cycle edges have distinct endpoints. -/
def orderedEdge {n : ℕ} (u v : Fin n) : Edge n :=
  if u ≤ v then (u, v) else (v, u)

def Incident {n : ℕ} (v : Fin n) (e : Edge n) : Prop :=
  v = e.1 ∨ v = e.2

instance {n : ℕ} (v : Fin n) : DecidablePred (Incident v) := fun e => by
  unfold Incident
  infer_instance

def Internal {n : ℕ} (S : Finset (Fin n)) (e : Edge n) : Prop :=
  e.1 ∈ S ∧ e.2 ∈ S

instance {n : ℕ} (S : Finset (Fin n)) : DecidablePred (Internal S) := fun e => by
  unfold Internal
  infer_instance

theorem incident_orderedEdge {n : ℕ} (v a b : Fin n) :
    Incident v (orderedEdge a b) ↔ v = a ∨ v = b := by
  by_cases h : a ≤ b <;> simp [Incident, orderedEdge, h, or_comm]

theorem internal_orderedEdge {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) :
    Internal S (orderedEdge a b) ↔ a ∈ S ∧ b ∈ S := by
  by_cases h : a ≤ b <;> simp [Internal, orderedEdge, h, and_comm]

private theorem orderedEdge_eq {n : ℕ} {a b c d : Fin n}
    (h : orderedEdge a b = orderedEdge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hab : a ≤ b <;> by_cases hcd : c ≤ d
  · exact Or.inl (by
      simpa only [orderedEdge, ite_eq_left hab, ite_eq_left hcd, Prod.mk.injEq] using h)
  · exact Or.inr (by
      simpa only [orderedEdge, ite_eq_left hab, ite_eq_right hcd, Prod.mk.injEq] using h)
  · have swapped : b = c ∧ a = d := by
      simpa only [orderedEdge, ite_eq_right hab, ite_eq_left hcd, Prod.mk.injEq] using h
    exact Or.inr ⟨swapped.2, swapped.1⟩
  · have swapped : b = d ∧ a = c := by
      simpa only [orderedEdge, ite_eq_right hab, ite_eq_right hcd, Prod.mk.injEq] using h
    exact Or.inl ⟨swapped.2, swapped.1⟩

structure CycleWord (n : ℕ) where
  extra : ℕ
  vertex : Fin (extra + 4) → Fin n

namespace CycleWord

variable {n : ℕ} (w : CycleWord n)

abbrev length : ℕ := w.extra + 4

def next : Equiv.Perm (Fin w.length) := finRotate w.length

def edgeAt (i : Fin w.length) : Edge n :=
  orderedEdge (w.vertex i) (w.vertex (w.next i))

def vertices : Finset (Fin n) := Finset.univ.image w.vertex

def edges : Finset (Edge n) := Finset.univ.image w.edgeAt

def IsEvenCycle : Prop := Even w.length ∧ Function.Injective w.vertex

instance : Decidable w.IsEvenCycle := by
  unfold IsEvenCycle
  infer_instance

theorem mem_vertices {v : Fin n} : v ∈ w.vertices ↔ ∃ i, w.vertex i = v := by
  simp [vertices]

theorem mem_edges {e : Edge n} : e ∈ w.edges ↔ ∃ i, w.edgeAt i = e := by
  simp [edges]

theorem edgeAt_mem (i : Fin w.length) : w.edgeAt i ∈ w.edges :=
  w.mem_edges.mpr ⟨i, rfl⟩

theorem val_next (i : Fin w.length) :
    (w.next i).val = if i.val + 1 < w.length then i.val + 1 else 0 := by
  change (finRotate (w.extra + 3 + 1) i).val =
    if i.val + 1 < w.extra + 4 then i.val + 1 else 0
  rw [coe_finRotate]
  have hi : i.val < w.extra + 4 := i.isLt
  by_cases h : i = Fin.last (w.extra + 3)
  · have hval : i.val = w.extra + 3 := congrArg Fin.val h
    have hlt : ¬ i.val + 1 < w.extra + 4 := by omega
    rw [ite_eq_left h, ite_eq_right hlt]
  · have hval : i.val ≠ w.extra + 3 := fun heq => h (Fin.ext heq)
    have hlt : i.val + 1 < w.extra + 4 := by omega
    rw [ite_eq_right h, ite_eq_left hlt]

private theorem next_ne (i : Fin w.length) : w.next i ≠ i := by
  intro h
  have hval : (w.next i).val = i.val := congrArg Fin.val h
  have hnext := w.val_next i
  rw [hval] at hnext
  by_cases hstep : i.val + 1 < w.extra + 4
  · rw [ite_eq_left hstep] at hnext
    omega
  · rw [ite_eq_right hstep] at hnext
    apply hstep
    rw [hnext]
    omega

private theorem next_next_ne (i : Fin w.length) : w.next (w.next i) ≠ i := by
  intro h
  have hval : (w.next (w.next i)).val = i.val := congrArg Fin.val h
  have hnext := w.val_next i
  have htwice := w.val_next (w.next i)
  rw [hval] at htwice
  by_cases hstep : i.val + 1 < w.extra + 4
  · rw [ite_eq_left hstep] at hnext
    rw [hnext] at htwice
    by_cases hstep' : i.val + 1 + 1 < w.extra + 4
    · rw [ite_eq_left hstep'] at htwice
      omega
    · rw [ite_eq_right hstep'] at htwice
      apply hstep'
      rw [htwice]
      omega
  · rw [ite_eq_right hstep] at hnext
    have hzero : 0 + 1 < w.extra + 4 := by omega
    rw [hnext, ite_eq_left hzero] at htwice
    apply hstep
    rw [htwice]
    omega

/-- Within a simple cycle each ordered edge has a unique cyclic position. -/
theorem edgeAt_injective (hword : w.IsEvenCycle) : Function.Injective w.edgeAt := by
  intro i j h
  change orderedEdge (w.vertex i) (w.vertex (w.next i)) =
    orderedEdge (w.vertex j) (w.vertex (w.next j)) at h
  rcases orderedEdge_eq h with hsame | hswap
  · exact hword.2 hsame.1
  · have hi : i = w.next j := hword.2 hswap.1
    have hj : w.next i = j := hword.2 hswap.2
    exact (w.next_next_ne i ((congrArg w.next hj).trans hi.symm)).elim

theorem edges_card (hword : w.IsEvenCycle) : w.edges.card = w.length := by
  unfold edges
  rw [Finset.card_image_of_injective _ (w.edgeAt_injective hword)]
  simp

theorem edge_increasing (hword : w.IsEvenCycle) {e : Edge n} (he : e ∈ w.edges) :
    e.1 < e.2 := by
  obtain ⟨i, rfl⟩ := w.mem_edges.mp he
  have hne : w.vertex (w.next i) ≠ w.vertex i :=
    fun h => w.next_ne i (hword.2 h)
  by_cases h : w.vertex i ≤ w.vertex (w.next i)
  · simpa only [edgeAt, orderedEdge, ite_eq_left h] using lt_of_le_of_ne h hne.symm
  · simpa only [edgeAt, orderedEdge, ite_eq_right h] using lt_of_not_ge h

theorem vertex_mem_of_incident {v : Fin n} {e : Edge n}
    (he : e ∈ w.edges) (hv : Incident v e) : v ∈ w.vertices := by
  obtain ⟨i, rfl⟩ := w.mem_edges.mp he
  rcases (incident_orderedEdge v _ _).mp hv with h | h
  · exact w.mem_vertices.mpr ⟨i, h.symm⟩
  · exact w.mem_vertices.mpr ⟨w.next i, h.symm⟩

private theorem incident_filter (hword : w.IsEvenCycle) (i : Fin w.length) :
    w.edges.filter (Incident (w.vertex i)) = {w.edgeAt i, w.edgeAt (w.next.symm i)} := by
  ext e
  constructor
  · intro he
    obtain ⟨he, hv⟩ := Finset.mem_filter.mp he
    obtain ⟨j, rfl⟩ := w.mem_edges.mp he
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (incident_orderedEdge (w.vertex i) _ _).mp hv with h | h
    · exact Or.inl (congrArg w.edgeAt (hword.2 h).symm)
    · right
      apply congrArg w.edgeAt
      apply w.next.injective
      rw [Equiv.apply_symm_apply]
      exact (hword.2 h).symm
  · intro he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_filter.mpr
        ⟨w.edgeAt_mem i, (incident_orderedEdge _ _ _).mpr (Or.inl rfl)⟩
    · refine Finset.mem_filter.mpr
        ⟨w.edgeAt_mem _, (incident_orderedEdge _ _ _).mpr (Or.inr ?_)⟩
      rw [Equiv.apply_symm_apply]

theorem incident_card (hword : w.IsEvenCycle) {v : Fin n} (hv : v ∈ w.vertices) :
    (w.edges.filter (Incident v)).card = 2 := by
  obtain ⟨i, rfl⟩ := w.mem_vertices.mp hv
  rw [w.incident_filter hword, Finset.card_pair_eq_two_iff]
  intro h
  have hi := congrArg w.next (w.edgeAt_injective hword h)
  rw [Equiv.apply_symm_apply] at hi
  exact w.next_ne i hi

/-- Closing a set under a word's edges puts every vertex of that word on one side. -/
theorem internal_filter_eq_edges_or_empty (S : Finset (Fin n))
    (hclosed : ∀ e ∈ w.edges, e.1 ∈ S ↔ e.2 ∈ S) :
    w.edges.filter (Internal S) = w.edges ∨ w.edges.filter (Internal S) = ∅ := by
  have step (i : Fin w.length) : w.vertex i ∈ S ↔ w.vertex (w.next i) ∈ S := by
    have h := hclosed (w.edgeAt i) (w.edgeAt_mem i)
    by_cases hle : w.vertex i ≤ w.vertex (w.next i)
    · simpa only [edgeAt, orderedEdge, ite_eq_left hle] using h
    · exact (show w.vertex (w.next i) ∈ S ↔ w.vertex i ∈ S by
        simpa only [edgeAt, orderedEdge, ite_eq_right hle] using h).symm
  let first : Fin w.length := ⟨0, by
    change 0 < w.extra + 4
    omega⟩
  have reach : ∀ (a : ℕ) (ha : a < w.length),
      w.vertex ⟨a, ha⟩ ∈ S ↔ w.vertex first ∈ S := by
    intro a
    induction a with
    | zero =>
        intro ha
        exact Iff.rfl
    | succ a ih =>
        intro ha
        have ha' : a < w.length := by omega
        have hnext : w.next ⟨a, ha'⟩ = ⟨a + 1, ha⟩ := by
          apply Fin.ext
          rw [w.val_next]
          exact ite_eq_left ha
        rw [← hnext]
        exact (step ⟨a, ha'⟩).symm.trans (ih ha')
  have sameSide (i : Fin w.length) : w.vertex i ∈ S ↔ w.vertex first ∈ S :=
    reach i.val i.isLt
  by_cases hfirst : w.vertex first ∈ S
  · left
    apply Finset.filter_eq_self.mpr
    intro e he
    obtain ⟨i, rfl⟩ := w.mem_edges.mp he
    exact (internal_orderedEdge S _ _).mpr
      ⟨(sameSide i).mpr hfirst, (sameSide (w.next i)).mpr hfirst⟩
  · right
    apply Finset.filter_eq_empty_iff.mpr
    intro e he hinside
    obtain ⟨i, rfl⟩ := w.mem_edges.mp he
    exact hfirst ((sameSide i).mp ((internal_orderedEdge S _ _).mp hinside).1)

end CycleWord

structure ColoredCycleFamily (n k : ℕ) where
  count : ℕ
  cycle : Fin count → CycleWord n
  color : Fin count → Fin k

namespace ColoredCycleFamily

variable {n k : ℕ} (D : ColoredCycleFamily n k) {G : Finset (Edge n)}

/-- The union is exactly the graph edge set. Pairwise edge-disjointness makes
the union an exact cover, and the word condition makes each cyclic position
within a cycle contribute a different edge. Distinct cycles of the same
color have disjoint vertex sets. -/
def IsDecomposition (G : Finset (Edge n)) : Prop :=
  (∀ i, (D.cycle i).IsEvenCycle) ∧
  (Finset.univ.biUnion fun i => (D.cycle i).edges) = G ∧
  (∀ i j, i ≠ j → Disjoint (D.cycle i).edges (D.cycle j).edges) ∧
  (∀ i j, i ≠ j → D.color i = D.color j →
    Disjoint (D.cycle i).vertices (D.cycle j).vertices)

/-- Checking a supplied family uses finite quantifiers, finset equality and
disjointness, and decidable word tests. -/
instance (G : Finset (Edge n)) : Decidable (D.IsDecomposition G) := by
  unfold IsDecomposition
  infer_instance

theorem mem_graph_iff_existsUnique_cycle (hD : D.IsDecomposition G) (e : Edge n) :
    e ∈ G ↔ ∃! i, e ∈ (D.cycle i).edges := by
  rw [← hD.2.1, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, _, he⟩
    refine ⟨i, he, ?_⟩
    intro j hj
    by_contra hne
    exact (Finset.disjoint_left.mp (hD.2.2.1 j i hne) hj) he
  · rintro ⟨i, he, _⟩
    exact ⟨i, Finset.mem_univ i, he⟩

theorem graph_edge_increasing (hD : D.IsDecomposition G) {e : Edge n} (he : e ∈ G) :
    e.1 < e.2 := by
  obtain ⟨i, hei, _⟩ := (D.mem_graph_iff_existsUnique_cycle hD e).mp he
  exact (D.cycle i).edge_increasing (hD.1 i) hei

def cyclesOfColor (c : Fin k) : Finset (Fin D.count) :=
  Finset.univ.filter fun i => D.color i = c

def colorEdges (c : Fin k) : Finset (Edge n) :=
  (D.cyclesOfColor c).biUnion fun i => (D.cycle i).edges

theorem mem_colorEdges {c : Fin k} {e : Edge n} :
    e ∈ D.colorEdges c ↔ ∃ i, D.color i = c ∧ e ∈ (D.cycle i).edges := by
  simp [colorEdges, cyclesOfColor]

def colorDegree (c : Fin k) (v : Fin n) : ℕ :=
  ((D.colorEdges c).filter (Incident v)).card

theorem colorDegree_eq_zero_or_two (hD : D.IsDecomposition G) (c : Fin k) (v : Fin n) :
    D.colorDegree c v = 0 ∨ D.colorDegree c v = 2 := by
  by_cases hv : ∃ i, D.color i = c ∧ v ∈ (D.cycle i).vertices
  · obtain ⟨i, hic, hiv⟩ := hv
    have hfilter : (D.colorEdges c).filter (Incident v) =
        (D.cycle i).edges.filter (Incident v) := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨he, hinc⟩
        obtain ⟨j, hjc, hje⟩ := D.mem_colorEdges.mp he
        have hjv := (D.cycle j).vertex_mem_of_incident hje hinc
        have hji : j = i := by
          by_contra hne
          have hd := hD.2.2.2 j i hne (hjc.trans hic.symm)
          exact (Finset.disjoint_left.mp hd hjv) hiv
        exact ⟨by simpa only [hji] using hje, hinc⟩
      · rintro ⟨he, hinc⟩
        exact ⟨D.mem_colorEdges.mpr ⟨i, hic, he⟩, hinc⟩
    right
    rw [colorDegree, hfilter]
    exact (D.cycle i).incident_card (hD.1 i) hiv
  · left
    have hempty : (D.colorEdges c).filter (Incident v) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro e he hinc
      obtain ⟨i, hic, hie⟩ := D.mem_colorEdges.mp he
      exact hv ⟨i, hic, (D.cycle i).vertex_mem_of_incident hie hinc⟩
    simp only [colorDegree, hempty, Finset.card_empty]

/-- If no edge of the color crosses the boundary of `S`, each cycle of that
color contributes its full even number of edges or zero. -/
theorem even_internal_colorEdges (hD : D.IsDecomposition G) (c : Fin k)
    (S : Finset (Fin n)) (hclosed : ∀ e ∈ D.colorEdges c, e.1 ∈ S ↔ e.2 ∈ S) :
    Even ((D.colorEdges c).filter (Internal S)).card := by
  have hd : (D.cyclesOfColor c : Set (Fin D.count)).PairwiseDisjoint
      (fun i => (D.cycle i).edges.filter (Internal S)) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro e hei hej
    exact (Finset.disjoint_left.mp (hD.2.2.1 i j hne) (Finset.mem_filter.mp hei).1)
      (Finset.mem_filter.mp hej).1
  unfold colorEdges
  rw [Finset.filter_biUnion, Finset.card_biUnion hd, even_iff_two_dvd]
  apply Finset.dvd_sum
  intro i hi
  have hic : D.color i = c := (Finset.mem_filter.mp hi).2
  have hlocal : ∀ e ∈ (D.cycle i).edges, e.1 ∈ S ↔ e.2 ∈ S :=
    fun e he => hclosed e (D.mem_colorEdges.mpr ⟨i, hic, he⟩)
  rcases (D.cycle i).internal_filter_eq_edges_or_empty S hlocal with hfull | hempty
  · rw [hfull, (D.cycle i).edges_card (hD.1 i)]
    exact (hD.1 i).1.two_dvd
  · simp [hempty]

end ColoredCycleFamily

/-- Existence of a valid family is the semantic predicate. The decidability
instance checks a supplied family. To decide existence by finite enumeration,
one can bound each word length by `n` by vertex injectivity and the number of
words by `G.card / 4` by exact coverage and the minimum length of four. -/
def HasColoredEvenCycleDecomposition {n : ℕ} (G : Finset (Edge n)) (k : ℕ) : Prop :=
  ∃ D : ColoredCycleFamily n k, D.IsDecomposition G

end CycleColoring

end D5.S3.Combinatorics.Graph.EvenCycleDecomposition
