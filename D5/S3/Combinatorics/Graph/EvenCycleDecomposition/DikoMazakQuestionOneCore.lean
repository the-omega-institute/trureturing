/- GID: D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOneCore
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOneCore
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected, mathlib/module/Mathlib.Combinatorics.SimpleGraph.DegreeSum, mathlib/module/Mathlib.Logic.Equiv.Fin.Basic]
   utility: none
   digest: Regular graph witnesses with even edge counts and connectivity after any vertex deletion. -/

import D5.S3.Combinatorics.Graph.EvenCycleDecomposition.CycleColoring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Equiv.Fin.Basic

namespace D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionOneCore

open CycleColoring (Edge Internal orderedEdge)
open scoped BigOperators

inductive Degree where
  | six
  | eight

def Degree.val : Degree → ℕ
  | .six => 6
  | .eight => 8

def Degree.width (d : Degree) : ℕ := 4 * d.val + 6

abbrev Vertex (d : Degree) := Fin (5 * d.width)
abbrev CoreEdge := {e : Edge 5 // e.1 < e.2}
abbrev Index := Fin 5 × Fin 4

/-- Slot zero is assigned to the next center modulo five. -/
def target (g : Index) : Fin 5 :=
  ⟨(g.1.val + g.2.val + 1) % 5, Nat.mod_lt _ (by decide)⟩

private def start (d : Degree) (s : ℕ) : ℕ :=
  if s = 0 then 1 else d.val + 3 + (s - 1) * (d.val + 1)

private def gadgetSize (d : Degree) (s : ℕ) : ℕ :=
  if s = 0 then d.val + 2 else d.val + 1

def center (d : Degree) (i : Fin 5) : Vertex d :=
  finProdFinEquiv (i, ⟨0, by cases d <;> decide⟩)

private def vertex (d : Degree) (g : Index) (a : Fin (gadgetSize d g.2.val)) : Vertex d :=
  finProdFinEquiv (g.1, ⟨start d g.2.val + a.val, by
    have hs := g.2.isLt
    have ha := a.isLt
    by_cases h : g.2.val = 0 <;> cases d <;>
      simp [start, gadgetSize, Degree.val, Degree.width, h] at ha ⊢ <;> omega⟩)

def terminal (d : Degree) (g : Index) : Vertex d :=
  vertex d g ⟨0, by unfold gadgetSize; split <;> omega⟩

def gadget (d : Degree) (g : Index) : Finset (Vertex d) :=
  Finset.univ.image (vertex d g)

def block {d : Degree} (v : Vertex d) : Fin 5 :=
  (finProdFinEquiv.symm v).1

private def offset {d : Degree} (v : Vertex d) : ℕ :=
  (finProdFinEquiv.symm v : Fin 5 × Fin d.width).2.val

private def slot (d : Degree) (v : Vertex d) : ℕ :=
  if offset v < d.val + 3 then 0 else (offset v - (d.val + 3)) / (d.val + 1) + 1

private def label (d : Degree) (v : Vertex d) : ℕ :=
  offset v - start d (slot d v)

@[simp] theorem block_center (d : Degree) (i : Fin 5) : block (center d i) = i := by
  simp [block, center]

@[simp] private theorem offset_center (d : Degree) (i : Fin 5) : offset (center d i) = 0 := by
  simp [offset, center]

@[simp] private theorem block_vertex (d : Degree) (g : Index) (a : Fin (gadgetSize d g.2.val)) :
    block (vertex d g a) = g.1 := by
  simp [block, vertex]

@[simp] private theorem offset_vertex (d : Degree) (g : Index) (a : Fin (gadgetSize d g.2.val)) :
    offset (vertex d g a) = start d g.2.val + a.val := by
  simp [offset, vertex]

@[simp] private theorem slot_vertex (d : Degree) (g : Index) (a : Fin (gadgetSize d g.2.val)) :
    slot d (vertex d g a) = g.2.val := by
  have hs := g.2.isLt
  have ha := a.isLt
  rw [slot, offset_vertex]
  by_cases hz : g.2.val = 0
  · cases d <;> simp [start, gadgetSize, Degree.val, hz] at ha ⊢ <;> omega
  · cases d <;> simp [start, gadgetSize, Degree.val, hz] at ha ⊢ <;>
      split <;> omega

@[simp] private theorem label_vertex (d : Degree) (g : Index) (a : Fin (gadgetSize d g.2.val)) :
    label d (vertex d g a) = a.val := by
  simp [label]

private theorem vertex_injective (d : Degree) (g : Index) : Function.Injective (vertex d g) := by
  intro a b h
  exact Fin.ext (by simpa using congrArg (label d) h)

theorem terminal_mem (d : Degree) (g : Index) : terminal d g ∈ gadget d g :=
  Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩

theorem center_not_mem_gadget (d : Degree) (i : Fin 5) (g : Index) :
    center d i ∉ gadget d g := by
  intro h
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
  have hzero : start d g.2.val + a.val = 0 := by simpa using congrArg offset ha
  unfold start at hzero
  split at hzero <;> omega

/-- Missing internal edges, with the smaller local label first. -/
private def removed (d : Degree) (s a b : ℕ) : Prop :=
  (s = 0 ∧
    ((a % 2 = 0 ∧ b = a + 1) ∨
      (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
      (d.val = 8 ∧ a = 4 ∧ b = 6))) ∨
  (s ≠ 0 ∧ a = 0 ∧ b = 1)

instance (d : Degree) (s a b : ℕ) : Decidable (removed d s a b) := by
  unfold removed
  infer_instance

private def centerLabel (d : Degree) (s a : ℕ) : Prop :=
  (s = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3 ∨ (d.val = 8 ∧ (a = 4 ∨ a = 6)))) ∨
  (s ≠ 0 ∧ a = 1)

instance (d : Degree) (s a : ℕ) : Decidable (centerLabel d s a) := by
  unfold centerLabel
  infer_instance

/-- The external edges in increasing vertex order. -/
private def IsExternal (d : Degree) (e : Edge (5 * d.width)) : Prop :=
  (block e.1).val < (block e.2).val ∧
    offset e.1 ≠ 0 ∧ offset e.2 ≠ 0 ∧ label d e.1 = 0 ∧ label d e.2 = 0 ∧
    ((block e.1).val + slot d e.1 + 1) % 5 = (block e.2).val ∧
    ((block e.2).val + slot d e.2 + 1) % 5 = (block e.1).val

instance (d : Degree) (e : Edge (5 * d.width)) : Decidable (IsExternal d e) := by
  unfold IsExternal
  infer_instance

private def Accepted (d : Degree) (e : Edge (5 * d.width)) : Prop :=
  e.1 < e.2 ∧
    ((block e.1 = block e.2 ∧ offset e.1 ≠ 0 ∧ slot d e.1 = slot d e.2 ∧
        ¬ removed d (slot d e.1) (label d e.1) (label d e.2)) ∨
      (block e.1 = block e.2 ∧ offset e.1 = 0 ∧ offset e.2 ≠ 0 ∧
        centerLabel d (slot d e.2) (label d e.2)) ∨
      IsExternal d e)

instance (d : Degree) (e : Edge (5 * d.width)) : Decidable (Accepted d e) := by
  unfold Accepted
  infer_instance

def edges (d : Degree) : Finset (Edge (5 * d.width)) :=
  Finset.univ.filter (Accepted d)

@[simp] private theorem mem_edges (d : Degree) (e : Edge (5 * d.width)) :
    e ∈ edges d ↔ Accepted d e := by simp [edges]

theorem normalized (d : Degree) {e : Edge (5 * d.width)} (he : e ∈ edges d) :
    e.1 < e.2 := ((mem_edges d e).mp he).1

theorem orderedEdge_comm {n : ℕ} (u v : Fin n) :
    orderedEdge u v = orderedEdge v u := by
  rcases lt_trichotomy u v with h | rfl | h
  · simp [orderedEdge, le_of_lt h, not_le_of_gt h]
  · rfl
  · simp [orderedEdge, le_of_lt h, not_le_of_gt h]

def graph (d : Degree) : SimpleGraph (Vertex d) where
  Adj u v := Accepted d (orderedEdge u v)
  symm := ⟨fun u v huv => orderedEdge_comm u v ▸ huv⟩
  loopless := ⟨fun u h => by
    have hn := h.1
    simp [orderedEdge] at hn⟩

instance (d : Degree) : DecidableRel (graph d).Adj :=
  fun u v => inferInstanceAs (Decidable (Accepted d (orderedEdge u v)))

theorem adj_iff (d : Degree) (u v : Vertex d) :
    (graph d).Adj u v ↔ orderedEdge u v ∈ edges d :=
  (mem_edges d _).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem regular_check (d : Degree) :
    (List.finRange (5 * d.width)).all (fun v =>
      decide (((Finset.univ.filter ((graph d).Adj v)).card) = d.val)) = true := by
  cases d <;> decide +kernel

theorem regular (d : Degree) : (graph d).IsRegularOfDegree d.val := by
  intro v
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  exact of_decide_eq_true (List.all_eq_true.mp (regular_check d) v (List.mem_finRange v))

theorem edgeFinset_card (d : Degree) :
    (graph d).edgeFinset.card = match d with | .six => 450 | .eight => 760 := by
  have h := (graph d).sum_degrees_eq_twice_card_edges
  simp only [(regular d).degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  cases d <;> simp only [Degree.width, Degree.val] at h ⊢ <;> omega

def unordered {n : ℕ} (e : Edge n) : Sym2 (Fin n) :=
  s(e.1, e.2)

@[simp] theorem unordered_orderedEdge {n : ℕ} (u v : Fin n) :
    unordered (orderedEdge u v) = s(u, v) := by
  by_cases h : u ≤ v
  · simp only [orderedEdge, ite_eq_left h, unordered]
  · simpa only [orderedEdge, ite_eq_right h, unordered] using (Sym2.eq_swap (a := v) (b := u))

theorem even_edges (d : Degree) : Even (graph d).edgeFinset.card := by
  rw [edgeFinset_card]
  cases d
  · exact ⟨225, rfl⟩
  · exact ⟨380, rfl⟩

private theorem offset_lt {d : Degree} (v : Vertex d) : offset v < d.width :=
  (finProdFinEquiv.symm v : Fin 5 × Fin d.width).2.isLt

private theorem slot_lt (d : Degree) (v : Vertex d) : slot d v < 4 := by
  have hv := offset_lt v
  unfold slot
  split <;> cases d <;> simp only [Degree.width, Degree.val] at * <;> omega

private theorem offset_vertex_pos (d : Degree) (g : Index) (a : Fin (gadgetSize d g.2.val)) :
    0 < offset (vertex d g a) := by
  rw [offset_vertex]
  unfold start
  split <;> omega

private theorem start_ne_zero (d : Degree) (s : ℕ) : start d s ≠ 0 := by
  unfold start
  split <;> omega

private theorem vertex_val (d : Degree) (g : Index) (a : Fin (gadgetSize d g.2.val)) :
    (vertex d g a).val = start d g.2.val + a.val + d.width * g.1.val := rfl

private theorem center_val (d : Degree) (i : Fin 5) :
    (center d i).val = d.width * i.val := by
  simp [center, finProdFinEquiv]

private theorem coords_injective (d : Degree) {u v : Vertex d}
    (hb : block u = block v) (ho : offset u = offset v) : u = v :=
  finProdFinEquiv.symm.injective (Prod.ext hb (Fin.ext ho))

private theorem center_of_offset_zero (d : Degree) {v : Vertex d} (hv : offset v = 0) :
    center d (block v) = v :=
  coords_injective d (block_center d _) ((offset_center d _).trans hv.symm)

private def indexOf (d : Degree) (v : Vertex d) : Index :=
  (block v, ⟨slot d v, slot_lt d v⟩)

private theorem label_lt (d : Degree) {v : Vertex d} (hv : offset v ≠ 0) :
    label d v < gadgetSize d (slot d v) := by
  unfold label
  by_cases h : offset v < d.val + 3
  · rw [slot, ite_eq_left h]
    simp only [start, gadgetSize, ite_true]
    omega
  · rw [slot, ite_eq_right h]
    simp [start, gadgetSize]
    cases d <;> simp only [Degree.val] at * <;> omega

private theorem start_le_offset (d : Degree) {v : Vertex d} (hv : offset v ≠ 0) :
    start d (slot d v) ≤ offset v := by
  unfold slot
  split <;> simp [start]
  all_goals cases d <;> simp only [Degree.val] at * <;> omega

private theorem vertex_indexOf (d : Degree) (v : Vertex d) (hv : offset v ≠ 0) :
    vertex d (indexOf d v) ⟨label d v, label_lt d hv⟩ = v := by
  apply coords_injective d
  · simp [indexOf]
  · rw [offset_vertex]
    exact Nat.add_sub_of_le (start_le_offset d hv)

theorem mem_gadget_iff (d : Degree) (g : Index) (v : Vertex d) :
    v ∈ gadget d g ↔ offset v ≠ 0 ∧ indexOf d v = g := by
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨(offset_vertex_pos d g a).ne', Prod.ext (by simp [indexOf])
      (Fin.ext (by simp [indexOf]))⟩
  · rintro ⟨hv, hg⟩
    rw [← hg]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, vertex_indexOf d v hv⟩

/-- All internal edge counts are computed on the local label type. -/
private def localEdges (d : Degree) (s : ℕ) : Finset (Edge (gadgetSize d s)) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ ¬ removed d s e.1.val e.2.val

private theorem internalEdges_eq_map (d : Degree) (g : Index) :
    (edges d).filter (Internal (gadget d g)) =
      (localEdges d g.2.val).map
        (Function.Embedding.prodMap
          ⟨vertex d g, vertex_injective d g⟩ ⟨vertex d g, vertex_injective d g⟩) := by
  have ext_iff (a b : Fin (gadgetSize d g.2.val)) :
      Accepted d (vertex d g a, vertex d g b) ↔
        a < b ∧ ¬ removed d g.2.val a.val b.val := by
    have hlt : vertex d g a < vertex d g b ↔ a < b := by
      change (vertex d g a).val < (vertex d g b).val ↔ a.val < b.val
      rw [vertex_val, vertex_val]
      omega
    simp [Accepted, IsExternal, hlt, start_ne_zero]
  ext e
  rcases e with ⟨u, v⟩
  constructor
  · intro h
    obtain ⟨he, hu, hv⟩ := Finset.mem_filter.mp h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_map.mpr
      ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (ext_iff a b).mp ((mem_edges d _).mp he)⟩, rfl⟩
  · intro h
    obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_map.mp h
    change (vertex d g a, vertex d g b) = (u, v) at he
    cases he
    exact Finset.mem_filter.mpr
      ⟨(mem_edges d _).mpr ((ext_iff a b).mpr (Finset.mem_filter.mp hab).2),
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩

theorem internal_card (d : Degree) (g : Index) :
    ((edges d).filter (Internal (gadget d g))).card =
      match d with
      | .six => if g.2.val = 0 then 22 else 20
      | .eight => if g.2.val = 0 then 37 else 35 := by
  rw [internalEdges_eq_map, Finset.card_map]
  have h (d : Degree) :
      (List.finRange 4).all (fun s =>
        decide ((localEdges d s.val).card =
          match d with
          | .six => if s.val = 0 then 22 else 20
          | .eight => if s.val = 0 then 37 else 35)) = true := by
    cases d <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (h d) g.2 (List.mem_finRange g.2))

/-- The slot at center `i` assigned to center `j`. -/
def toward (i j : Fin 5) : Index :=
  (i, ⟨(j.val + 5 - i.val) % 5 - 1, by
    have h := Nat.mod_lt (j.val + 5 - i.val) (by decide : 0 < 5)
    omega⟩)

theorem target_toward (i j : Fin 5) (h : i ≠ j) :
    target (toward i j) = j := by
  have hc : (List.finRange 5).all (fun a => (List.finRange 5).all (fun b =>
    decide (a ≠ b → target (toward a b) = b))) = true := by decide +kernel
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_finRange i)) j
      (List.mem_finRange j)) h

theorem toward_target (g : Index) : toward g.1 (target g) = g := by
  have hc : (List.finRange 5).all (fun i => (List.finRange 4).all (fun s =>
    decide (toward i (target (i, s)) = (i, s)))) = true := by decide +kernel
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp hc g.1 (List.mem_finRange g.1))
      g.2 (List.mem_finRange g.2))

private theorem vertex_val_eq (d : Degree) (v : Vertex d) :
    v.val = offset v + d.width * (block v).val := by
  have h := finProdFinEquiv.apply_symm_apply v
  exact (congrArg Fin.val h).symm

private theorem lt_of_block_lt (d : Degree) {u v : Vertex d}
    (h : (block u).val < (block v).val) : u < v := by
  change u.val < v.val
  rw [vertex_val_eq d u, vertex_val_eq d v]
  have hu := offset_lt u
  cases d <;> simp only [Degree.width, Degree.val] at * <;> omega

private theorem terminal_of_external_endpoint (d : Degree) {v : Vertex d}
    (ho : offset v ≠ 0) (hl : label d v = 0) : terminal d (indexOf d v) = v := by
  have hz : (⟨label d v, label_lt d ho⟩ : Fin (gadgetSize d (slot d v))) =
      ⟨0, by unfold gadgetSize; split <;> omega⟩ := Fin.ext hl
  exact (congrArg (vertex d (indexOf d v)) hz).symm.trans (vertex_indexOf d v ho)

private def externalEdges (d : Degree) : Finset (Edge (5 * d.width)) :=
  (edges d).filter (IsExternal d)

@[simp] private theorem mem_externalEdges (d : Degree) (e : Edge (5 * d.width)) :
    e ∈ externalEdges d ↔ IsExternal d e := by
  rw [externalEdges, Finset.mem_filter, mem_edges]
  exact ⟨And.right, fun h => ⟨⟨lt_of_block_lt d h.1, Or.inr (Or.inr h)⟩, h⟩⟩

private def k5Edges : Finset (Edge 5) := Finset.univ.filter fun e => e.1 < e.2

private def liftExternal (d : Degree) (e : Edge 5) : Edge (5 * d.width) :=
  (terminal d (toward e.1 e.2), terminal d (toward e.2 e.1))

private def projectExternal {d : Degree} (e : Edge (5 * d.width)) : Edge 5 :=
  (block e.1, block e.2)

private theorem project_liftExternal (d : Degree) (e : Edge 5) :
    projectExternal (liftExternal d e) = e := by
  rcases e with ⟨i, j⟩
  simp [projectExternal, liftExternal, terminal, toward]

private theorem liftExternal_mem (d : Degree) (e : Edge 5) (he : e ∈ k5Edges) :
    liftExternal d e ∈ externalEdges d := by
  obtain ⟨i, j⟩ := e
  have hlt : i < j := (Finset.mem_filter.mp he).2
  rw [mem_externalEdges]
  unfold IsExternal liftExternal terminal
  simp only [block_vertex, slot_vertex, label_vertex]
  refine ⟨hlt, (offset_vertex_pos d _ _).ne', (offset_vertex_pos d _ _).ne',
    trivial, trivial, ?_, ?_⟩
  · exact congrArg Fin.val (target_toward i j (ne_of_lt hlt))
  · exact congrArg Fin.val (target_toward j i (ne_of_gt hlt))

private theorem indexOf_external (d : Degree) {u v : Vertex d}
    (h : ((block u).val + slot d u + 1) % 5 = (block v).val) :
    toward (block u) (block v) = indexOf d u := by
  have heq : target (indexOf d u) = block v := Fin.ext h
  have ht := toward_target (indexOf d u)
  rw [heq] at ht
  exact ht

private theorem lift_projectExternal (d : Degree) (e : Edge (5 * d.width))
    (he : e ∈ externalEdges d) : liftExternal d (projectExternal e) = e := by
  obtain ⟨u, v⟩ := e
  obtain ⟨_, hu, hv, hlu, hlv, htu, htv⟩ := (mem_externalEdges d _).mp he
  apply Prod.ext
  · change terminal d (toward (block u) (block v)) = u
    rw [indexOf_external d htu]
    exact terminal_of_external_endpoint d hu hlu
  · change terminal d (toward (block v) (block u)) = v
    rw [indexOf_external d htv]
    exact terminal_of_external_endpoint d hv hlv

def external (d : Degree) : CoreEdge ↪ Edge (5 * d.width) where
  toFun e := liftExternal d e.val
  inj' := by
    intro e f h
    change liftExternal d e.val = liftExternal d f.val at h
    apply Subtype.ext
    simpa only [project_liftExternal] using congrArg (projectExternal (d := d)) h

private theorem external_mem_externalEdges (d : Degree) (e : CoreEdge) :
    external d e ∈ externalEdges d :=
  liftExternal_mem d e.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩)

theorem external_mem (d : Degree) (e : CoreEdge) :
    external d e ∈ edges d :=
  Finset.filter_subset _ _ (external_mem_externalEdges d e)

private theorem external_repr {d : Degree} {e : Edge (5 * d.width)} (h : IsExternal d e) :
    ∃ x : CoreEdge, external d x = e := by
  have hm := (mem_externalEdges d e).mpr h
  exact ⟨⟨projectExternal e, h.1⟩, lift_projectExternal d e hm⟩

theorem edge_cases {d : Degree} {e : Edge (5 * d.width)} (he : e ∈ edges d) :
    (∃ g : Index, Internal (gadget d g) e) ∨
      (∃ g : Index, e.1 = center d g.1 ∧ e.2 ∈ gadget d g) ∨
      (∃ x : CoreEdge, external d x = e) := by
  rcases ((mem_edges d e).mp he).2 with ⟨hb, ho, hs, _⟩ | ⟨hb, ho, hp, _⟩ | hx
  · have hi : indexOf d e.1 = indexOf d e.2 := Prod.ext hb (Fin.ext hs)
    have hp : offset e.2 ≠ 0 := by
      intro hz
      have hcenter : center d (block e.1) = e.2 := by
        rw [hb]
        exact center_of_offset_zero d hz
      have hlt : vertex d (indexOf d e.1) ⟨label d e.1, label_lt d ho⟩ <
          center d (block e.1) := by
        calc
          vertex d (indexOf d e.1) ⟨label d e.1, label_lt d ho⟩ = e.1 :=
            vertex_indexOf d e.1 ho
          _ < e.2 := normalized d he
          _ = center d (block e.1) := hcenter.symm
      have hlt' : (vertex d (indexOf d e.1) ⟨label d e.1, label_lt d ho⟩).val <
          (center d (block e.1)).val := hlt
      rw [vertex_val, center_val] at hlt'
      change start d (slot d e.1) + label d e.1 + d.width * (block e.1).val <
        d.width * (block e.1).val at hlt'
      omega
    exact Or.inl ⟨indexOf d e.1, (mem_gadget_iff d _ _).mpr ⟨ho, rfl⟩,
      (mem_gadget_iff d _ _).mpr ⟨hp, hi.symm⟩⟩
  · refine Or.inr (Or.inl ⟨indexOf d e.2, ?_, (mem_gadget_iff d _ _).mpr ⟨hp, rfl⟩⟩)
    change e.1 = center d (block e.2)
    rw [← hb]
    exact (center_of_offset_zero d ho).symm
  · exact Or.inr (Or.inr (external_repr hx))

private def blockRotation (k : Fin 5) : Fin 5 ≃ Fin 5 where
  toFun i := ⟨(i.val + k.val) % 5, by omega⟩
  invFun i := ⟨(i.val + 5 - k.val) % 5, by omega⟩
  left_inv i := Fin.ext (by
    change (((i.val + k.val) % 5 + 5 - k.val) % 5) = i.val
    have := i.isLt
    have := k.isLt
    omega)
  right_inv i := Fin.ext (by
    change (((i.val + 5 - k.val) % 5 + k.val) % 5) = i.val
    have := i.isLt
    have := k.isLt
    omega)

private def rotateVertex (d : Degree) (k : Fin 5) : Vertex d ≃ Vertex d :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (blockRotation k) (Equiv.refl (Fin d.width))).trans finProdFinEquiv)

@[simp] private theorem block_rotate (d : Degree) (k : Fin 5) (v : Vertex d) :
    block (rotateVertex d k v) = blockRotation k (block v) := by
  simp [block, rotateVertex]

@[simp] private theorem offset_rotate (d : Degree) (k : Fin 5) (v : Vertex d) :
    offset (rotateVertex d k v) = offset v := by
  simp [offset, rotateVertex]

@[simp] private theorem slot_rotate (d : Degree) (k : Fin 5) (v : Vertex d) :
    slot d (rotateVertex d k v) = slot d v := by
  simp [slot]

@[simp] private theorem label_rotate (d : Degree) (k : Fin 5) (v : Vertex d) :
    label d (rotateVertex d k v) = label d v := by
  simp [label]

private theorem lt_iff_offset_lt (d : Degree) {u v : Vertex d} (hb : block u = block v) :
    u < v ↔ offset u < offset v := by
  change u.val < v.val ↔ _
  rw [vertex_val_eq d u, vertex_val_eq d v, hb, Nat.add_lt_add_iff_right]

private theorem adj_same_block_of_le (d : Degree) {u v : Vertex d}
    (hb : block u = block v) (h : u ≤ v) :
    (graph d).Adj u v ↔
      offset u < offset v ∧
        ((offset u ≠ 0 ∧ slot d u = slot d v ∧
            ¬ removed d (slot d u) (label d u) (label d v)) ∨
          (offset u = 0 ∧ offset v ≠ 0 ∧ centerLabel d (slot d v) (label d v))) := by
  change Accepted d (orderedEdge u v) ↔ _
  rw [orderedEdge, ite_eq_left h]
  simp [Accepted, IsExternal, hb, lt_iff_offset_lt d hb]

/-- External adjacency is independent of the order used to store an edge. -/
private def ExternalPair (d : Degree) (u v : Vertex d) : Prop :=
  offset u ≠ 0 ∧ offset v ≠ 0 ∧ label d u = 0 ∧ label d v = 0 ∧
    ((block u).val + slot d u + 1) % 5 = (block v).val ∧
    ((block v).val + slot d v + 1) % 5 = (block u).val

private theorem externalPair_comm (d : Degree) (u v : Vertex d) :
    ExternalPair d u v ↔ ExternalPair d v u := by
  constructor <;> rintro ⟨hu, hv, hlu, hlv, htu, htv⟩ <;> exact ⟨hv, hu, hlv, hlu, htv, htu⟩

private theorem adj_different_blocks (d : Degree) {u v : Vertex d} (hb : block u ≠ block v) :
    (graph d).Adj u v ↔ ExternalPair d u v := by
  have sorted (a b : Vertex d) (hab : (block a).val < (block b).val) :
      (graph d).Adj a b ↔ ExternalPair d a b := by
    have h := lt_of_block_lt d hab
    have hne : block a ≠ block b := fun he => (Nat.ne_of_lt hab) (congrArg Fin.val he)
    change Accepted d (orderedEdge a b) ↔ _
    rw [orderedEdge, ite_eq_left (le_of_lt h)]
    simp [Accepted, IsExternal, h, hne, hab, ExternalPair]
  have hne : (block u).val ≠ (block v).val := fun h => hb (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact sorted u v h
  · exact ((graph d).adj_comm u v).trans ((sorted v u h).trans (externalPair_comm d v u))

private theorem target_rotate_iff (k a b : Fin 5) (s : ℕ) :
    ((blockRotation k a).val + s + 1) % 5 = (blockRotation k b).val ↔
      (a.val + s + 1) % 5 = b.val := by
  change (((a.val + k.val) % 5 + s + 1) % 5 = (b.val + k.val) % 5) ↔ _
  have := a.isLt
  have := b.isLt
  omega

private theorem adj_rotate (d : Degree) (k : Fin 5) (u v : Vertex d) :
    (graph d).Adj (rotateVertex d k u) (rotateVertex d k v) ↔ (graph d).Adj u v := by
  by_cases hb : block u = block v
  · have rotatedBlock (a b : Vertex d) (h : block a = block b) :
        block (rotateVertex d k a) = block (rotateVertex d k b) := by simp [h]
    have sorted (a b : Vertex d) (he : block a = block b) (hab : a ≤ b) :
        (graph d).Adj (rotateVertex d k a) (rotateVertex d k b) ↔ (graph d).Adj a b := by
      have hr := rotatedBlock a b he
      have hle : rotateVertex d k a ≤ rotateVertex d k b := by
        rw [← not_lt, lt_iff_offset_lt d hr.symm, offset_rotate, offset_rotate,
          ← lt_iff_offset_lt d he.symm]
        exact not_lt_of_ge hab
      rw [adj_same_block_of_le d hr hle, adj_same_block_of_le d he hab]
      simp only [offset_rotate, slot_rotate, label_rotate]
    rcases le_total u v with h | h
    · exact sorted u v hb h
    · rw [(graph d).adj_comm (rotateVertex d k u) (rotateVertex d k v), (graph d).adj_comm u v]
      exact sorted v u hb.symm h
  · have hr : block (rotateVertex d k u) ≠ block (rotateVertex d k v) := by
      intro he
      rw [block_rotate, block_rotate] at he
      exact hb ((blockRotation k).injective he)
    rw [adj_different_blocks d hr, adj_different_blocks d hb]
    simp only [ExternalPair, offset_rotate, label_rotate, slot_rotate, block_rotate,
      target_rotate_iff]

private def rotationIso (d : Degree) (k : Fin 5) : graph d ≃g graph d where
  toEquiv := rotateVertex d k
  map_rel_iff' := adj_rotate d k _ _

/-- Breadth-first trees stored as arrays of parent plus vertex count times depth.
For each offset, the accompanying table chooses a tree and a leaf in that
tree with the same offset. Rotating that leaf to the deleted vertex supplies
the certificate. The arrays are checked against the actual graph below. -/
private def bfsData : Degree → Array (Array ℕ) × Array (ℕ × ℕ)
  | .six =>
    (#[
      #[904, 653, 905, 905, 751, 751, 751, 751, 751, 1576, 1811, 1659, 1659, 1659, 1659,
        1659, 1749, 1968, 1816, 1816, 1816, 1816, 1816, 1621, 1825, 1673, 1673, 1673, 1673, 1673,
        30, 334, 180, 180, 180, 332, 332, 332, 332, 491, 180, 340, 340, 340, 340,
        340, 498, 180, 347, 347, 347, 347, 347, 505, 180, 354, 354, 354, 354, 354,
        984, 1264, 1110, 1110, 1110, 1262, 1262, 1262, 1262, 1421, 1110, 1270, 1270, 1270, 1270,
        1270, 1428, 1110, 1277, 1277, 1277, 1277, 1277, 481, 835, 683, 683, 683, 683, 683,
        1157, 1444, 1290, 1290, 1290, 1442, 1442, 1442, 1442, 1601, 1290, 1450, 1450, 1450, 1450,
        1450, 639, 1008, 856, 856, 856, 856, 856, 1411, 1290, 1464, 1464, 1464, 1464, 1464,
        1180, 1474, 1320, 1320, 1320, 1472, 1472, 1472, 1472, 646, 1031, 879, 879, 879, 879,
        879, 1569, 1320, 1487, 1487, 1487, 1487, 1487, 1591, 1320, 1494, 1494, 1494, 1494, 1494],
      #[0, 304, 150, 150, 150, 302, 302, 302, 302, 2476, 150, 2559, 2559, 2559, 2559,
        2559, 468, 150, 317, 317, 317, 317, 317, 475, 150, 324, 324, 324, 324, 324,
        954, 1234, 1080, 1080, 1080, 1232, 1232, 1232, 1232, 1391, 1080, 1240, 1240, 1240, 1240,
        1240, 1398, 1080, 1247, 1247, 1247, 1247, 1247, 451, 805, 653, 653, 653, 653, 653,
        1884, 1763, 2010, 2010, 1861, 1861, 1861, 1861, 1861, 1636, 1871, 1719, 1719, 1719, 1719,
        1719, 2328, 2010, 2177, 2177, 2177, 2177, 2177, 1381, 1735, 1583, 1583, 1583, 1583, 1583,
        1150, 1444, 1290, 1290, 1290, 1442, 1442, 1442, 1442, 616, 1001, 849, 849, 849, 849,
        849, 1539, 1290, 1457, 1457, 1457, 1457, 1457, 1615, 1290, 1464, 1464, 1464, 1464, 1464,
        1024, 623, 1025, 1025, 871, 871, 871, 871, 871, 1481, 1170, 1330, 1330, 1330, 1330,
        1330, 1488, 1170, 1337, 1337, 1337, 1337, 1337, 1495, 1170, 1344, 1344, 1344, 1344, 1344]
    ], #[
      (0, 0), (1, 3), (0, 0), (0, 0), (1, 2), (0, 1), (0, 0), (0, 0), (0, 0), (1, 4),
      (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 4), (0, 0), (0, 4), (0, 0),
      (0, 0), (0, 0), (0, 0), (0, 3), (0, 0), (0, 3), (0, 0), (0, 0), (0, 0), (0, 0)
    ])
  | .eight =>
    (#[
      #[1144, 827, 1145, 1145, 951, 951, 951, 951, 951, 951, 951, 1996, 2293, 2101, 2101,
        2101, 2101, 2101, 2101, 2101, 2215, 2492, 2300, 2300, 2300, 2300, 2300, 2300, 2300, 2053,
        2311, 2119, 2119, 2119, 2119, 2119, 2119, 2119, 38, 422, 228, 228, 228, 228, 420,
        228, 420, 420, 420, 621, 228, 430, 430, 430, 430, 430, 430, 430, 630, 228,
        439, 439, 439, 439, 439, 439, 439, 639, 228, 448, 448, 448, 448, 448, 448,
        448, 1246, 1600, 1406, 1406, 1406, 1406, 1598, 1406, 1598, 1598, 1598, 1799, 1406, 1608,
        1608, 1608, 1608, 1608, 1608, 1608, 1808, 1406, 1617, 1617, 1617, 1617, 1617, 1617, 1617,
        609, 1057, 865, 865, 865, 865, 865, 865, 865, 1465, 1828, 1634, 1634, 1634, 1634,
        1826, 1634, 1826, 1826, 1826, 2027, 1634, 1836, 1836, 1836, 1836, 1836, 1836, 1836, 809,
        1276, 1084, 1084, 1084, 1084, 1084, 1084, 1084, 1787, 1634, 1854, 1854, 1854, 1854, 1854,
        1854, 1854, 1494, 1866, 1672, 1672, 1672, 1672, 1864, 1672, 1864, 1864, 1864, 818, 1305,
        1113, 1113, 1113, 1113, 1113, 1113, 1113, 1987, 1672, 1883, 1883, 1883, 1883, 1883, 1883,
        1883, 2015, 1672, 1892, 1892, 1892, 1892, 1892, 1892, 1892],
      #[0, 384, 190, 190, 190, 190, 382, 190, 382, 382, 382, 3136, 190, 3241, 3241,
        3241, 3241, 3241, 3241, 3241, 592, 190, 401, 401, 401, 401, 401, 401, 401, 601,
        190, 410, 410, 410, 410, 410, 410, 410, 1208, 1562, 1368, 1368, 1368, 1368, 1560,
        1368, 1560, 1560, 1560, 1761, 1368, 1570, 1570, 1570, 1570, 1570, 1570, 1570, 1770, 1368,
        1579, 1579, 1579, 1579, 1579, 1579, 1579, 571, 1019, 827, 827, 827, 827, 827, 827,
        827, 2386, 2233, 2546, 2546, 2357, 2357, 2357, 2357, 2357, 2357, 2357, 2072, 2369, 2177,
        2177, 2177, 2177, 2177, 2177, 2177, 2948, 2546, 2757, 2757, 2757, 2757, 2757, 2757, 2757,
        1749, 2197, 2005, 2005, 2005, 2005, 2005, 2005, 2005, 1456, 1828, 1634, 1634, 1634, 1634,
        1826, 1634, 1826, 1826, 1826, 780, 1267, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1949,
        1634, 1845, 1845, 1845, 1845, 1845, 1845, 1845, 2045, 1634, 1854, 1854, 1854, 1854, 1854,
        1854, 1854, 1296, 789, 1297, 1297, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1875, 1482,
        1684, 1684, 1684, 1684, 1684, 1684, 1684, 1884, 1482, 1693, 1693, 1693, 1693, 1693, 1693,
        1693, 1893, 1482, 1702, 1702, 1702, 1702, 1702, 1702, 1702]
    ], #[
      (0, 0), (1, 3), (0, 0), (0, 0), (1, 2), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0),
      (0, 0), (1, 4), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
      (0, 4), (0, 0), (0, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 3),
      (0, 0), (0, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
    ])

private def baseTree (d : Degree) (t : Fin 2) : Array ℕ :=
  (bfsData d).1[t.val]?.getD #[]

private def baseRoot (d : Degree) (t : Fin 2) : Vertex d :=
  center d (if t.val = 0 then 1 else 0)

private def baseEntry (d : Degree) (t : Fin 2) (v : Vertex d) : ℕ :=
  (baseTree d t)[v.val]?.getD 0

private def baseRank (d : Degree) (t : Fin 2) (v : Vertex d) : ℕ :=
  baseEntry d t v / (5 * d.width)

private def baseParent (d : Degree) (t : Fin 2) (v : Vertex d) : Vertex d :=
  ⟨baseEntry d t v % (5 * d.width), Nat.mod_lt _ (by cases d <;> decide)⟩

private def baseChoice (d : Degree) (o : Fin d.width) : ℕ × ℕ :=
  (bfsData d).2[o.val]?.getD (0, 0)

private def leafTree (d : Degree) (o : Fin d.width) : Fin 2 :=
  Fin.ofNat 2 (baseChoice d o).1

private def baseLeaf (d : Degree) (o : Fin d.width) : Vertex d :=
  finProdFinEquiv (Fin.ofNat 5 (baseChoice d o).2, o)

private def baseStep (d : Degree) (t : Fin 2) (v : Vertex d) : Prop :=
  let p := baseParent d t v
  v ≠ baseRoot d t → (graph d).Adj v p ∧ baseRank d t p < baseRank d t v

private instance (d : Degree) (t : Fin 2) (v : Vertex d) : Decidable (baseStep d t v) := by
  unfold baseStep
  dsimp only
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseTree_checks (d : Degree) :
    (List.finRange 2).all (fun t =>
      (List.finRange (5 * d.width)).all (fun v => decide (baseStep d t v))) = true := by
  cases d <;> decide +kernel

private def offsetFin {d : Degree} (v : Vertex d) : Fin d.width :=
  (finProdFinEquiv.symm v : Fin 5 × Fin d.width).2

@[simp] private theorem offsetFin_baseLeaf (d : Degree) (o : Fin d.width) :
    offsetFin (baseLeaf d o) = o := by
  simp [offsetFin, baseLeaf]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem baseLeaf_root_checks (d : Degree) :
    (List.finRange d.width).all (fun o =>
      decide (baseRoot d (leafTree d o) ≠ baseLeaf d o)) = true := by
  cases d <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Scan the parent image once per tree. A parent can coincide only with the
chosen leaf at its own offset. -/
private theorem baseLeaf_parent_checks (d : Degree) :
    (List.finRange 2).all (fun t =>
      (List.finRange (5 * d.width)).all (fun v =>
        let p := baseParent d t v
        let o := offsetFin p
        decide (v ≠ baseRoot d t → leafTree d o = t → baseLeaf d o ≠ p))) = true := by
  cases d <;> decide +kernel

private theorem baseLeaf_not_parent (d : Degree) (o : Fin d.width) (v : Vertex d)
    (hv : v ≠ baseRoot d (leafTree d o)) :
    baseParent d (leafTree d o) v ≠ baseLeaf d o := by
  let t := leafTree d o
  have ht := List.all_eq_true.mp (baseLeaf_parent_checks d) t (List.mem_finRange t)
  have h := of_decide_eq_true (List.all_eq_true.mp ht v (List.mem_finRange v))
  intro hp
  change v ≠ baseRoot d t → leafTree d (offsetFin (baseParent d t v)) = t →
    baseLeaf d (offsetFin (baseParent d t v)) ≠ baseParent d t v at h
  rw [hp, offsetFin_baseLeaf] at h
  exact h hv rfl rfl

/-- A parent of strictly smaller height gives a walk to the root in the induced graph. -/
private theorem height_sound {V : Type} (G : SimpleGraph V) (r z : V)
    (hz : z ≠ r) (height : V → ℕ) (p : V → V)
    (h : ∀ v, v ≠ r → v ≠ z → p v ≠ r ∧ G.Adj v (p v) ∧ height (p v) < height v) :
    (G.induce {v | v ≠ r}).Connected := by
  let H := G.induce {v | v ≠ r}
  let base : {v // v ≠ r} := ⟨z, hz⟩
  have reach (n : ℕ) : ∀ v : {v // v ≠ r}, height v.val = n → H.Reachable v base := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases hvz : v.val = z
      · have he : v = base := Subtype.ext hvz
        subst v
        exact SimpleGraph.Reachable.rfl
      · obtain ⟨hp, ha, hlt⟩ := h v.val v.property hvz
        let q : {v // v ≠ r} := ⟨p v.val, hp⟩
        have hadj : H.Adj v q := ha
        exact hadj.reachable.trans (ih _ (hv ▸ hlt) q rfl)
  apply (H.connected_iff_exists_forall_reachable).mpr
  exact ⟨base, fun v => (reach _ v rfl).symm⟩

private theorem connected_delete_baseLeaf (d : Degree) (o : Fin d.width) :
    ((graph d).induce {v | v ≠ baseLeaf d o}).Connected := by
  let t := leafTree d o
  let r := baseLeaf d o
  have hroot := of_decide_eq_true
    (List.all_eq_true.mp (baseLeaf_root_checks d) o (List.mem_finRange o))
  have hsteps := List.all_eq_true.mp (baseTree_checks d) t (List.mem_finRange t)
  refine height_sound (graph d) r (baseRoot d t) hroot (baseRank d t) (baseParent d t) ?_
  intro v _ hv
  have hstep := of_decide_eq_true (List.all_eq_true.mp hsteps v (List.mem_finRange v))
  exact ⟨baseLeaf_not_parent d o v hv, hstep hv⟩

theorem connected_delete (d : Degree) (r : Vertex d) :
    ((graph d).induce {v | v ≠ r}).Connected := by
  let o := offsetFin r
  let leaf := baseLeaf d o
  let k : Fin 5 := ⟨((block r).val + 5 - (block leaf).val) % 5, by omega⟩
  let e := rotationIso d k
  have her : e leaf = r := by
    change rotateVertex d k leaf = r
    apply coords_injective d
    · rw [block_rotate]
      apply Fin.ext
      change ((block leaf).val + (((block r).val + 5 - (block leaf).val) % 5)) % 5 =
        (block r).val
      have := (block r).isLt
      have := (block leaf).isLt
      omega
    · rw [offset_rotate]
      simp [leaf, baseLeaf, offset, o, offsetFin]
  have hbij : Set.BijOn e {v | v ≠ leaf} {v | v ≠ r} := by
    refine ⟨?_, e.injective.injOn, ?_⟩
    · intro v hv
      change e v ≠ r
      rw [← her]
      exact fun h => hv (e.injective h)
    · intro w hw
      obtain ⟨v, rfl⟩ := e.surjective w
      refine ⟨v, ?_, rfl⟩
      intro h
      exact hw (h ▸ her)
  exact (e.induce hbij).connected_iff.mp (connected_delete_baseLeaf d o)

end D5.S3.Combinatorics.Graph.EvenCycleDecomposition.DikoMazakQuestionOneCore
