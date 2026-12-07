/- GID: D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.upperFamily_isDecomposition; instance=D5/S3/Combinatorics/Graph/EvenCycleDecomposition/PetersenExpansion.upperCertificateOK_checked
   digest: The triangle expansion of Petersen, its seven-vertex edge gadgets and a checked five-color certificate. -/

import Lean
import Mathlib

namespace D5.S3.Combinatorics.Graph.EvenCycleDecomposition

/-!
Finite data for the degree-six witness to Diko–Mazák Question 2 (arXiv:2611.41240v1).
The base uses the audit labels minus one. Gadget indices follow the base edge list.
-/

namespace PetersenExpansion.Data

def baseVertex (v : Fin 12) : Fin 138 :=
  ⟨v.val, Nat.lt_trans v.isLt (by decide)⟩

def gadgetVertex (k : Fin 18) (v : Fin 7) : Fin 138 :=
  ⟨12 + 7 * k.val + v.val, by
    have hk := k.isLt
    have hv := v.isLt
    omega⟩

/-- Base edges in lexicographic order. -/
def baseEdges : List (Fin 12 × Fin 12) :=
  [(0, 1), (0, 5), (0, 9), (1, 2), (1, 6), (2, 3), (2, 7),
   (3, 8), (3, 10), (4, 6), (4, 7), (4, 11), (5, 7), (5, 8),
   (6, 8), (9, 10), (9, 11), (10, 11)]

/-- All graph edges with increasing endpoints, in lexicographic order. -/
def edges : List (Fin 138 × Fin 138) :=
  [(0, 1), (0, 5), (0, 9), (0, 12), (0, 19), (0, 26), (1, 2),
   (1, 6), (1, 13), (1, 33), (1, 40), (2, 3), (2, 7), (2, 34),
   (2, 47), (2, 54), (3, 8), (3, 10), (3, 48), (3, 61), (3, 68),
   (4, 6), (4, 7), (4, 11), (4, 75), (4, 82), (4, 89), (5, 7),
   (5, 8), (5, 20), (5, 96), (5, 103), (6, 8), (6, 41), (6, 76),
   (6, 110), (7, 55), (7, 83), (7, 97), (8, 62), (8, 104), (8, 111)] ++
  [(9, 10), (9, 11), (9, 27), (9, 117), (9, 124), (10, 11), (10, 69),
   (10, 118), (10, 131), (11, 90), (11, 125), (11, 132), (12, 14), (12, 15),
   (12, 16), (12, 17), (12, 18), (13, 14), (13, 15), (13, 16), (13, 17),
   (13, 18), (14, 15), (14, 16), (14, 17), (14, 18), (15, 16), (15, 17),
   (15, 18), (16, 17), (16, 18), (17, 18), (19, 21), (19, 22), (19, 23),
   (19, 24), (19, 25), (20, 21), (20, 22), (20, 23), (20, 24), (20, 25)] ++
  [(21, 22), (21, 23), (21, 24), (21, 25), (22, 23), (22, 24), (22, 25),
   (23, 24), (23, 25), (24, 25), (26, 28), (26, 29), (26, 30), (26, 31),
   (26, 32), (27, 28), (27, 29), (27, 30), (27, 31), (27, 32), (28, 29),
   (28, 30), (28, 31), (28, 32), (29, 30), (29, 31), (29, 32), (30, 31),
   (30, 32), (31, 32), (33, 35), (33, 36), (33, 37), (33, 38), (33, 39),
   (34, 35), (34, 36), (34, 37), (34, 38), (34, 39), (35, 36), (35, 37)] ++
  [(35, 38), (35, 39), (36, 37), (36, 38), (36, 39), (37, 38), (37, 39),
   (38, 39), (40, 42), (40, 43), (40, 44), (40, 45), (40, 46), (41, 42),
   (41, 43), (41, 44), (41, 45), (41, 46), (42, 43), (42, 44), (42, 45),
   (42, 46), (43, 44), (43, 45), (43, 46), (44, 45), (44, 46), (45, 46),
   (47, 49), (47, 50), (47, 51), (47, 52), (47, 53), (48, 49), (48, 50),
   (48, 51), (48, 52), (48, 53), (49, 50), (49, 51), (49, 52), (49, 53)] ++
  [(50, 51), (50, 52), (50, 53), (51, 52), (51, 53), (52, 53), (54, 56),
   (54, 57), (54, 58), (54, 59), (54, 60), (55, 56), (55, 57), (55, 58),
   (55, 59), (55, 60), (56, 57), (56, 58), (56, 59), (56, 60), (57, 58),
   (57, 59), (57, 60), (58, 59), (58, 60), (59, 60), (61, 63), (61, 64),
   (61, 65), (61, 66), (61, 67), (62, 63), (62, 64), (62, 65), (62, 66),
   (62, 67), (63, 64), (63, 65), (63, 66), (63, 67), (64, 65), (64, 66)] ++
  [(64, 67), (65, 66), (65, 67), (66, 67), (68, 70), (68, 71), (68, 72),
   (68, 73), (68, 74), (69, 70), (69, 71), (69, 72), (69, 73), (69, 74),
   (70, 71), (70, 72), (70, 73), (70, 74), (71, 72), (71, 73), (71, 74),
   (72, 73), (72, 74), (73, 74), (75, 77), (75, 78), (75, 79), (75, 80),
   (75, 81), (76, 77), (76, 78), (76, 79), (76, 80), (76, 81), (77, 78),
   (77, 79), (77, 80), (77, 81), (78, 79), (78, 80), (78, 81), (79, 80)] ++
  [(79, 81), (80, 81), (82, 84), (82, 85), (82, 86), (82, 87), (82, 88),
   (83, 84), (83, 85), (83, 86), (83, 87), (83, 88), (84, 85), (84, 86),
   (84, 87), (84, 88), (85, 86), (85, 87), (85, 88), (86, 87), (86, 88),
   (87, 88), (89, 91), (89, 92), (89, 93), (89, 94), (89, 95), (90, 91),
   (90, 92), (90, 93), (90, 94), (90, 95), (91, 92), (91, 93), (91, 94),
   (91, 95), (92, 93), (92, 94), (92, 95), (93, 94), (93, 95), (94, 95)] ++
  [(96, 98), (96, 99), (96, 100), (96, 101), (96, 102), (97, 98), (97, 99),
   (97, 100), (97, 101), (97, 102), (98, 99), (98, 100), (98, 101), (98, 102),
   (99, 100), (99, 101), (99, 102), (100, 101), (100, 102), (101, 102), (103, 105),
   (103, 106), (103, 107), (103, 108), (103, 109), (104, 105), (104, 106), (104, 107),
   (104, 108), (104, 109), (105, 106), (105, 107), (105, 108), (105, 109), (106, 107),
   (106, 108), (106, 109), (107, 108), (107, 109), (108, 109), (110, 112), (110, 113)] ++
  [(110, 114), (110, 115), (110, 116), (111, 112), (111, 113), (111, 114), (111, 115),
   (111, 116), (112, 113), (112, 114), (112, 115), (112, 116), (113, 114), (113, 115),
   (113, 116), (114, 115), (114, 116), (115, 116), (117, 119), (117, 120), (117, 121),
   (117, 122), (117, 123), (118, 119), (118, 120), (118, 121), (118, 122), (118, 123),
   (119, 120), (119, 121), (119, 122), (119, 123), (120, 121), (120, 122), (120, 123),
   (121, 122), (121, 123), (122, 123), (124, 126), (124, 127), (124, 128), (124, 129)] ++
  [(124, 130), (125, 126), (125, 127), (125, 128), (125, 129), (125, 130), (126, 127),
   (126, 128), (126, 129), (126, 130), (127, 128), (127, 129), (127, 130), (128, 129),
   (128, 130), (129, 130), (131, 133), (131, 134), (131, 135), (131, 136), (131, 137),
   (132, 133), (132, 134), (132, 135), (132, 136), (132, 137), (133, 134), (133, 135),
   (133, 136), (133, 137), (134, 135), (134, 136), (134, 137), (135, 136), (135, 137),
   (136, 137)]

/-- Lifted cycles in audit order, followed by three cycles per gadget in block order.
Each cycle closes from its last vertex to its first. -/
def upperCycles : List (Fin 5 × List (Fin 138)) := [
  (0, [9, 0, 1, 2, 3, 10]),
  (1, [9, 27, 28, 26, 0, 19, 21, 20, 5, 7, 2, 34, 35, 33, 1, 6, 4, 11]),
  (2, [10, 69, 70, 68, 3, 8, 5, 96, 98, 97, 7, 4, 89, 91, 90, 11]),
  (3, [0, 12, 14, 13, 1, 40, 42, 41, 6, 8, 104, 105, 103, 5]),
  (3, [9, 117, 119, 118, 10, 131, 133, 132, 11, 125, 126, 124]),
  (4, [2, 47, 49, 48, 3, 61, 63, 62, 8, 111, 112, 110, 6, 76, 77, 75, 4, 82, 84, 83, 7, 55, 56,
    54]),

  (0, [12, 15, 13, 16, 17, 18]),
  (1, [12, 16, 14, 18, 15, 17]),
  (2, [13, 17, 14, 15, 16, 18]),
  (0, [19, 22, 20, 23, 24, 25]),
  (2, [19, 23, 21, 25, 22, 24]),
  (3, [20, 24, 21, 22, 23, 25]),
  (0, [26, 29, 27, 30, 31, 32]),
  (2, [26, 30, 28, 32, 29, 31]),
  (3, [27, 31, 28, 29, 30, 32]),
  (0, [33, 36, 34, 37, 38, 39]),
  (2, [33, 37, 35, 39, 36, 38]),
  (3, [34, 38, 35, 36, 37, 39]),
  (0, [40, 43, 41, 44, 45, 46]),
  (1, [40, 44, 42, 46, 43, 45]),
  (2, [41, 45, 42, 43, 44, 46]),
  (0, [47, 50, 48, 51, 52, 53]),
  (1, [47, 51, 49, 53, 50, 52]),
  (2, [48, 52, 49, 50, 51, 53]),
  (0, [54, 57, 55, 58, 59, 60]),
  (1, [54, 58, 56, 60, 57, 59]),
  (2, [55, 59, 56, 57, 58, 60]),
  (0, [61, 64, 62, 65, 66, 67]),
  (1, [61, 65, 63, 67, 64, 66]),
  (2, [62, 66, 63, 64, 65, 67]),
  (0, [68, 71, 69, 72, 73, 74]),
  (1, [68, 72, 70, 74, 71, 73]),
  (3, [69, 73, 70, 71, 72, 74]),
  (0, [75, 78, 76, 79, 80, 81]),
  (1, [75, 79, 77, 81, 78, 80]),
  (2, [76, 80, 77, 78, 79, 81]),
  (0, [82, 85, 83, 86, 87, 88]),
  (1, [82, 86, 84, 88, 85, 87]),
  (2, [83, 87, 84, 85, 86, 88]),
  (0, [89, 92, 90, 93, 94, 95]),
  (1, [89, 93, 91, 95, 92, 94]),
  (3, [90, 94, 91, 92, 93, 95]),
  (0, [96, 99, 97, 100, 101, 102]),
  (1, [96, 100, 98, 102, 99, 101]),
  (3, [97, 101, 98, 99, 100, 102]),
  (0, [103, 106, 104, 107, 108, 109]),
  (1, [103, 107, 105, 109, 106, 108]),
  (2, [104, 108, 105, 106, 107, 109]),
  (0, [110, 113, 111, 114, 115, 116]),
  (1, [110, 114, 112, 116, 113, 115]),
  (2, [111, 115, 112, 113, 114, 116]),
  (0, [117, 120, 118, 121, 122, 123]),
  (1, [117, 121, 119, 123, 120, 122]),
  (2, [118, 122, 119, 120, 121, 123]),
  (0, [124, 127, 125, 128, 129, 130]),
  (1, [124, 128, 126, 130, 127, 129]),
  (2, [125, 129, 126, 127, 128, 130]),
  (0, [131, 134, 132, 135, 136, 137]),
  (1, [131, 135, 133, 137, 134, 136]),
  (2, [132, 136, 133, 134, 135, 137])
]

def orderedEdge {n : Nat} (u v : Fin n) : Fin n × Fin n :=
  if u.val ≤ v.val then (u, v) else (v, u)

def cycleEdges {n : Nat} (vertices : List (Fin n)) : List (Fin n × Fin n) :=
  match vertices with
  | [] => []
  | first :: rest => (first :: rest).zipWith orderedEdge (rest ++ [first])

def edgeKey {n : Nat} (e : Fin n × Fin n) : Nat :=
  e.1.val * n + e.2.val

def edgeListOK {n : Nat} (es : List (Fin n × Fin n)) : Bool :=
  es.all (fun e => decide (e.1.val < e.2.val)) &&
    (es.zipWith (fun e f => decide (edgeKey e < edgeKey f)) es.tail).all id

def degreesOK : Bool :=
  (List.range 138).all fun v =>
    (edges.filter fun e => e.1.val == v || e.2.val == v).length == 6

def distinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | v :: vs => !(vs.contains v) && distinct vs

def cycleShapesOK : Bool :=
  upperCycles.length == 60 && upperCycles.all (fun cycle =>
    decide (4 ≤ cycle.2.length) && cycle.2.length % 2 == 0 && distinct cycle.2)

def colorClassesOK : Bool :=
  (List.range 5).all fun c =>
    let vertices := (upperCycles.filter fun cycle => cycle.1.val == c).flatMap Prod.snd
    !vertices.isEmpty && distinct vertices

def upperCycleEdges : List (Fin 138 × Fin 138) :=
  upperCycles.flatMap fun cycle => cycleEdges cycle.2

/-- Check multiplicities within a band of twelve first endpoints. -/
def edgeCoverageChunkOK (chunk : Nat) : Bool :=
  let inChunk := fun (e : Fin 138 × Fin 138) => e.1.val / 12 == chunk
  (upperCycleEdges.filter inChunk).isPerm (edges.filter inChunk)

def edgeCoverageOK : Bool :=
  (List.range 12).all edgeCoverageChunkOK

theorem edgeCoverageOK_iff : edgeCoverageOK = true ↔ List.Perm upperCycleEdges edges := by
  constructor
  · intro h
    apply List.perm_iff_count.mpr
    intro e
    have hChunk : e.1.val / 12 < 12 := by
      have := e.1.isLt
      omega
    have hPerm := List.isPerm_iff.mp <|
      List.all_eq_true.mp h (e.1.val / 12) (List.mem_range.mpr hChunk)
    have hIncluded : (e.1.val / 12 == e.1.val / 12) = true := by simp
    simpa only [List.count_filter
      (p := fun f : Fin 138 × Fin 138 => f.1.val / 12 == e.1.val / 12) hIncluded]
      using hPerm.count_eq e
  · intro h
    exact List.all_eq_true.mpr fun chunk _ => List.isPerm_iff.mpr (h.filter _)

def edgeCountOK : Bool :=
  edges.length == 414

def edgeOrderOK : Bool :=
  edgeListOK edges

def upperCertificateOK : Bool :=
  edgeCountOK && edgeOrderOK && degreesOK &&
    cycleShapesOK && colorClassesOK && edgeCoverageOK

end PetersenExpansion.Data

namespace PetersenExpansion.Base

abbrev Vertex := Fin 12
abbrev EdgeId := Fin 18

/-- The triangle expansion of the Petersen graph used for Diko–Mazák Question 2.
The endpoints are the original labels minus one. The last three vertices
`9, 10, 11` form the triangle and attach to `0, 3, 4`, respectively. -/
def baseEdges : List (Vertex × Vertex) :=
  [(0, 1), (0, 5), (0, 9), (1, 2), (1, 6), (2, 3),
   (2, 7), (3, 8), (3, 10), (4, 6), (4, 7), (4, 11),
   (5, 7), (5, 8), (6, 8), (9, 10), (9, 11), (10, 11)]

/-- Edge identifiers index the lexicographically sorted list of endpoint pairs. -/
def baseEdge (e : EdgeId) : Vertex × Vertex :=
  baseEdges.get ⟨e.val, e.isLt⟩

theorem mem_baseEdges_iff (p : Vertex × Vertex) :
    p ∈ baseEdges ↔ ∃ e : EdgeId, baseEdge e = p := by
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
    exact ⟨⟨i.val, i.isLt⟩, hi⟩
  · rintro ⟨e, he⟩
    exact List.mem_iff_get.mpr ⟨⟨e.val, e.isLt⟩, he⟩

theorem baseEdge_injective : Function.Injective baseEdge := by
  change ∀ e f : EdgeId, baseEdge e = baseEdge f → e = f
  decide

def IncidentAt (v : Vertex) (e : EdgeId) : Prop :=
  (baseEdge e).1 = v ∨ (baseEdge e).2 = v

instance (v : Vertex) (e : EdgeId) : Decidable (IncidentAt v e) := by
  unfold IncidentAt
  infer_instance

def Incident (e f : EdgeId) : Prop :=
  IncidentAt (baseEdge e).1 f ∨ IncidentAt (baseEdge e).2 f

instance (e f : EdgeId) : Decidable (Incident e f) := by
  unfold Incident
  infer_instance

def ProperColoring (color : EdgeId → Fin 3) : Prop :=
  ∀ (v : Vertex) (e f : EdgeId), IncidentAt v e → IncidentAt v f →
    e ≠ f → color e ≠ color f

private theorem color_ne_of_incident {color : EdgeId → Fin 3}
    (proper : ProperColoring color) {e f : EdgeId}
    (h : Incident e f) (hne : e ≠ f) : color e ≠ color f := by
  rcases h with h | h
  · exact proper (baseEdge e).1 e f (Or.inl rfl) h hne
  · exact proper (baseEdge e).2 e f (Or.inr rfl) h hne

private def incidentTriple (v : Vertex) : EdgeId × EdgeId × EdgeId :=
  ([(0, 1, 2), (0, 3, 4), (3, 5, 6), (5, 7, 8),
    (9, 10, 11), (1, 12, 13), (4, 9, 14), (6, 10, 12),
    (7, 13, 14), (2, 15, 16), (8, 15, 17), (11, 16, 17)] :
    List (EdgeId × EdgeId × EdgeId)).get ⟨v.val, v.isLt⟩

private theorem incidentTriple_spec (v : Vertex) :
    let (a, b, c) := incidentTriple v
    IncidentAt v a ∧ IncidentAt v b ∧ IncidentAt v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  fin_cases v <;> decide

private theorem color_present :
    ∀ a b c k : Fin 3, a ≠ b → a ≠ c → b ≠ c → a = k ∨ b = k ∨ c = k := by
  decide

private theorem color_covers (color : EdgeId → Fin 3) (proper : ProperColoring color)
    (k : Fin 3) (v : Vertex) : ∃ e : EdgeId, IncidentAt v e ∧ color e = k := by
  have h := incidentTriple_spec v
  generalize incidentTriple v = triple at h
  rcases triple with ⟨a, b, c⟩
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h
  rcases color_present (color a) (color b) (color c) k
      (proper v a b ha hb hab) (proper v a c ha hc hac) (proper v b c hb hc hbc)
    with hka | hkb | hkc
  · exact ⟨a, ha, hka⟩
  · exact ⟨b, hb, hkb⟩
  · exact ⟨c, hc, hkc⟩

/-- At each uncovered vertex choose an edge disjoint from all previous choices. -/
private def enumerateMatchings : List Vertex → List EdgeId → List (List EdgeId)
  | [], chosen => [chosen]
  | v :: vertices, chosen =>
      if chosen.any (fun e => decide (IncidentAt v e)) = true then
        enumerateMatchings vertices chosen
      else
        ((List.finRange 18).filter fun e =>
          decide (IncidentAt v e) && chosen.all (fun f => !(decide (Incident e f)))).flatMap
          (fun e => enumerateMatchings vertices (e :: chosen))

private theorem mem_edgeIds (e : EdgeId) : e ∈ List.finRange 18 := by
  fin_cases e <;> decide

/-- The search can follow any color class by choosing its edge at each uncovered vertex. -/
private theorem enumerate_has_monochromatic (color : EdgeId → Fin 3)
    (proper : ProperColoring color) (k : Fin 3) (vertices : List Vertex)
    (chosen : List EdgeId) (hChosen : ∀ e ∈ chosen, color e = k) :
    ∃ matching ∈ enumerateMatchings vertices chosen, ∀ e ∈ matching, color e = k := by
  induction vertices generalizing chosen with
  | nil =>
      exact ⟨chosen, by simp [enumerateMatchings], hChosen⟩
  | cons v vertices ih =>
      rw [enumerateMatchings]
      by_cases hCovered : chosen.any (fun e => decide (IncidentAt v e)) = true
      · rw [ite_eq_left hCovered]
        exact ih chosen hChosen
      · rw [ite_eq_right hCovered]
        obtain ⟨e, heAt, heColor⟩ := color_covers color proper k v
        have heNew : e ∉ chosen := by
          intro heMem
          apply hCovered
          exact List.any_eq_true.mpr ⟨e, heMem, by simp [heAt]⟩
        have hCompatible : chosen.all (fun f => !(decide (Incident e f))) = true := by
          apply List.all_eq_true.mpr
          intro f hf
          have hne : e ≠ f := fun h => heNew (h.symm ▸ hf)
          have hDisjoint : ¬ Incident e f := by
            intro h
            exact color_ne_of_incident proper h hne (heColor.trans (hChosen f hf).symm)
          simp [hDisjoint]
        have heNext : e ∈ (List.finRange 18).filter (fun g =>
            decide (IncidentAt v g) && chosen.all (fun f => !(decide (Incident g f)))) := by
          apply List.mem_filter.mpr
          exact ⟨mem_edgeIds e, by simp [heAt, hCompatible]⟩
        have hNextChosen : ∀ f ∈ e :: chosen, color f = k := by
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact heColor
          · exact hChosen f hf
        obtain ⟨matching, hm, hMono⟩ := ih (e :: chosen) hNextChosen
        exact ⟨matching, List.mem_flatMap.mpr ⟨e, heNext, hm⟩, hMono⟩

private def perfectMatchings : List (List EdgeId) :=
  [[15, 14, 12, 11, 5, 0], [16, 13, 9, 8, 6, 0],
   [16, 14, 10, 8, 3, 1], [15, 11, 7, 6, 4, 1],
   [17, 12, 9, 7, 3, 2], [14, 12, 11, 8, 3, 2],
   [17, 13, 10, 5, 4, 2], [13, 11, 8, 6, 4, 2]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem enumerateMatchings_eq :
    enumerateMatchings (List.finRange 12) [] = perfectMatchings := by
  decide

private theorem perfectMatchings_intersect :
    perfectMatchings.all (fun m =>
      perfectMatchings.all (fun n => m.any (fun e => decide (e ∈ n)))) = true := by
  decide

/-- The specified triangle expansion of the Petersen graph has no proper
three-edge-coloring. Two distinct color classes would be disjoint perfect matchings. -/
theorem no_proper_coloring (color : EdgeId → Fin 3) : ¬ ProperColoring color := by
  intro proper
  have hClass (k : Fin 3) :
      ∃ m ∈ perfectMatchings, ∀ e ∈ m, color e = k := by
    simpa only [enumerateMatchings_eq] using
      enumerate_has_monochromatic color proper k (List.finRange 12) [] (by simp)
  obtain ⟨m, hm, hZero⟩ := hClass 0
  obtain ⟨n, hn, hOne⟩ := hClass 1
  have hOverlap := List.all_eq_true.mp
    (List.all_eq_true.mp perfectMatchings_intersect m hm) n hn
  obtain ⟨e, he, hen⟩ := List.any_eq_true.mp hOverlap
  have h := (hZero e he).symm.trans (hOne e (of_decide_eq_true hen))
  exact (by decide : (0 : Fin 3) ≠ 1) h

end PetersenExpansion.Base

namespace PetersenExpansion.Topology

open PetersenExpansion.Data (baseVertex gadgetVertex orderedEdge)
open PetersenExpansion.Base (baseEdge IncidentAt)

abbrev Vertex := Fin 138
abbrev Edge := Vertex × Vertex
abbrev BaseVertex := Fin 12
abbrev GadgetId := Fin 18

def edgeSet : Finset Edge := PetersenExpansion.Data.edges.toFinset

theorem mem_edgeSet (e : Edge) :
    e ∈ edgeSet ↔ e ∈ PetersenExpansion.Data.edges :=
  List.mem_toFinset

set_option maxRecDepth 4096 in
private theorem all_edges_increasing :
    PetersenExpansion.Data.edges.all (fun e => decide (e.1.val < e.2.val)) = true := by
  decide +kernel

theorem edgeSet_normalized {e : Edge} (he : e ∈ edgeSet) :
    e.1.val < e.2.val :=
  of_decide_eq_true (List.all_eq_true.mp all_edges_increasing e ((mem_edgeSet e).mp he))

theorem orderedEdge_eq_of_mem {e : Edge} (he : e ∈ edgeSet) :
    orderedEdge e.1 e.2 = e := by
  rcases e with ⟨u, v⟩
  exact ite_eq_left (Nat.le_of_lt (edgeSet_normalized he))

theorem baseEdges_eq : PetersenExpansion.Data.baseEdges = PetersenExpansion.Base.baseEdges := rfl

theorem baseEdge_increasing (k : GadgetId) :
    (baseEdge k).1.val < (baseEdge k).2.val := by
  fin_cases k <;> decide +kernel

/-- The seven vertices in gadget k form a consecutive interval. -/
def InGadget (k : GadgetId) (v : Vertex) : Prop :=
  12 + 7 * k.val ≤ v.val ∧ v.val < 12 + 7 * k.val + 7

instance (k : GadgetId) (v : Vertex) : Decidable (InGadget k v) := by
  unfold InGadget
  infer_instance

theorem gadgetVertex_mem (k : GadgetId) (i : Fin 7) :
    InGadget k (gadgetVertex k i) := by
  have hi := i.isLt
  change 12 + 7 * k.val ≤ 12 + 7 * k.val + i.val ∧
    12 + 7 * k.val + i.val < 12 + 7 * k.val + 7
  omega

theorem inGadget_iff (k : GadgetId) (v : Vertex) :
    InGadget k v ↔ ∃ i : Fin 7, gadgetVertex k i = v := by
  constructor
  · intro hv
    change 12 + 7 * k.val ≤ v.val ∧ v.val < 12 + 7 * k.val + 7 at hv
    refine ⟨⟨v.val - (12 + 7 * k.val), by omega⟩, ?_⟩
    apply Fin.ext
    change 12 + 7 * k.val + (v.val - (12 + 7 * k.val)) = v.val
    omega
  · rintro ⟨i, rfl⟩
    exact gadgetVertex_mem k i

theorem baseVertex_not_inGadget (k : GadgetId) (v : BaseVertex) :
    ¬ InGadget k (baseVertex v) := by
  have hv := v.isLt
  change ¬ (12 + 7 * k.val ≤ v.val ∧ v.val < 12 + 7 * k.val + 7)
  omega

theorem gadgetVertex_ne_baseVertex (k : GadgetId) (i : Fin 7) (v : BaseVertex) :
    gadgetVertex k i ≠ baseVertex v := by
  intro h
  exact baseVertex_not_inGadget k v (h ▸ gadgetVertex_mem k i)

theorem gadget_disjoint {k l : GadgetId} (hkl : k ≠ l) (v : Vertex) :
    InGadget k v → ¬ InGadget l v := by
  intro hk hl
  have hval : k.val ≠ l.val := fun h => hkl (Fin.ext h)
  unfold InGadget at hk hl
  omega

def directEdge (k : GadgetId) : Edge :=
  (baseVertex (baseEdge k).1, baseVertex (baseEdge k).2)

def leftAttachment (k : GadgetId) : Edge :=
  (baseVertex (baseEdge k).1, gadgetVertex k 0)

def rightAttachment (k : GadgetId) : Edge :=
  (baseVertex (baseEdge k).2, gadgetVertex k 1)

def InClosure (k : GadgetId) (v : Vertex) : Prop :=
  InGadget k v ∨ v = baseVertex (baseEdge k).1 ∨ v = baseVertex (baseEdge k).2

instance (k : GadgetId) (v : Vertex) : Decidable (InClosure k v) := by
  unfold InClosure
  infer_instance

def Inside (k : GadgetId) (e : Edge) : Prop :=
  InGadget k e.1 ∧ InGadget k e.2

instance (k : GadgetId) (e : Edge) : Decidable (Inside k e) := by
  unfold Inside
  infer_instance

def Crossing (k : GadgetId) (e : Edge) : Prop :=
  (InGadget k e.1 ∧ ¬ InGadget k e.2) ∨
  (¬ InGadget k e.1 ∧ InGadget k e.2)

instance (k : GadgetId) (e : Edge) : Decidable (Crossing k e) := by
  unfold Crossing
  infer_instance

def InClosedGadget (k : GadgetId) (e : Edge) : Prop :=
  InClosure k e.1 ∧ InClosure k e.2

instance (k : GadgetId) (e : Edge) : Decidable (InClosedGadget k e) := by
  unfold InClosedGadget
  infer_instance

def insideEdges (k : GadgetId) : List Edge :=
  PetersenExpansion.Data.edges.filter (fun e => decide (Inside k e))

def crossingEdges (k : GadgetId) : List Edge :=
  PetersenExpansion.Data.edges.filter (fun e => decide (Crossing k e))

def closureEdges (k : GadgetId) : List Edge :=
  PetersenExpansion.Data.edges.filter (fun e => decide (InClosedGadget k e))

theorem mem_insideEdges (k : GadgetId) (e : Edge) :
    e ∈ insideEdges k ↔ e ∈ edgeSet ∧ Inside k e := by
  simp only [insideEdges, List.mem_filter, decide_eq_true_eq, mem_edgeSet]

theorem mem_crossingEdges (k : GadgetId) (e : Edge) :
    e ∈ crossingEdges k ↔ e ∈ edgeSet ∧ Crossing k e := by
  simp only [crossingEdges, List.mem_filter, decide_eq_true_eq, mem_edgeSet]

theorem mem_closureEdges (k : GadgetId) (e : Edge) :
    e ∈ closureEdges k ↔ e ∈ edgeSet ∧ InClosedGadget k e := by
  simp only [closureEdges, List.mem_filter, decide_eq_true_eq, mem_edgeSet]

/- Each computation fixes one of the eighteen gadget IDs before filtering the
   literal edge list. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

theorem crossingEdges_eq (k : GadgetId) :
    crossingEdges k = [leftAttachment k, rightAttachment k] := by
  fin_cases k <;> decide +kernel

theorem insideEdges_spec (k : GadgetId) :
    (insideEdges k).length = 20 ∧ (insideEdges k).Nodup := by
  fin_cases k <;> decide +kernel

theorem closureEdges_eq (k : GadgetId) :
    closureEdges k =
      [directEdge k, leftAttachment k, rightAttachment k] ++ insideEdges k := by
  fin_cases k <;> decide +kernel

theorem closureEdges_nodup (k : GadgetId) : (closureEdges k).Nodup := by
  fin_cases k <;> decide +kernel

theorem crossingEdges_nodup (k : GadgetId) : (crossingEdges k).Nodup := by
  rw [crossingEdges_eq]
  fin_cases k <;> decide +kernel

/-- Membership in the two-edge cut, with actual graph membership included. -/
theorem crossing_iff (k : GadgetId) (e : Edge) :
    e ∈ edgeSet ∧ Crossing k e ↔ e = leftAttachment k ∨ e = rightAttachment k := by
  rw [← mem_crossingEdges, crossingEdges_eq]
  simp

/-- The induced gadget closure includes its interior, two attachments, and direct edge. -/
theorem closure_iff (k : GadgetId) (e : Edge) :
    e ∈ edgeSet ∧ InClosedGadget k e ↔
      e = directEdge k ∨ e = leftAttachment k ∨ e = rightAttachment k ∨
        e ∈ insideEdges k := by
  rw [← mem_closureEdges, closureEdges_eq]
  simp

theorem crossing_filter_eq (k : GadgetId) :
    edgeSet.filter (Crossing k) = {leftAttachment k, rightAttachment k} := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  exact crossing_iff k e

theorem closure_filter_eq (k : GadgetId) :
    edgeSet.filter (InClosedGadget k) =
      insert (directEdge k) (insert (leftAttachment k)
        (insert (rightAttachment k) (edgeSet.filter (Inside k)))) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, ← mem_insideEdges]
  exact closure_iff k e

theorem directEdge_mem (k : GadgetId) : directEdge k ∈ edgeSet :=
  ((closure_iff k (directEdge k)).mpr (Or.inl rfl)).1

theorem leftAttachment_mem (k : GadgetId) : leftAttachment k ∈ edgeSet :=
  ((crossing_iff k (leftAttachment k)).mpr (Or.inl rfl)).1

theorem rightAttachment_mem (k : GadgetId) : rightAttachment k ∈ edgeSet :=
  ((crossing_iff k (rightAttachment k)).mpr (Or.inr rfl)).1

theorem inside_card (k : GadgetId) :
    (edgeSet.filter (Inside k)).card = 20 := by
  change (PetersenExpansion.Data.edges.toFinset.filter (Inside k)).card = 20
  rw [List.filter_toFinset]
  change (insideEdges k).toFinset.card = 20
  rw [List.toFinset_card_of_nodup (insideEdges_spec k).2]
  exact (insideEdges_spec k).1

theorem crossing_card (k : GadgetId) :
    (edgeSet.filter (Crossing k)).card = 2 := by
  change (PetersenExpansion.Data.edges.toFinset.filter (Crossing k)).card = 2
  rw [List.filter_toFinset]
  change (crossingEdges k).toFinset.card = 2
  rw [List.toFinset_card_of_nodup (crossingEdges_nodup k), crossingEdges_eq]
  rfl

theorem closure_card (k : GadgetId) :
    (edgeSet.filter (InClosedGadget k)).card = 23 := by
  change (PetersenExpansion.Data.edges.toFinset.filter (InClosedGadget k)).card = 23
  rw [List.filter_toFinset]
  change (closureEdges k).toFinset.card = 23
  rw [List.toFinset_card_of_nodup (closureEdges_nodup k), closureEdges_eq,
    List.length_append, (insideEdges_spec k).1]
  rfl

def incidentEdgeIds (v : BaseVertex) : List GadgetId :=
  (List.finRange 18).filter (fun k => decide (IncidentAt v k))

theorem mem_incidentEdgeIds (v : BaseVertex) (k : GadgetId) :
    k ∈ incidentEdgeIds v ↔ IncidentAt v k := by
  simp only [incidentEdgeIds, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

theorem incidentEdgeIds_spec (v : BaseVertex) :
    (incidentEdgeIds v).length = 3 ∧ (incidentEdgeIds v).Nodup := by
  fin_cases v <;> decide +kernel

/-- On an incident base edge, choose the attachment at the given endpoint. -/
def attachmentAt (v : BaseVertex) (k : GadgetId) : Edge :=
  if (baseEdge k).1 = v then leftAttachment k else rightAttachment k

theorem attachmentAt_left (k : GadgetId) :
    attachmentAt (baseEdge k).1 k = leftAttachment k := by
  simp [attachmentAt]

theorem attachmentAt_right (k : GadgetId) :
    attachmentAt (baseEdge k).2 k = rightAttachment k := by
  have hne : (baseEdge k).1 ≠ (baseEdge k).2 := by
    intro h
    have hlt := baseEdge_increasing k
    rw [h] at hlt
    exact (Nat.lt_irrefl _ hlt)
  simp [attachmentAt, hne]

def AtVertex (v : Vertex) (e : Edge) : Prop :=
  e.1 = v ∨ e.2 = v

instance (v : Vertex) (e : Edge) : Decidable (AtVertex v e) := by
  unfold AtVertex
  infer_instance

def incidentEdges (v : BaseVertex) : List Edge :=
  PetersenExpansion.Data.edges.filter (fun e => decide (AtVertex (baseVertex v) e))

def expectedIncidentEdges (v : BaseVertex) : List Edge :=
  (incidentEdgeIds v).map directEdge ++ (incidentEdgeIds v).map (attachmentAt v)

theorem mem_incidentEdges (v : BaseVertex) (e : Edge) :
    e ∈ incidentEdges v ↔ e ∈ edgeSet ∧ AtVertex (baseVertex v) e := by
  simp only [incidentEdges, List.mem_filter, decide_eq_true_eq, mem_edgeSet]

theorem incidentEdges_eq (v : BaseVertex) :
    incidentEdges v = expectedIncidentEdges v := by
  fin_cases v <;> decide +kernel

theorem incidentEdges_nodup (v : BaseVertex) : (incidentEdges v).Nodup := by
  rw [incidentEdges_eq]
  fin_cases v <;> decide +kernel

theorem incidentEdges_length (v : BaseVertex) : (incidentEdges v).length = 6 := by
  simp only [incidentEdges_eq, expectedIncidentEdges, List.length_append,
    List.length_map, (incidentEdgeIds_spec v).1]

theorem incident_iff (v : BaseVertex) (e : Edge) :
    e ∈ edgeSet ∧ AtVertex (baseVertex v) e ↔
      ∃ k : GadgetId, IncidentAt v k ∧
        (directEdge k = e ∨ attachmentAt v k = e) := by
  rw [← mem_incidentEdges, incidentEdges_eq, expectedIncidentEdges, List.mem_append]
  simp only [List.mem_map, mem_incidentEdgeIds]
  constructor
  · rintro (⟨k, hk, he⟩ | ⟨k, hk, he⟩)
    · exact ⟨k, hk, Or.inl he⟩
    · exact ⟨k, hk, Or.inr he⟩
  · rintro ⟨k, hk, he | he⟩
    · exact Or.inl ⟨k, hk, he⟩
    · exact Or.inr ⟨k, hk, he⟩

theorem incident_card (v : BaseVertex) :
    (edgeSet.filter (AtVertex (baseVertex v))).card = 6 := by
  change (PetersenExpansion.Data.edges.toFinset.filter (AtVertex (baseVertex v))).card = 6
  rw [List.filter_toFinset]
  change (incidentEdges v).toFinset.card = 6
  rw [List.toFinset_card_of_nodup (incidentEdges_nodup v)]
  exact incidentEdges_length v

end PetersenExpansion.Topology

namespace PetersenExpansion.UpperCheck

open PetersenExpansion.Data

private theorem edgeCount_checked : edgeCountOK = true := by decide +kernel
private theorem edgeOrder_checked : edgeOrderOK = true := by decide +kernel
private theorem degrees_checked : degreesOK = true := by decide +kernel
private theorem cycleShapes_checked : cycleShapesOK = true := by decide +kernel
private theorem colorClasses_checked : colorClassesOK = true := by decide +kernel

private theorem edgeCoverage_0_2 :
    (List.range' 0 3).all edgeCoverageChunkOK = true := by decide +kernel

private theorem edgeCoverage_3_5 :
    (List.range' 3 3).all edgeCoverageChunkOK = true := by decide +kernel

private theorem edgeCoverage_6_8 :
    (List.range' 6 3).all edgeCoverageChunkOK = true := by decide +kernel

private theorem edgeCoverage_9_11 :
    (List.range' 9 3).all edgeCoverageChunkOK = true := by decide +kernel

private theorem edgeCoverage_checked : edgeCoverageOK = true := by
  have ranges : List.range 12 =
      List.range' 0 3 ++ List.range' 3 3 ++ List.range' 6 3 ++ List.range' 9 3 := by
    decide +kernel
  rw [edgeCoverageOK, ranges, List.all_append, List.all_append, List.all_append,
    edgeCoverage_0_2, edgeCoverage_3_5, edgeCoverage_6_8, edgeCoverage_9_11]
  rfl

theorem upperCertificateOK_checked : upperCertificateOK = true := by
  rw [upperCertificateOK, edgeCount_checked, edgeOrder_checked, degrees_checked,
    cycleShapes_checked, colorClasses_checked, edgeCoverage_checked]
  rfl

end PetersenExpansion.UpperCheck

end D5.S3.Combinatorics.Graph.EvenCycleDecomposition
