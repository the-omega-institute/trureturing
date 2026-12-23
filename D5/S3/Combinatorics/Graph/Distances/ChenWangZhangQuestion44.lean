/- GID: D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.claim; result=D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.result; claim=D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion44.claim
   digest: A 32-vertex tree refutes both printed bounds on the leaf-to-hyper-centroid ratio. -/

/-
proof_shape: result: content (finite tree, shortest-path certificate and global minimum)
admission_basis: open-problem-resolution (#45899; Refuted)
The witness was proposed by the Codex CLI seat reviewing #45879, as recorded in #45899.
-/

import D5.S3.Combinatorics.Graph.Distances.GraphDistance
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.ChenWangZhangQuestion44

open SimpleGraph
open scoped BigOperators

/-- The local hyper-Wiener score used in the paper. -/
noncomputable def localHyperWiener {V : Type} [Fintype V]
    (T : SimpleGraph V) (v : V) : ℕ :=
  ∑ x, (T.dist v x ^ 2 + T.dist v x)

def IsHyperCentroid {V : Type} [Fintype V] (T : SimpleGraph V) (v : V) : Prop :=
  ∀ x, localHyperWiener T v ≤ localHyperWiener T x

/-- The right-hand side of equation (7), interpreted in the rationals. -/
def printedBound (n r : ℚ) : ℚ :=
  (-2 * r ^ 3 + 3 * n * r ^ 2 - 3 * r ^ 2 + 3 * n * r - r) /
    (r ^ 3 - 7 * r + 6 * n)

private def witnessAdj (a b : Fin 32) : Prop :=
  (a.val < 6 ∧ b.val < 6 ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) ∨
    (a.val = 0 ∧ 6 ≤ b.val) ∨ (b.val = 0 ∧ 6 ≤ a.val)

private instance : DecidableRel witnessAdj := fun a b => by
  unfold witnessAdj
  infer_instance

/-- Path 0–1–2–3–4–5, with each of vertices 6 through 31 attached to 0. -/
private def witness : SimpleGraph (Fin 32) where
  Adj := witnessAdj
  symm := by
    constructor
    intro a b h
    unfold witnessAdj at *
    omega
  loopless := by
    constructor
    intro a h
    unfold witnessAdj at h
    omega

private instance : DecidableRel witness.Adj := inferInstanceAs (DecidableRel witnessAdj)

private def witnessEdges : Finset (Sym2 (Fin 32)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5),
   s(0, 6), s(0, 7), s(0, 8), s(0, 9), s(0, 10), s(0, 11),
   s(0, 12), s(0, 13), s(0, 14), s(0, 15), s(0, 16), s(0, 17),
   s(0, 18), s(0, 19), s(0, 20), s(0, 21), s(0, 22), s(0, 23),
   s(0, 24), s(0, 25), s(0, 26), s(0, 27), s(0, 28), s(0, 29),
   s(0, 30), s(0, 31)}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem explicit_edges : witness.edgeSet = (↑witnessEdges : Set (Sym2 (Fin 32))) := by
  have h : ∀ a b : Fin 32, witness.Adj a b ↔ s(a, b) ∈ witnessEdges := by decide
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    exact h a b

private def handlePosition (v : Fin 32) : ℕ := if v.val < 6 then v.val else 0

private def offHandle (v : Fin 32) : ℕ := if v.val < 6 then 0 else 1

private def witnessDistance (a b : Fin 32) : ℕ :=
  if a = b then 0 else
    offHandle a + Nat.dist (handlePosition a) (handlePosition b) + offHandle b

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem distanceZero : ∀ a b, witnessDistance a b = 0 ↔ a = b := by decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem distanceStepBound :
    ∀ a b c, witness.Adj a b → witnessDistance a c ≤ witnessDistance b c + 1 := by decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem distanceDescent :
    ∀ a b, witnessDistance a b ≠ 0 →
      ∃ c, witness.Adj a c ∧ witnessDistance c b + 1 = witnessDistance a b := by decide

private theorem distanceCertificate :
    witness.Connected ∧ ∀ a b, witness.dist a b = witnessDistance a b :=
  OmegaMath.Combinatorics.Graph.GraphDistance.distance_certificate witness witnessDistance
    distanceZero distanceStepBound distanceDescent

private theorem witnessTree : witness.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨distanceCertificate.1, ?_⟩
  rw [explicit_edges, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  change Fintype.card ↥witnessEdges + 1 = Fintype.card (Fin 32)
  rw [Fintype.card_coe, Fintype.card_fin]
  decide

private theorem witnessLeaf : witness.degree 5 = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  decide

private theorem score_zero : localHyperWiener witness 0 = 122 := by
  simp only [localHyperWiener, distanceCertificate.2]
  decide

private theorem score_five : localHyperWiener witness 5 = 1162 := by
  simp only [localHyperWiener, distanceCertificate.2]
  decide

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
private theorem hyperCentroid_zero : IsHyperCentroid witness 0 := by
  unfold IsHyperCentroid
  rw [score_zero]
  simp only [localHyperWiener, distanceCertificate.2]
  decide

private theorem printed_seven : printedBound 32 7 = 28 / 3 := by
  norm_num [printedBound]

private theorem printed_eight : printedBound 32 8 = 79 / 9 := by
  norm_num [printedBound]

private theorem strict_violations :
    printedBound 32 7 < (localHyperWiener witness 5 : ℚ) / localHyperWiener witness 0 ∧
    printedBound 32 8 < (localHyperWiener witness 5 : ℚ) / localHyperWiener witness 0 := by
  rw [printed_seven, printed_eight, score_zero, score_five]
  norm_num

/-- Neither printed value can give an upper bound on this tree. -/
private theorem refutes_either_prescription :
    ¬ ∃ r : ℕ, (r = Nat.sqrt (2 * 32) - 1 ∨ r = Nat.sqrt (2 * 32)) ∧
      (localHyperWiener witness 5 : ℚ) / localHyperWiener witness 0 ≤
        printedBound (Fintype.card (Fin 32) : ℚ) (r : ℚ) := by
  rintro ⟨r, hr, h⟩
  have hs : Nat.sqrt (2 * 32) = 8 := Nat.sqrt_eq 8
  rw [hs] at hr
  have hc : Fintype.card (Fin 32) = 32 := by decide
  rw [hc] at h
  rcases hr with h7 | h8
  · have h7' : r = 7 := by omega
    subst r
    exact strict_violations.1.not_ge h
  · subst r
    exact strict_violations.2.not_ge h

/-- The upper-bound assertion allowing either printed parameter at each tree and pair. -/
def claim : Prop :=
  ∀ {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] (w v : V),
    2 ≤ Fintype.card V → T.IsTree → T.degree w = 1 → IsHyperCentroid T v →
    ∃ r : ℕ, (r = Nat.sqrt (2 * Fintype.card V) - 1 ∨
        r = Nat.sqrt (2 * Fintype.card V)) ∧
      (localHyperWiener T w : ℚ) / localHyperWiener T v ≤
        printedBound (Fintype.card V : ℚ) (r : ℚ)

/-- At order 32, both allowed parameters give bounds smaller than the actual ratio. -/
theorem result : ¬ claim := by
  intro h
  have hw := h witness 5 0 (by decide) witnessTree witnessLeaf hyperCentroid_zero
  apply refutes_either_prescription
  simpa only [Fintype.card_fin] using hw

end D5.S3.Combinatorics.Graph.Distances.ChenWangZhangQuestion44
