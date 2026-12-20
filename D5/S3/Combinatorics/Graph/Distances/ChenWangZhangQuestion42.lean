/- GID: D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.claim; result=D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.result; claim=D5/S3/Combinatorics/Graph/Distances/ChenWangZhangQuestion42.claim
   digest: A 13-vertex tree refutes the printed upper bound for the leaf hyper-Wiener ratio. -/

/-
proof_shape: result: content (finite tree and shortest-path certificate)
admission_basis: open-problem-resolution (#45879; Refuted)
GPT Pro proposed the witness recorded in preregistration #45879.
-/

import D5.S3.Combinatorics.Graph.Distances.GraphDistance
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.ChenWangZhangQuestion42

open SimpleGraph
open scoped BigOperators

/-- The local hyper-Wiener index from Chen, Wang and Zhang, summed over all vertices. -/
noncomputable def localHyperWiener {V : Type} [Fintype V] (T : SimpleGraph V) (v : V) : ℕ :=
  ∑ x, (T.dist v x ^ 2 + T.dist v x)

/-- The printed right-hand side, with signed arithmetic in the rationals. -/
def printedBound (n r : ℚ) : ℚ :=
  1 + 3 * (((r - 1) * (-(r ^ 2) + (n - 3) * r + 2 * n) + 2 * r - 4 * n + 6) /
    ((r + 4) * r * (r - 1) + 6 * (3 * n - 2 * r - 3)))

/-- The universal upper bound in Question 4.2. The floor of twice the square
root of the order is `Nat.sqrt (4 * n)`. -/
def claim : Prop :=
  ∀ {V : Type} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (w u : V) (k s r : ℕ),
    let n := Fintype.card V
    8 ≤ n → 1 ≤ k → 4 * n = k ^ 2 + s → s ≤ 2 * k →
    ((s + 6 ≤ k ∧ r + 2 = Nat.sqrt (4 * n)) ∨
      (k ≤ s + 5 ∧ r + 1 = Nat.sqrt (4 * n))) →
    T.IsTree → T.degree w = 1 → T.degree u = 1 →
    (localHyperWiener T w : ℚ) / localHyperWiener T u ≤ printedBound n r

private def witnessEdges : Finset (Sym2 (Fin 13)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5),
   s(1, 6), s(1, 7), s(1, 8), s(1, 9), s(1, 10), s(1, 11), s(1, 12)}

private def witness : SimpleGraph (Fin 13) :=
  SimpleGraph.fromEdgeSet (↑witnessEdges : Set (Sym2 (Fin 13)))

private instance : DecidableRel witness.Adj := fun a b =>
  inferInstanceAs (Decidable (s(a, b) ∈ witnessEdges ∧ a ≠ b))

private def handlePosition (v : Fin 13) : ℕ := if v.val < 6 then v.val else 1

private def offHandle (v : Fin 13) : ℕ := if v.val < 6 then 0 else 1

private def witnessDistance (a b : Fin 13) : ℕ :=
  if a = b then 0 else offHandle a + Nat.dist (handlePosition a) (handlePosition b) + offHandle b

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem distanceCertificate :
    witness.Connected ∧ ∀ a b, witness.dist a b = witnessDistance a b :=
  OmegaMath.Combinatorics.Graph.GraphDistance.distance_certificate witness witnessDistance
    (by decide) (by decide) (by decide)

private theorem witnessTree : witness.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨distanceCertificate.1, ?_⟩
  have nonloops : ∀ a b : Fin 13, s(a, b) ∈ witnessEdges → a ≠ b := by decide
  have edges : witness.edgeSet = (↑witnessEdges : Set (Sym2 (Fin 13))) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      change (s(a, b) ∈ witnessEdges ∧ a ≠ b) ↔ s(a, b) ∈ witnessEdges
      exact ⟨And.left, fun h => ⟨h, nonloops a b h⟩⟩
  rw [edges, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  change Fintype.card ↥witnessEdges + 1 = Fintype.card (Fin 13)
  rw [Fintype.card_coe, Fintype.card_fin]
  decide

/-- The length-five handle with seven extra leaves at vertex 1 gives
`280 / 112 > 91 / 37` for the ordered leaves `(5, 0)`. -/
theorem result : ¬ claim := by
  intro bound
  have branch : 7 ≤ 3 + 5 ∧ 6 + 1 = Nat.sqrt (4 * 13) := by
    rw [show 4 * 13 = 7 ^ 2 + 3 by decide, Nat.sqrt_add_eq' 7 (by decide : 3 ≤ 7 + 7)]
    decide
  have upper := bound witness 5 0 7 3 6
    (by decide) (by decide) (by decide) (by decide) (Or.inr branch) witnessTree
    (by rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; decide)
    (by rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; decide)
  have sumW : localHyperWiener witness 5 = 280 := by
    simp only [localHyperWiener, distanceCertificate.2]
    decide
  have sumU : localHyperWiener witness 0 = 112 := by
    simp only [localHyperWiener, distanceCertificate.2]
    decide
  have printed : printedBound 13 6 = 91 / 37 := by norm_num [printedBound]
  change _ ≤ printedBound 13 6 at upper
  rw [sumW, sumU, printed] at upper
  exact (by norm_num : (91 : ℚ) / 37 < 280 / 112).not_ge upper

end D5.S3.Combinatorics.Graph.Distances.ChenWangZhangQuestion42
