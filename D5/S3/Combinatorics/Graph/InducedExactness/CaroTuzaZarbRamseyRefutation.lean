/- GID: D5/S3/Combinatorics/Graph/InducedExactness/CaroTuzaZarbRamseyRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/InducedExactness/CaroTuzaZarbRamseyRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Copy]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/InducedExactness/CaroTuzaZarbRamseyRefutation.claim; result=D5/S3/Combinatorics/Graph/InducedExactness/CaroTuzaZarbRamseyRefutation.result; claim=D5/S3/Combinatorics/Graph/InducedExactness/CaroTuzaZarbRamseyRefutation.claim
   digest: The four-vertex matching is exact for the single-edge triple, which has Ramsey-good order three. -/

import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.InducedExactness.CaroTuzaZarbRamseyRefutation

open scoped SimpleGraph

/-- Every induced set of `k` vertices is isomorphic to `H` or incomparable
with `H` under ordinary subgraph containment. An exact host has at least
`k` vertices. -/
def Exact {k m : ℕ} (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin m)) : Prop :=
  k ≤ m ∧ ∀ e : Fin k ↪ Fin m,
    Nonempty (H ≃g G.comap e) ∨
      (¬ (H ⊑ G.comap e) ∧ ¬ (G.comap e ⊑ H))

/-- Every graph of order `r` contains `H` or has a `k`-clique in its complement. -/
def RamseyGood {k : ℕ} (H : SimpleGraph (Fin k)) (r : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin r), H ⊑ G ∨ (⊤ : SimpleGraph (Fin k)) ⊑ Gᶜ

/-- Caro–Tuza–Zarb, Open Problem 2 (arXiv:2605.22077v2, §7).
For each noncomplete, nonempty pattern of order at least three, every exact
host has order at most every Ramsey-good order. The least good order is
`R(H, K_k)`, so the all-orders bound expresses the proposed inequality
`f(H) ≤ R(H, K_k)`. -/
def claim : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), 3 ≤ k → H ≠ ⊤ → H ≠ ⊥ →
    ∀ r : ℕ, RamseyGood H r →
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)), Exact H G → m ≤ r

private def H : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j => i = 0 ∧ j = 1

private def M : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j => (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)

private instance : DecidableRel H.Adj := by
  unfold H
  infer_instance

private instance : DecidableRel M.Adj := by
  unfold M
  infer_instance

-- Enumerate plain functions, then package the selected relabeling as an isomorphism.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem tripleRelabeling :
    ∀ f : Fin 3 → Fin 4, Function.Injective f →
      ∃ p : Fin 3 → Fin 3, Function.Bijective p ∧
        ∀ i j : Fin 3, M.Adj (f (p i)) (f (p j)) ↔ H.Adj i j := by
  decide +kernel

private theorem matchingExact : Exact H M := by
  refine ⟨by decide, ?_⟩
  intro e
  obtain ⟨p, hp, hAdj⟩ := tripleRelabeling e e.injective
  refine Or.inl ⟨{ toEquiv := Equiv.ofBijective p hp, map_rel_iff' := ?_ }⟩
  intro i j
  exact hAdj i j

private theorem extendEdge :
    ∀ a b : Fin 3, a ≠ b →
      ∃ p : Fin 3 → Fin 3, Function.Injective p ∧ p 0 = a ∧ p 1 = b := by
  decide +kernel

private theorem threeRamseyGood : RamseyGood H 3 := by
  classical
  intro G
  by_cases hasEdge : ∃ a b : Fin 3, G.Adj a b
  · obtain ⟨a, b, hab⟩ := hasEdge
    obtain ⟨p, hp, h0, h1⟩ := extendEdge a b (G.ne_of_adj hab)
    apply Or.inl
    refine SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨⟨p, hp⟩, ?_⟩
    intro i j hij
    change i ≠ j ∧ ((i = 0 ∧ j = 1) ∨ (j = 0 ∧ i = 1)) at hij
    change G.Adj (p i) (p j)
    rcases hij.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h0, h1]
      exact hab
    · rw [h0, h1]
      exact hab.symm
  · apply Or.inr
    apply SimpleGraph.IsContained.of_le
    intro i j hij
    exact (SimpleGraph.compl_adj G i j).mpr
      ⟨(SimpleGraph.top_adj i j).mp hij, fun h => hasEdge ⟨i, j, h⟩⟩

/-- The matching gives an exact host of order four, while order three is
Ramsey-good for the single-edge triple. -/
theorem result : ¬ claim := by
  intro bound
  have hTop : H ≠ ⊤ := by
    intro heq
    have hMissing : ¬ H.Adj 0 2 := by decide
    apply hMissing
    rw [heq]
    exact (SimpleGraph.top_adj 0 2).mpr (by decide)
  have hBot : H ≠ ⊥ := by
    intro heq
    have hEdge : H.Adj 0 1 := by decide
    rw [heq] at hEdge
    exact (SimpleGraph.bot_adj 0 1).mp hEdge
  have hLe : 4 ≤ 3 := bound 3 H (by decide) hTop hBot 3 threeRamseyGood 4 M matchingExact
  exact (by decide : ¬ (4 ≤ 3)) hLe

end D5.S3.Combinatorics.Graph.InducedExactness.CaroTuzaZarbRamseyRefutation
