/- GID: D5/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder.claim; result=D5/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder.result; claim=D5/S3/Combinatorics/Graph/CliquePolynomial/FaalRootOrder.claim
   digest: Largest negative clique roots cannot induce an order on rooted homomorphism classes. -/

import D5.S3.Combinatorics.Graph.CliquePolynomial.FaalNonStable
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt

open Finset SimpleGraph
open D5.S3.Combinatorics.Graph.CliquePolynomial.FaalNonStable (C_B)

namespace D5.S3.Combinatorics.Graph.CliquePolynomial.FaalRootOrder

set_option maxHeartbeats 3000000

private structure MarkedGraph where
  order : ℕ
  graph : SimpleGraph (Fin order)
  mark : Finset (Fin order)
  connected : graph.Connected

private def GreatestNegRoot {n : ℕ} (J : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (y r : ℝ) : Prop :=
  r < 0 ∧ C_B J B (r : ℂ) (y : ℂ) = 0 ∧
    ∀ t : ℝ, t < 0 → C_B J B (t : ℂ) (y : ℂ) = 0 → t ≤ r

private def RootCompare (A B : MarkedGraph) : Prop :=
  ∀ y : ℝ, 0 < y → ∃ r s : ℝ,
    GreatestNegRoot A.graph A.mark y r ∧ GreatestNegRoot B.graph B.mark y s ∧ r ≤ s

private def RootedHom (A B : MarkedGraph) : Prop :=
  ∃ f : A.graph →g B.graph, ∀ v ∈ A.mark, f v ∈ B.mark

private def rootedHomSetoid : Setoid MarkedGraph where
  r A B := RootedHom A B ∧ RootedHom B A
  iseqv := by
    constructor
    · intro A
      exact ⟨⟨Hom.id, fun _ hv => hv⟩, ⟨Hom.id, fun _ hv => hv⟩⟩
    · rintro A B ⟨h, k⟩
      exact ⟨k, h⟩
    · rintro A B C ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ ⟨⟨h, hh⟩, ⟨k, hk⟩⟩
      exact ⟨⟨h.comp f, fun v hv => hh (f v) (hf v hv)⟩,
        ⟨g.comp k, fun v hv => hg (k v) (hk v hv)⟩⟩

/-- The root comparisons are contained in an antisymmetric relation on mutual rooted
homomorphism classes of connected finite marked graphs. -/
def claim : Prop :=
  ∃ R : Quotient rootedHomSetoid → Quotient rootedHomSetoid → Prop,
    (∀ a b, R a b → R b a → a = b) ∧
    (∀ A B : MarkedGraph, RootCompare A B → R ⟦A⟧ ⟦B⟧)

private abbrev G : SimpleGraph (Fin 6) := cycleGraph 6

private def HEdges : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(0, 5)}

private def H : SimpleGraph (Fin 6) := fromEdgeSet (HEdges : Set (Sym2 (Fin 6)))

private instance : DecidableRel H.Adj := fun u v => by
  change Decidable (s(u, v) ∈ HEdges ∧ u ≠ v)
  infer_instance

private def mark : Finset (Fin 6) := {1}

private theorem G_connected : G.Connected := connected_cycleGraph_add_one (n := 5)

private theorem H_connected : H.Connected := by
  refine H.connected_iff_exists_forall_reachable.mpr ⟨0, fun v => ?_⟩
  have h01 : H.Reachable 0 1 := Adj.reachable (by decide)
  have h12 : H.Reachable 1 2 := Adj.reachable (by decide)
  have h23 : H.Reachable 2 3 := Adj.reachable (by decide)
  fin_cases v
  · exact Reachable.rfl
  · exact h01
  · exact h01.trans h12
  · exact (h01.trans h12).trans h23
  · exact Adj.reachable (by decide)
  · exact Adj.reachable (by decide)

private noncomputable def cliques (J : SimpleGraph (Fin 6)) : Finset (Finset (Fin 6)) := by
  classical
  exact (univ : Finset (Fin 6)).powerset.filter (fun K => J.IsClique (K : Set (Fin 6)))

private theorem G_cliques : cliques G =
    {∅, {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {0, 5}} := by
  ext K
  simp only [cliques, mem_filter, mem_powerset, subset_univ, true_and]
  revert K
  decide

private theorem H_cliques : cliques H =
    {∅, {0}, {1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {0, 4}, {0, 5}} := by
  ext K
  simp only [cliques, mem_filter, mem_powerset, subset_univ, true_and]
  revert K
  decide

private theorem C_B_eq_sum (J : SimpleGraph (Fin 6)) (x y : ℂ) :
    C_B J mark x y = ∑ K ∈ cliques J, x ^ K.card * y ^ (K ∩ mark).card := by
  rfl

private theorem G_C_B (x y : ℂ) : C_B G mark x y = 1 + (5 + y) * x + (4 + 2 * y) * x^2 := by
  rw [C_B_eq_sum, G_cliques]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  simp only [
    (show (∅ : Finset (Fin 6)).card = 0 by decide),
    (show ((∅ : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({0} : Finset (Fin 6)).card = 1 by decide),
    (show (({0} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({1} : Finset (Fin 6)).card = 1 by decide),
    (show (({1} : Finset (Fin 6)) ∩ mark).card = 1 by decide),
    (show ({2} : Finset (Fin 6)).card = 1 by decide),
    (show (({2} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({3} : Finset (Fin 6)).card = 1 by decide),
    (show (({3} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({4} : Finset (Fin 6)).card = 1 by decide),
    (show (({4} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({5} : Finset (Fin 6)).card = 1 by decide),
    (show (({5} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({0, 1} : Finset (Fin 6)).card = 2 by decide),
    (show (({0, 1} : Finset (Fin 6)) ∩ mark).card = 1 by decide),
    (show ({1, 2} : Finset (Fin 6)).card = 2 by decide),
    (show (({1, 2} : Finset (Fin 6)) ∩ mark).card = 1 by decide),
    (show ({2, 3} : Finset (Fin 6)).card = 2 by decide),
    (show (({2, 3} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({3, 4} : Finset (Fin 6)).card = 2 by decide),
    (show (({3, 4} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({4, 5} : Finset (Fin 6)).card = 2 by decide),
    (show (({4, 5} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({0, 5} : Finset (Fin 6)).card = 2 by decide),
    (show (({0, 5} : Finset (Fin 6)) ∩ mark).card = 0 by decide)]
  ring

private theorem H_C_B (x y : ℂ) : C_B H mark x y = 1 + (5 + y) * x + (4 + 2 * y) * x^2 := by
  rw [C_B_eq_sum, H_cliques]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  simp only [
    (show (∅ : Finset (Fin 6)).card = 0 by decide),
    (show ((∅ : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({0} : Finset (Fin 6)).card = 1 by decide),
    (show (({0} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({1} : Finset (Fin 6)).card = 1 by decide),
    (show (({1} : Finset (Fin 6)) ∩ mark).card = 1 by decide),
    (show ({2} : Finset (Fin 6)).card = 1 by decide),
    (show (({2} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({3} : Finset (Fin 6)).card = 1 by decide),
    (show (({3} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({4} : Finset (Fin 6)).card = 1 by decide),
    (show (({4} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({5} : Finset (Fin 6)).card = 1 by decide),
    (show (({5} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({0, 1} : Finset (Fin 6)).card = 2 by decide),
    (show (({0, 1} : Finset (Fin 6)) ∩ mark).card = 1 by decide),
    (show ({1, 2} : Finset (Fin 6)).card = 2 by decide),
    (show (({1, 2} : Finset (Fin 6)) ∩ mark).card = 1 by decide),
    (show ({2, 3} : Finset (Fin 6)).card = 2 by decide),
    (show (({2, 3} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({3, 4} : Finset (Fin 6)).card = 2 by decide),
    (show (({3, 4} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({0, 4} : Finset (Fin 6)).card = 2 by decide),
    (show (({0, 4} : Finset (Fin 6)) ∩ mark).card = 0 by decide),
    (show ({0, 5} : Finset (Fin 6)).card = 2 by decide),
    (show (({0, 5} : Finset (Fin 6)) ∩ mark).card = 0 by decide)]
  ring

private def H_oddCycle : H.Walk 0 0 :=
  .cons (v := 1) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 0) (by decide) .nil

private theorem no_hom_H_G : ¬ Nonempty (H →g G) := by
  rintro ⟨f⟩
  let c : H.Coloring Bool := (cycleGraph.bicoloring_of_even 6 (by decide)).comp f
  have hp : Odd H_oddCycle.length := by decide
  have h := (c.odd_length_iff_not_congr H_oddCycle).mp hp
  tauto

private noncomputable def root (y : ℝ) : ℝ :=
  (-(5 + y) + Real.sqrt (y^2 + 2*y + 9)) / (2 * (4 + 2*y))

private theorem quadratic_greatest_negative_root (y : ℝ) (hy : 0 < y) :
    root y < 0 ∧ 1 + (5 + y) * root y + (4 + 2*y) * (root y)^2 = 0 ∧
      ∀ t : ℝ, 1 + (5 + y) * t + (4 + 2*y) * t^2 = 0 → t ≤ root y := by
  let a : ℝ := 4 + 2*y
  let b : ℝ := 5 + y
  let d : ℝ := y^2 + 2*y + 9
  let s := Real.sqrt d
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hd : 0 ≤ d := by dsimp [d]; nlinarith [sq_nonneg y]
  have hs : 0 ≤ s := Real.sqrt_nonneg d
  have hss : s * s = d := Real.mul_self_sqrt hd
  have hdisc : discrim a b (1 : ℝ) = s * s := by rw [hss]; dsimp [discrim, a, b, d]; ring
  have hsb : s < b := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hs hb.le)
    have hgap : b*b - d = 4*a := by dsimp [a, b, d]; ring
    nlinarith only [hprod, hgap, hss, ha]
  have hden : 0 < 2*a := mul_pos (by norm_num) ha
  have hformula (t : ℝ) :
      1 + (5+y)*t + (4+2*y)*t^2 = 0 ↔
        t = (-b+s)/(2*a) ∨ t = (-b-s)/(2*a) := by
    have he : 1 + (5+y)*t + (4+2*y)*t^2 = a*(t*t) + b*t + 1 := by
      dsimp [a, b]; ring
    rw [he]
    exact quadratic_eq_zero_iff ha.ne' hdisc t
  have hr : root y = (-b+s)/(2*a) := rfl
  refine ⟨?_, (hformula _).2 (.inl hr), ?_⟩
  · rw [hr]
    exact div_neg_of_neg_of_pos (by linarith) hden
  · intro t ht
    rcases (hformula t).1 ht with he | he
    · exact (he.trans hr.symm).le
    · rw [he, hr]
      exact (div_le_div_iff_of_pos_right hden).2 (by linarith)

private theorem greatest_negative_roots (y : ℝ) (hy : 0 < y) :
    GreatestNegRoot G mark y (root y) ∧ GreatestNegRoot H mark y (root y) := by
  have h := quadratic_greatest_negative_root y hy
  have lift_eval (t : ℝ) :
      (1 + (5 + (y : ℂ)) * (t : ℂ) + (4 + 2 * (y : ℂ)) * (t : ℂ)^2 = 0) ↔
      (1 + (5 + y) * t + (4 + 2*y) * t^2 = 0) := by exact_mod_cast Iff.rfl
  constructor
  · exact ⟨h.1, G_C_B _ _ ▸ (lift_eval _).2 h.2.1,
      fun t _ ht => h.2.2 t ((lift_eval t).1 (G_C_B _ _ ▸ ht))⟩
  · exact ⟨h.1, H_C_B _ _ ▸ (lift_eval _).2 h.2.1,
      fun t _ ht => h.2.2 t ((lift_eval t).1 (H_C_B _ _ ▸ ht))⟩

private def cyclePair : MarkedGraph := ⟨6, G, mark, G_connected⟩

private def pendantPair : MarkedGraph := ⟨6, H, mark, H_connected⟩

private theorem mutual_root_comparisons :
    RootCompare cyclePair pendantPair ∧ RootCompare pendantPair cyclePair := by
  constructor
  · intro y hy
    obtain ⟨hG, hH⟩ := greatest_negative_roots y hy
    exact ⟨root y, root y, hG, hH, le_rfl⟩
  · intro y hy
    obtain ⟨hG, hH⟩ := greatest_negative_roots y hy
    exact ⟨root y, root y, hH, hG, le_rfl⟩

private theorem distinct_rootedHom_classes :
    (⟦cyclePair⟧ : Quotient rootedHomSetoid) ≠ ⟦pendantPair⟧ := by
  intro he
  have h : rootedHomSetoid.r cyclePair pendantPair := Quotient.exact he
  obtain ⟨_, ⟨f, _⟩⟩ := h
  exact no_hom_H_G ⟨f⟩

/-- The marked six-cycle and the marked five-cycle with a leaf compare in both
directions and belong to distinct mutual rooted homomorphism classes. -/
theorem result : ¬ claim := by
  rintro ⟨R, hanti, hcompare⟩
  exact distinct_rootedHom_classes (hanti _ _
    (hcompare _ _ mutual_root_comparisons.1) (hcompare _ _ mutual_root_comparisons.2))

end D5.S3.Combinatorics.Graph.CliquePolynomial.FaalRootOrder
