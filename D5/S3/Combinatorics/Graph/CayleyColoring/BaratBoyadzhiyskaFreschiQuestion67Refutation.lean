/- GID: D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Cayley]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.claim; result=D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.result; claim=D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.claim
   digest: A finite abelian Cayley presentation with every prescribed natural degree surplus has no generator-based rainbow two-colouring. -/

import D5.S3.Combinatorics.Graph.Products.CayleyIndependence
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The general Cayley alternative of Question 6.7 in arXiv:2609.11437v1. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyColoring.BaratBoyadzhiyskaFreschiQuestion67Refutation

open SimpleGraph
open scoped Finset

/-- An undirected two-edge-colouring with constant colour on all translates
of each generator, rainbow-connecting every distinct nonadjacent pair. -/
def GeneratorBasedRC2 {A : Type} [AddGroup A] (S : Set A) : Prop :=
  ∃ c : A → A → Fin 2,
    (∀ u v, (addCayley S).Adj u v → c u v = c v u) ∧
    (∀ g ∈ S, ∀ u v, c u (u + g) = c v (v + g)) ∧
    ∀ u v, u ≠ v → ¬ (addCayley S).Adj u v →
      ∃ w, (addCayley S).Adj u w ∧ (addCayley S).Adj w v ∧ c u w ≠ c w v

/-- The general fixed-presentation Cayley alternative, with a uniform real
minimum-degree threshold. Additive notation also permits noncommutative groups. -/
def claim : Prop :=
  ∃ C : ℝ, ∀ (A : Type) [AddGroup A] [Fintype A] (S : Set A),
    0 ∉ S → (∀ g ∈ S, -g ∈ S) → (addCayley S).Connected →
    (∀ v, (Fintype.card A : ℝ) / 2 + C ≤ ((addCayley S).neighborSet v).ncard) →
    GeneratorBasedRC2 S

abbrev H (m : ℕ) := Fin m → ZMod 2

abbrev A (m : ℕ) := ZMod 4 × H m

/-- All odd-coordinate generators, together with the selected nonzero elements
in the zero-coordinate layer. -/
def generators {m : ℕ} (T : Finset (H m)) : Finset (A m) :=
  ({1, 3} : Finset (ZMod 4)) ×ˢ Finset.univ ∪ ({0} : Finset (ZMod 4)) ×ˢ T

private theorem mem_generators {m : ℕ} (T : Finset (H m)) (g : A m) :
    g ∈ generators T ↔ g.1 = 1 ∨ g.1 = 3 ∨ (g.1 = 0 ∧ g.2 ∈ T) := by
  simp only [generators, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_univ, and_true, or_assoc]

private theorem neg_H {m : ℕ} (h : H m) : -h = h := by
  funext i
  exact ZMod.neg_eq_self_mod_two (h i)

private theorem zero_not_mem {m : ℕ} {T : Finset (H m)} (hT : 0 ∉ T) :
    0 ∉ generators T := by
  rw [mem_generators]
  change ¬ ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3 ∨ ((0 : ZMod 4) = 0 ∧ 0 ∈ T))
  simp [show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 3 by decide, hT]

private theorem inverse_closed {m : ℕ} (T : Finset (H m)) :
    ∀ g ∈ generators T, -g ∈ generators T := by
  rintro ⟨a, h⟩ hg
  rw [mem_generators] at hg ⊢
  change a = 1 ∨ a = 3 ∨ (a = 0 ∧ h ∈ T) at hg
  simp only [Prod.fst_neg, Prod.snd_neg, neg_H] at ⊢
  rcases hg with ha | ha | ⟨ha, hh⟩
  · right; left
    rw [ha]
    decide
  · left
    rw [ha]
    decide
  · right; right
    simp [ha, hh]

private theorem adjacency {m : ℕ} {T : Finset (H m)} (hT : 0 ∉ T)
    (u v : A m) : (addCayley (generators T : Set (A m))).Adj u v ↔ v - u ∈ generators T := by
  exact CayleySquare.cayley_adj_iff (generators T : Set (A m)) (zero_not_mem hT)
    (inverse_closed T) u v

private theorem card_generators {m : ℕ} (T : Finset (H m)) :
    (generators T).card = 2 * 2 ^ m + T.card := by
  unfold generators
  rw [Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product]
  · have hodd : ({1, 3} : Finset (ZMod 4)).card = 2 := by decide
    rw [hodd]
    simp [ZMod.card]
  · apply Finset.disjoint_left.mpr
    rintro ⟨a, h⟩ ha hb
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, and_true] at ha hb
    rcases hb with ⟨ha0, _⟩
    subst a
    exact (show ¬ ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) by decide) ha

private theorem exact_degree {m : ℕ} {T : Finset (H m)} (hT : 0 ∉ T) (v : A m) :
    ((addCayley (generators T : Set (A m))).neighborSet v).ncard =
      2 * 2 ^ m + T.card := by
  classical
  let e : (addCayley (generators T : Set (A m))).neighborSet v ≃
      {g // g ∈ generators T} :=
    { toFun := fun w => ⟨w.val - v, (adjacency hT v w.val).mp w.property⟩
      invFun := fun g => ⟨g.val + v, (adjacency hT v (g.val + v)).mpr (by simp [g.property])⟩
      left_inv := by intro w; apply Subtype.ext; simp
      right_inv := by intro g; apply Subtype.ext; simp }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_coe, card_generators]

private theorem connected {m : ℕ} {T : Finset (H m)} (hT : 0 ∉ T) :
    (addCayley (generators T : Set (A m))).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  intro v
  have hadj (x y : A m) (h : (y - x).1 = 1 ∨ (y - x).1 = 3) :
      (addCayley (generators T : Set (A m))).Adj x y :=
    (adjacency hT x y).mpr ((mem_generators T _).mpr (h.elim Or.inl (Or.inr ∘ Or.inl)))
  rcases v with ⟨a, h⟩
  fin_cases a
  · apply (hadj 0 (1, 0) (by left; change (1 : ZMod 4) = 1; rfl)).reachable.trans
    apply (hadj (1, 0) (0, h) _).reachable
    right
    change (0 : ZMod 4) - 1 = 3
    decide
  · exact (hadj 0 (1, h) (by left; change (1 : ZMod 4) = 1; rfl)).reachable
  · apply (hadj 0 (1, 0) (by left; change (1 : ZMod 4) = 1; rfl)).reachable.trans
    apply (hadj (1, 0) (2, h) _).reachable
    left
    change (2 : ZMod 4) - 1 = 1
    decide
  · exact (hadj 0 (3, h) (by right; change (3 : ZMod 4) = 3; rfl)).reachable

private theorem endpoint_obstruction {m : ℕ} {T : Finset (H m)} (hT : 0 ∉ T) :
    (0 : A m) ≠ (2, 0) ∧
      ¬ (addCayley (generators T : Set (A m))).Adj 0 (2, 0) ∧
      ∀ (c : A m → A m → Fin 2),
        (∀ g ∈ generators T, ∀ x y, c x (x + g) = c y (y + g)) →
        ∀ u, (addCayley (generators T : Set (A m))).Adj 0 u →
          (addCayley (generators T : Set (A m))).Adj u (2, 0) →
          c 0 u = c u (2, 0) := by
  let z : A m := (2, 0)
  have hz : (0 : A m) ≠ z := by
    intro he
    have := congrArg Prod.fst he
    change (0 : ZMod 4) = 2 at this
    exact (show (0 : ZMod 4) ≠ 2 by decide) this
  have hnon : ¬ (addCayley (generators T : Set (A m))).Adj 0 z := by
    rw [adjacency hT, sub_zero, mem_generators]
    change ¬ ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3 ∨ ((2 : ZMod 4) = 0 ∧ _))
    simp [show (2 : ZMod 4) ≠ 1 by decide, show (2 : ZMod 4) ≠ 3 by decide,
      show (2 : ZMod 4) ≠ 0 by decide]
  refine ⟨hz, hnon, ?_⟩
  intro c hgen u hu huz
  have hmem : u ∈ generators T := by simpa using (adjacency hT 0 u).mp hu
  have hmem' : z - u ∈ generators T := (adjacency hT u z).mp huz
  have heq : z - u = u := by
    rcases u with ⟨a, h⟩
    apply Prod.ext
    · rw [mem_generators] at hmem hmem'
      change a = 1 ∨ a = 3 ∨ (a = 0 ∧ h ∈ T) at hmem
      change (2 : ZMod 4) - a = a
      rcases hmem with ha | ha | ⟨ha, _⟩
      · rw [ha]; decide
      · rw [ha]; decide
      · change (2 : ZMod 4) - a = 1 ∨ (2 : ZMod 4) - a = 3 ∨
          ((2 : ZMod 4) - a = 0 ∧ _) at hmem'
        rw [ha] at hmem'
        simp [show (2 : ZMod 4) ≠ 1 by decide, show (2 : ZMod 4) ≠ 3 by decide,
          show (2 : ZMod 4) ≠ 0 by decide] at hmem'
    · change (0 : H m) - h = h
      simpa using neg_H h
  have hsum : u + u = z := by
    calc
      u + u = u + (z - u) := congrArg (u + ·) heq.symm
      _ = z := add_sub_cancel u z
  simpa [hsum] using hgen u hmem 0 u

/-- Every natural surplus is attained exactly by a connected finite abelian
Cayley graph in the stated family, with no generator-based rc2-colouring. -/
theorem exact_surplus (k : ℕ) :
    ∃ (m : ℕ) (T : Finset (H m)), 0 ∉ T ∧ T.card = k ∧
      0 ∉ generators T ∧ (∀ g ∈ generators T, -g ∈ generators T) ∧
      (addCayley (generators T : Set (A m))).Connected ∧
      (∀ v : A m, (((addCayley (generators T : Set (A m))).neighborSet v).ncard : ℝ) =
        (Fintype.card (A m) : ℝ) / 2 + k) ∧
      (0 : A m) ≠ (2, 0) ∧
      ¬ (addCayley (generators T : Set (A m))).Adj 0 (2, 0) ∧
      ∀ (c : A m → A m → Fin 2),
        (∀ g ∈ generators T, ∀ x y, c x (x + g) = c y (y + g)) →
        ∀ u, (addCayley (generators T : Set (A m))).Adj 0 u →
          (addCayley (generators T : Set (A m))).Adj u (2, 0) →
          c 0 u = c u (2, 0) := by
  classical
  have hcard : Fintype.card (H k) = 2 ^ k := by simp [ZMod.card]
  have hpow : k + 1 ≤ 2 ^ k := k.lt_two_pow_self
  have havailable : k ≤ ((Finset.univ : Finset (H k)).erase 0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    omega
  obtain ⟨T, hsub, hsize⟩ := Finset.exists_subset_card_eq havailable
  have hT : 0 ∉ T := fun h => Finset.notMem_erase 0 _ (hsub h)
  refine ⟨k, T, hT, hsize, zero_not_mem hT, inverse_closed T, connected hT, ?_, endpoint_obstruction hT⟩
  intro v
  rw [exact_degree hT, hsize, Fintype.card_prod, ZMod.card, hcard]
  push_cast
  ring

/-- There is no universal additive real threshold guaranteeing the restricted
colouring for a fixed Cayley presentation. -/
theorem result : ¬ claim := by
  rintro ⟨C, hC⟩
  obtain ⟨k : ℕ, hk⟩ := exists_nat_ge C
  obtain ⟨m, T, _, _, hzero, hneg, hconn, hdegree, hz, hnon, hsame⟩ := exact_surplus k
  have hthreshold (v : A m) :
      (Fintype.card (A m) : ℝ) / 2 + C ≤
        (((addCayley (generators T : Set (A m))).neighborSet v).ncard : ℝ) := by
    rw [hdegree]
    linarith
  obtain ⟨c, _, hgen, hrainbow⟩ :=
    hC (A m) (generators T : Set (A m)) hzero hneg hconn hthreshold
  obtain ⟨u, hu, huz, hcolor⟩ := hrainbow 0 (2, 0) hz hnon
  exact hcolor (hsame c hgen u hu huz)

end D5.S3.Combinatorics.Graph.CayleyColoring.BaratBoyadzhiyskaFreschiQuestion67Refutation
