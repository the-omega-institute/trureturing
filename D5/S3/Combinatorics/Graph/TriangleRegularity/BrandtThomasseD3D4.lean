/- GID: D5/S3/Combinatorics/Graph/TriangleRegularity/BrandtThomasseD3D4
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/TriangleRegularity/BrandtThomasseD3D4
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A folded cube separates D3 from D4 among maximal triangle-free graphs. -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Łuczak–Polcyn–Reiher Conjecture 5.3

This formalizes Definition 1.1 and Conjecture 5.3 of
*Strong Brandt–Thomassé Theorems*, https://arxiv.org/pdf/2406.10745v1.
-/

namespace D5.S3.Combinatorics.Graph.TriangleRegularity.BrandtThomasseD3D4

open Finset
open scoped BigOperators

/-- Definition 1.1. The subtype counts positions, including repeated vertices. -/
def HasD {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ x : Fin (3 * m) → V,
    ∃ v : V, m + 1 ≤ Nat.card {i // G.Adj v (x i)}

/-- Four-bit labels for the folded five-dimensional cube. An edge flips one bit
or all four bits. -/
private def foldedCube : SimpleGraph (Fin 16) where
  Adj u v := u.val ^^^ v.val ∈ ([1, 2, 4, 8, 15] : List ℕ)
  symm := ⟨by
    intro u v h
    simpa only [Nat.xor_comm v.val u.val] using h⟩
  loopless := ⟨by
    have h : ∀ u : Fin 16, u.val ^^^ u.val ∉ ([1, 2, 4, 8, 15] : List ℕ) := by
      decide
    exact h⟩

private instance : DecidableRel foldedCube.Adj :=
  fun u v => inferInstanceAs (Decidable (u.val ^^^ v.val ∈ ([1, 2, 4, 8, 15] : List ℕ)))

private def neighbors (v : Fin 16) : Finset (Fin 16) :=
  univ.filter (foldedCube.Adj v)

private def commonNeighbors (u v : Fin 16) : Finset (Fin 16) :=
  univ.filter fun w => foldedCube.Adj u w ∧ foldedCube.Adj v w

private theorem degree_five : ∀ v : Fin 16, (neighbors v).card = 5 := by
  decide

set_option maxRecDepth 4096 in
private theorem common_neighbors_card : ∀ u v : Fin 16, (commonNeighbors u v).card =
    if u = v then 5 else if foldedCube.Adj u v then 0 else 2 := by
  decide

private theorem foldedCube_maximal_triangleFree :
    Maximal (fun G : SimpleGraph (Fin 16) ↦ G.CliqueFree 3) foldedCube := by
  constructor
  · intro s hs
    obtain ⟨u, v, w, _, _, _, rfl⟩ := card_eq_three.mp hs.card_eq
    obtain ⟨huv, huw, hvw⟩ := SimpleGraph.is3Clique_triple_iff.mp hs
    have hcard := common_neighbors_card u v
    rw [ite_eq_right huv.ne, ite_eq_left huv] at hcard
    have hw : w ∈ commonNeighbors u v := by
      simp [commonNeighbors, huw, hvw]
    exact (Nat.ne_of_gt (card_pos.mpr ⟨w, hw⟩)) hcard
  · intro H hH hsub u v huv
    by_contra hmissing
    have hcard := common_neighbors_card u v
    rw [ite_eq_right huv.ne, ite_eq_right hmissing] at hcard
    have hpos : 0 < (commonNeighbors u v).card := by rw [hcard]; decide
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    have hadj : foldedCube.Adj u w ∧ foldedCube.Adj v w := by
      simpa [commonNeighbors] using hw
    exact hH {u, v, w} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨huv, hsub hadj.1, hsub hadj.2⟩)

/-- The zero-one adjacency matrix, with natural-number entries. -/
private def edge (u v : Fin 16) : ℕ :=
  if foldedCube.Adj u v then 1 else 0

private theorem edge_symm (u v : Fin 16) : edge u v = edge v u := by
  by_cases h : foldedCube.Adj u v
  · simp [edge, h, h.symm]
  · have h' : ¬ foldedCube.Adj v u := fun h' => h h'.symm
    simp [edge, h, h']

private theorem edge_self (u : Fin 16) : edge u u = 0 := by
  simp [edge]

private theorem sum_edge (u : Fin 16) : ∑ w, edge u w = 5 := by
  rw [← degree_five u]
  simp only [neighbors, card_eq_sum_ones, sum_filter, edge]

/-- Entrywise form of A² + 2A = 3I + 2J over the natural numbers. -/
private theorem adjacency_identity (u v : Fin 16) :
    (∑ w, edge u w * edge v w) + 2 * edge u v = (if u = v then 3 else 0) + 2 := by
  have hcount : (∑ w, edge u w * edge v w) = (commonNeighbors u v).card := by
    simp only [commonNeighbors, card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro w _
    by_cases hu : foldedCube.Adj u w <;> by_cases hv : foldedCube.Adj v w <;>
      simp [edge, hu, hv]
  rw [hcount, common_neighbors_card]
  rcases eq_or_ne u v with rfl | huv
  · simp [edge_self]
  · by_cases h : foldedCube.Adj u v <;> simp [edge, huv, h]

/-- The number of adjacent entries when vertex u occurs c u times. -/
private def load (c : Fin 16 → ℕ) (w : Fin 16) : ℕ :=
  ∑ u, edge u w * c u

private theorem sum_load (c : Fin 16 → ℕ) : ∑ w, load c w = 5 * ∑ u, c u := by
  unfold load
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [← sum_mul, sum_edge]

private theorem edge_sum (c : Fin 16 → ℕ) :
    (∑ v, c v * load c v) = ∑ u, ∑ v, (c u * c v) * edge u v := by
  calc
    _ = ∑ v, ∑ u, c v * (edge u v * c u) := by
      simp only [load, mul_sum]
    _ = ∑ u, ∑ v, c v * (edge u v * c u) := by rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      ring

/-- Weight the common-neighbor identity by every ordered pair of multiplicities. -/
private theorem load_moment (c : Fin 16 → ℕ) :
    (∑ w, load c w * load c w) + 2 * (∑ v, c v * load c v) =
      3 * (∑ u, c u * c u) + 2 * ((∑ u, c u) * ∑ v, c v) := by
  have square :
      (∑ w, load c w * load c w) =
        ∑ u, ∑ v, (c u * c v) * ∑ w, edge u w * edge v w := by
    calc
      _ = ∑ w, ∑ u, ∑ v, (edge u w * c u) * (edge v w * c v) := by
        apply sum_congr rfl
        intro w _
        exact sum_mul_sum univ univ _ _
      _ = ∑ u, ∑ v, ∑ w, (edge u w * c u) * (edge v w * c v) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro u _
        rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro u _
        apply sum_congr rfl
        intro v _
        rw [mul_sum]
        apply sum_congr rfl
        intro w _
        ring
  have diagonal (u : Fin 16) :
      (∑ v, (c u * c v) * (if u = v then 3 else 0)) = 3 * (c u * c u) := by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    ring
  calc
    _ = (∑ u, ∑ v, (c u * c v) * ∑ w, edge u w * edge v w) +
        (∑ u, ∑ v, 2 * ((c u * c v) * edge u v)) := by
      rw [square, edge_sum]
      simp only [mul_sum]
    _ = ∑ u, ∑ v, ((c u * c v) * (∑ w, edge u w * edge v w) +
        2 * ((c u * c v) * edge u v)) := by
      simp only [sum_add_distrib]
    _ = ∑ u, ∑ v, (c u * c v) * ((∑ w, edge u w * edge v w) + 2 * edge u v) := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      ring
    _ = ∑ u, ∑ v, (c u * c v) * ((if u = v then 3 else 0) + 2) := by
      simp only [adjacency_identity]
    _ = (∑ u, 3 * (c u * c u)) + ∑ u, ∑ v, (c u * c v) * 2 := by
      simp only [mul_add, sum_add_distrib, diagonal]
    _ = _ := by
      have constantTerm : (∑ u, ∑ v, (c u * c v) * 2) =
          2 * ((∑ u, c u) * ∑ v, c v) := by
        rw [sum_mul_sum univ univ c c]
        simp only [mul_sum]
        apply sum_congr rfl
        intro u _
        apply sum_congr rfl
        intro v _
        exact Nat.mul_comm _ _
      rw [← mul_sum, constantTerm]

/-- Each unordered edge contributes twice, and the diagonal contributes zero. -/
private theorem even_weighted_edges (c : Fin 16 → ℕ) : Even (∑ v, c v * load c v) := by
  let f := fun u v => (c u * c v) * edge u v
  let forward := fun u v => if u < v then f u v else 0
  have hsplit (u v : Fin 16) : f u v = forward u v + forward v u := by
    rcases lt_trichotomy u v with h | rfl | h
    · simp [forward, h, h.asymm]
    · simp [f, forward, edge_self]
    · simp [forward, f, h, h.asymm, edge_symm u v, mul_comm (c u) (c v)]
  refine ⟨∑ u, ∑ v, forward u v, ?_⟩
  rw [edge_sum]
  change (∑ u, ∑ v, f u v) = _
  simp_rw [hsplit, sum_add_distrib]
  rw [sum_comm (f := fun u v => forward v u)]

/-- For any multiplicities of total 3m, the moment bound forces m ≥ 3.
At m = 3 equality forces the weighted edge sum to be 27, contradicting parity. -/
private theorem exists_large_load {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 3)
    (c : Fin 16 → ℕ) (hc : ∑ u, c u = 3 * m) : ∃ w, m + 1 ≤ load c w := by
  by_contra h
  have hload (w : Fin 16) : load c w ≤ m := by
    have hn : ¬ m + 1 ≤ load c w := fun hw => h ⟨w, hw⟩
    have := Nat.lt_of_not_ge hn
    omega
  have hmass : (∑ w, load c w) = 15 * m := by
    rw [sum_load, hc]
    ring
  have hsquare : (∑ w, load c w * load c w) ≤ 15 * (m * m) := by
    calc
      _ ≤ ∑ w, m * load c w := sum_le_sum fun w _ =>
        Nat.mul_le_mul_right _ (hload w)
      _ = _ := by rw [← mul_sum, hmass]; ring
  have hweighted : (∑ v, c v * load c v) ≤ 3 * (m * m) := by
    calc
      _ ≤ ∑ v, c v * m := sum_le_sum fun v _ => Nat.mul_le_mul_left _ (hload v)
      _ = _ := by rw [← sum_mul, hc]; ring
  have hcount : 3 * m ≤ ∑ u, c u * c u := by
    rw [← hc]
    exact sum_le_sum fun u _ => Nat.le_mul_self (c u)
  have hmoment := load_moment c
  rw [hc] at hmoment
  have hupper : (∑ u, c u * c u) ≤ m * m := by
    nlinarith only [hmoment, hsquare, hweighted]
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · omega
  · omega
  · have hodd : (∑ v, c v * load c v) = 27 := by omega
    obtain ⟨q, hq⟩ := even_weighted_edges c
    omega

private def frequency {n : ℕ} (x : Fin n → Fin 16) (u : Fin 16) : ℕ :=
  (univ.filter fun i => x i = u).card

private theorem sum_frequency {n : ℕ} (x : Fin n → Fin 16) :
    ∑ u, frequency x u = n := by
  simpa [frequency] using sum_card_fiberwise_eq_card_filter univ (univ : Finset (Fin 16)) x

private theorem load_frequency {n : ℕ} (x : Fin n → Fin 16) (v : Fin 16) :
    load (frequency x) v = Nat.card {i // foldedCube.Adj v (x i)} := by
  have hequiv : {i // foldedCube.Adj v (x i)} ≃ ↥(univ.filter fun i => foldedCube.Adj v (x i)) :=
    Equiv.subtypeEquivRight fun i => by simp
  rw [Nat.card_congr hequiv, Nat.card_eq_finsetCard]
  calc
    load (frequency x) v = ∑ u ∈ neighbors v, frequency x u := by
      unfold load neighbors
      rw [sum_filter]
      apply sum_congr rfl
      intro u _
      rw [edge_symm u v]
      by_cases h : foldedCube.Adj v u <;> simp [edge, h]
    _ = _ := by
      simpa only [frequency, neighbors, mem_filter, mem_univ, true_and] using
        sum_card_fiberwise_eq_card_filter univ (neighbors v) x

private theorem foldedCube_hasD3 : HasD foldedCube 3 := by
  intro m hm hm' x
  obtain ⟨v, hv⟩ := exists_large_load hm hm' (frequency x) (sum_frequency x)
  exact ⟨v, (load_frequency x v) ▸ hv⟩

/-- The twelve labels whose low two bits are different from 00. -/
private def witness : Fin 12 → Fin 16 :=
  ![1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15]

private theorem witness_load : ∀ v : Fin 16,
    (univ.filter fun i => foldedCube.Adj v (witness i)).card ≤ 4 := by
  decide

private theorem foldedCube_not_hasD4 : ¬ HasD foldedCube 4 := by
  intro h
  obtain ⟨v, hv⟩ := h 4 (by omega) le_rfl witness
  have hequiv : {i // foldedCube.Adj v (witness i)} ≃
      ↥(univ.filter fun i => foldedCube.Adj v (witness i)) :=
    Equiv.subtypeEquivRight fun i => by simp
  rw [Nat.card_congr hequiv, Nat.card_eq_finsetCard] at hv
  have := witness_load v
  omega

/-- There is a finite maximal triangle-free graph satisfying D₃ and failing D₄. -/
theorem luczak_polcyn_reiher_conjecture_5_3 :
    ∃ V : Type, Finite V ∧
      ∃ G : SimpleGraph V, Maximal (fun H ↦ H.CliqueFree 3) G ∧ HasD G 3 ∧ ¬ HasD G 4 :=
  ⟨Fin 16, inferInstance, foldedCube, foldedCube_maximal_triangleFree,
    foldedCube_hasD3, foldedCube_not_hasD4⟩

end D5.S3.Combinatorics.Graph.TriangleRegularity.BrandtThomasseD3D4
