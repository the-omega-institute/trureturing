/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessWitness
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove attainment by the canonical triangle barbell. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.CanonicalBarbell
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.LeaflessComposition

open SimpleGraph Finset MostafaBarbell MostafaPerfectReversal MostafaSpearmanGraph
open scoped BigOperators

namespace MostafaLeafless

private theorem canonical_degree {n : ℕ} (hn : 10 ≤ n) (x : Fin n) :
    (canonicalBarbell n).degree x =
      2 + (if x.val = 2 then 1 else 0) + (if x.val + 3 = n then 1 else 0) := by
  classical
  rw [← card_neighborFinset_eq_degree]
  by_cases h₀ : x.val = 0
  · let a : Fin n := ⟨1, by omega⟩
    let b : Fin n := ⟨2, by omega⟩
    have he : (canonicalBarbell n).neighborFinset x = {a, b} := by
      ext y
      simp only [mem_neighborFinset, canonical_adj, mem_insert, mem_singleton, Fin.ext_iff]
      dsimp [a, b]
      omega
    rw [he]
    have hab : a ≠ b := by simp [Fin.ext_iff, a, b]
    have h2 : x.val ≠ 2 := by omega
    have h3 : x.val + 3 ≠ n := by omega
    simp [hab, h2, h3]
  by_cases hend : x.val + 1 = n
  · let a : Fin n := ⟨n - 2, by omega⟩
    let b : Fin n := ⟨n - 3, by omega⟩
    have he : (canonicalBarbell n).neighborFinset x = {a, b} := by
      ext y
      have := y.isLt
      simp only [mem_neighborFinset, canonical_adj, mem_insert, mem_singleton, Fin.ext_iff]
      dsimp [a, b]
      omega
    rw [he]
    have hab : a ≠ b := by
      intro h
      have he := congrArg Fin.val h
      change n - 2 = n - 3 at he
      omega
    have h2 : x.val ≠ 2 := by omega
    have h3 : x.val + 3 ≠ n := by omega
    simp [hab, h2, h3]
  let a : Fin n := ⟨x.val - 1, by have := x.isLt; omega⟩
  let b : Fin n := ⟨x.val + 1, by have := x.isLt; omega⟩
  have hab : a ≠ b := by
    intro h
    have he := congrArg Fin.val h
    change x.val - 1 = x.val + 1 at he
    omega
  by_cases h2 : x.val = 2
  · let c : Fin n := ⟨0, by omega⟩
    have he : (canonicalBarbell n).neighborFinset x = {a, b, c} := by
      ext y
      simp only [mem_neighborFinset, canonical_adj, mem_insert, mem_singleton, Fin.ext_iff]
      dsimp [a, b, c]
      omega
    rw [he]
    have hac : a ≠ c := by
      intro h
      have he := congrArg Fin.val h
      change x.val - 1 = 0 at he
      omega
    have hbc : b ≠ c := by
      intro h
      have he := congrArg Fin.val h
      change x.val + 1 = 0 at he
      omega
    have h3 : (5 : ℕ) ≠ n := by omega
    simp [hab, hac, hbc, h2, h3]
  by_cases h3 : x.val + 3 = n
  · let c : Fin n := ⟨n - 1, by omega⟩
    have he : (canonicalBarbell n).neighborFinset x = {a, b, c} := by
      ext y
      simp only [mem_neighborFinset, canonical_adj, mem_insert, mem_singleton, Fin.ext_iff]
      dsimp [a, b, c]
      omega
    rw [he]
    have hac : a ≠ c := by
      intro h
      have he := congrArg Fin.val h
      change x.val - 1 = n - 1 at he
      omega
    have hbc : b ≠ c := by
      intro h
      have he := congrArg Fin.val h
      change x.val + 1 = n - 1 at he
      omega
    simp [hab, hac, hbc, h2, h3]
  have he : (canonicalBarbell n).neighborFinset x = {a, b} := by
    ext y
    simp only [mem_neighborFinset, canonical_adj, mem_insert, mem_singleton, Fin.ext_iff]
    dsimp [a, b]
    omega
  rw [he]
  simp [hab, h2, h3]

theorem canonicalBarbell_leafless {n : ℕ} (hn : 10 ≤ n) :
    ∀ x, (canonicalBarbell n).degree x ≠ 1 := by
  intro x
  rw [canonical_degree hn x]
  omega

theorem canonicalBarbell_bicyclic {n : ℕ} (hn : 10 ≤ n) :
    (canonicalBarbell n).edgeFinset.card = n + 1 := by
  let u : Fin n := ⟨2, by omega⟩
  let v : Fin n := ⟨n - 3, by omega⟩
  have hsum := (canonicalBarbell n).sum_degrees_eq_twice_card_edges
  simp_rw [canonical_degree hn, Finset.sum_add_distrib] at hsum
  have hu (x : Fin n) : x.val = 2 ↔ x = u :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have hv (x : Fin n) : x.val + 3 = n ↔ x = v := by
    simp only [Fin.ext_iff, v]
    omega
  simp only [hu, hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  change n * 2 + 1 + 1 = 2 * (canonicalBarbell n).edgeFinset.card at hsum
  omega

/-- A canonical order-`n` witness attains the sharp leafless bound. -/
theorem canonicalBarbell_attains {n : ℕ} (hn : 10 ≤ n) :
    (canonicalBarbell n).Connected ∧
    (canonicalBarbell n).edgeFinset.card = n + 1 ∧
    (∀ x, (canonicalBarbell n).degree x ≠ 1) ∧
    (∃ u v, TriangleBarbell (canonicalBarbell n) u v) ∧
    gamma (fun x => (canonicalBarbell n).degree x) (betweenness (canonicalBarbell n)) =
      (10 - (n : ℝ)) / ((n : ℝ) - 2) := by
  have hconn := canonicalBarbell_connected hn
  have hedge := canonicalBarbell_bicyclic hn
  have hleaf := canonicalBarbell_leafless hn
  have htri := canonicalBarbell_triangle hn
  refine ⟨hconn, hedge, hleaf, htri, ?_⟩
  have h := gamma_leafless_bicyclic hconn (by simpa using hedge) hleaf (by simpa using hn)
  simpa using h.2.mpr htri

end MostafaLeafless
