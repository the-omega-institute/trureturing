/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.List.Sublists]
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum.order35_minimum; instance=D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicCatalog.catalog
   digest: The least order of a zero-forcing log-concavity failure with subcubic complement is 35. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.ScoresOneThroughEight
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.ScoresNine
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.ScoresTenFirst
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.ScoresTenLast
import D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicSizeReduction

/-! # The least order of a subcubic-complement zero-forcing counterexample -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum

open Finset SimpleGraph SubcubicCatalog SubcubicComponentCounts SubcubicLogConcavity

open private scoreHolds representativeBound checkedScores checkScores_append
  from D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.ScoreChecker

open private scores1 scores1_valid scores2 scores2_valid scores3 scores3_valid scores4
   scores4_valid scores5 scores5_valid scores6 scores6_valid scores7 scores7_valid scores8
   scores8_valid
  from D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.ScoresOneThroughEight
open private scores9 scores9_valid
  from D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.ScoresNine
open private scores10First scores10First_valid
  from D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.ScoresTenFirst
open private scores10Last scores10Last_valid
  from D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicCertificates.ScoresTenLast

private theorem small_component_bound
    (hfinite : ∀ m, 1 ≤ m → m ≤ 10 → ∀ code ∈ catalog m, representativeBound m code)
    (n : ℕ) (hn : 5 ≤ n) (hn' : n < 35)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3)
    (C : H.ConnectedComponent) (hC : (vertices H C).card ≤ 10) :
    n.choose 2 * componentCount H 4 C ≤ componentCount H 3 C ^ 2 := by
  let m := (vertices H C).card
  have hm : m ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (vertices H C)
  have hm₁ : 1 ≤ m := card_pos.mpr ⟨C.out, (mem_vertices H C _).mpr C.out_eq⟩
  let _ : Fintype C := Fintype.ofFinite C
  have hcard : Fintype.card C = m := by
    let e : C ≃ (vertices H C : Type _) :=
      Equiv.subtypeEquivRight fun v => (mem_vertices H C v).symm
    rw [Fintype.card_congr e, Fintype.card_coe]
  let e := Fintype.equivFinOfCardEq hcard
  let G := C.toSimpleGraph.comap e.symm
  let f : Fin m ↪ Fin n := e.symm.toEmbedding.trans (Function.Embedding.subtype C.supp)
  let _ : DecidableRel G.Adj := fun a b => by
    dsimp [G, ConnectedComponent.toSimpleGraph, SimpleGraph.induce, SimpleGraph.comap]
    infer_instance
  let iso : G ≃g C.toSimpleGraph := ⟨e.symm, fun {_ _} => Iff.rfl⟩
  have hd (v : Fin m) : (G.neighborFinset v).card ≤ 3 := by
    have hsub : (G.neighborFinset v).map f ⊆ H.neighborFinset (f v) := by
      intro u hu
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hu
      exact (mem_neighborFinset H _ _).mpr ((mem_neighborFinset G _ _).mp hw)
    rw [← card_map f]
    exact (card_le_card hsub).trans (hH _)
  obtain ⟨code, hc, ⟨rep⟩⟩ :=
    covers_through_ten m hm₁ hC G (iso.connected_iff.mpr C.connected_toSimpleGraph) hd
  have h := hfinite m hm₁ hC code hc n (max_le hn hm) hn'
  let repIso := rep.symm.trans iso
  have h3 := component_count_of_iso (decode m code) repIso hH (by simpa using hn) 1 (by decide)
  have h4 := component_count_of_iso (decode m code) repIso hH (by simpa using hn) 2 (by decide)
  rw [h3, h4]
  simpa only [scoreHolds, Fintype.card_fin] using h

section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000

private theorem scores1_checked : ∀ code ∈ catalog 1,
    representativeBound 1 code :=
  checkedScores (rows := scores1) (by decide +kernel) scores1_valid

private theorem scores2_checked : ∀ code ∈ catalog 2,
    representativeBound 2 code :=
  checkedScores (rows := scores2) (by decide +kernel) scores2_valid

private theorem scores3_checked : ∀ code ∈ catalog 3,
    representativeBound 3 code :=
  checkedScores (rows := scores3) (by decide +kernel) scores3_valid

private theorem scores4_checked : ∀ code ∈ catalog 4,
    representativeBound 4 code :=
  checkedScores (rows := scores4) (by decide +kernel) scores4_valid

private theorem scores5_checked : ∀ code ∈ catalog 5,
    representativeBound 5 code :=
  checkedScores (rows := scores5) (by decide +kernel) scores5_valid

private theorem scores6_checked : ∀ code ∈ catalog 6,
    representativeBound 6 code :=
  checkedScores (rows := scores6) (by decide +kernel) scores6_valid

private theorem scores7_checked : ∀ code ∈ catalog 7,
    representativeBound 7 code :=
  checkedScores (rows := scores7) (by decide +kernel) scores7_valid

private theorem scores8_checked : ∀ code ∈ catalog 8,
    representativeBound 8 code :=
  checkedScores (rows := scores8) (by decide +kernel) scores8_valid

private theorem scores9_checked : ∀ code ∈ catalog 9,
    representativeBound 9 code :=
  checkedScores (rows := scores9) (by decide +kernel) scores9_valid

private theorem scores10_checked : ∀ code ∈ catalog 10, representativeBound 10 code :=
  checkedScores (rows := scores10First ++ scores10Last) (by decide +kernel)
    (checkScores_append scores10First_valid scores10Last_valid)

end

/-- The order-35 witness has least order among all ordinary zero-forcing
log-concavity failures for simple graphs with subcubic complements. -/
theorem order35_minimum :
    IsLeast {n : ℕ | ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      (∀ u, (H.neighborFinset u).card ≤ 3) ∧
        ∃ i : ℕ, whiteCoefficient Hᶜ (i + 1) ^ 2 <
          whiteCoefficient Hᶜ i * whiteCoefficient Hᶜ (i + 2)} 35 := by
  apply SubcubicSizeReduction.order35_minimum_of_small_component_bound
  apply small_component_bound
  intro m hm₁ hm₁₀
  interval_cases m
  · exact scores1_checked
  · exact scores2_checked
  · exact scores3_checked
  · exact scores4_checked
  · exact scores5_checked
  · exact scores6_checked
  · exact scores7_checked
  · exact scores8_checked
  · exact scores9_checked
  · exact scores10_checked

#print axioms order35_minimum

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicMinimum
