/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/MostafaFastCertificate
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbits.strict_candidates_of_orbitCheck; instance=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/TrySingleCode.representative
   digest: Prove soundness of the fast finite strict score check. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.MostafaFastGeodesics

open SimpleGraph Finset MostafaPerfectReversal MostafaSubdivision
open scoped BigOperators

namespace MostafaLeaf

set_option maxRecDepth 4096

/-- This guard evaluates size and counts of core degrees before geodesics. -/
def cheapGuard {k : ℕ} (c : Code k (k+1)) : Prop :=
  let n := k + ∑ i, c.extra i
  let d := fun i : Fin k => c.graph.degree (Sum.inl i)
  Residual n (univ.filter fun i => d i = 1).card
    (univ.filter fun i => 3 ≤ d i).card (univ.filter fun i => 4 ≤ d i).card 0

instance {k : ℕ} (c : Code k (k+1)) : Decidable (cheapGuard c) := by
  unfold cheapGuard
  infer_instance

theorem code_order_eq {k m : ℕ} (c : Code k m) :
    Fintype.card c.Vertex = k + ∑ i, c.extra i := by
  simp [Code.Vertex, Fintype.card_sigma]

private theorem card_filter_core {k m : ℕ} (c : Code k m)
    (p : c.Vertex → Prop) [DecidablePred p] (h : ∀ x, ¬ p (Sum.inr x)) :
    (univ.filter fun i : Fin k => p (Sum.inl i)).card = (univ.filter p).card := by
  apply Finset.card_bij (fun i _ => Sum.inl i)
  · intro i hi
    simpa only [mem_filter, mem_univ, true_and] using hi
  · intro i _ j _ hij
    exact Sum.inl.inj hij
  · intro v hv
    cases v with
    | inl i => exact ⟨i, by simpa only [mem_filter, mem_univ, true_and] using hv, rfl⟩
    | inr x => exact (h x (mem_filter.mp hv).2).elim

theorem cheapGuard_of_finiteGuard {k : ℕ} (c : Code k (k+1)) (h : finiteGuard c) :
    cheapGuard c := by
  obtain ⟨_,_,_,_,_,hi,_,_,_,_,hr⟩ := h
  dsimp only [cheapGuard]
  rw [← code_order_eq c]
  have hi' : ∀ x : Σ i : Fin (k+1), Fin (c.extra i), c.graph.degree (Sum.inr x) = 2 := by
    rintro ⟨i,j⟩
    exact hi i j
  rw [card_filter_core c (fun v => c.graph.degree v = 1) (fun x => by
        rw [hi' x]; decide),
      card_filter_core c (fun v => 3 ≤ c.graph.degree v) (fun x => by
        rw [hi' x]; decide),
      card_filter_core c (fun v => 4 ≤ c.graph.degree v) (fun x => by
        rw [hi' x]; decide)]
  dsimp only at hr
  unfold Residual at hr ⊢
  omega

/-- Cheap tests independent of shortest-walk counts. -/
def shapeGuard {k : ℕ} (c : Code k (k+1)) : Prop :=
  let n := k + ∑ i, c.extra i
  let d := fun v => c.graph.degree v
  10 ≤ n ∧ n ≤ 15 ∧ k ≤ 6 ∧
  (∀ i : Fin k, d (Sum.inl i) = 1 ∨ d (Sum.inl i) = 3 ∨ d (Sum.inl i) = 4) ∧
  (∀ i (j : Fin (c.extra i)), d (Sum.inr ⟨i,j⟩) = 2) ∧
  (∀ i, (c.edgeList i).Nodup) ∧
  (∀ i, ∀ e ∈ c.edgeList i, ¬ e.IsDiag) ∧
  (∀ i j, i ≠ j → ∀ e ∈ c.edgeList i, e ∉ c.edgeList j) ∧
  (∀ i, c.extra i ≤ 15)

instance {k : ℕ} (c : Code k (k+1)) : Decidable (shapeGuard c) := by
  unfold shapeGuard
  dsimp only
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

open MostafaFastGeodesics

def fastCheckCode {k : ℕ} (c : Code k (k+1)) : Bool :=
  if cheapGuard c ∧ shapeGuard c then
    letI := codeOrder c
    let a := MostafaFastGeodesics.geodesicTable c.graph
    let scores := scoreVectorFrom a
    let b := fun v => scores.get (vertexIndex v)
    let n := Fintype.card c.Vertex
    let d := fun v => c.graph.degree v
    !(decide (∀ s t : c.Vertex, (lookup a s t).isSome = true) &&
      decide (Residual n (univ.filter (fun v => d v = 1)).card
        (univ.filter (fun v => 3 ≤ d v)).card
        (univ.filter (fun v => 4 ≤ d v)).card
        (univ.filter (fun v => d v = 2 ∧ b v = 0)).card)) ||
    decide (4 * discordant d b < (n - 6) * concordant d b)
  else true

theorem fastCheckCode_eq {k : ℕ} (c : Code k (k+1)) : fastCheckCode c = checkCode c := by
  let := codeOrder c
  have href :
      (∀ s t : c.Vertex, (lookup (MostafaFastGeodesics.geodesicTable c.graph) s t).isSome = true)
        ↔ (∀ s t : c.Vertex,
          (MostafaBoundedGeodesics.firstWalkLength c.graph s t).isSome = true) := by
    constructor <;> intro h s t <;> have hs := h s t <;>
      by_cases hst : c.graph.Reachable s t <;>
      simp [lookup_geodesicTable, MostafaBoundedGeodesics.firstWalkLength_eq, hst] at hs ⊢
  have hscore := MostafaFastGeodesics.fastScore_eq_score c.graph
  unfold fastCheckCode checkCode
  split_ifs with h
  · have hg : finiteGuard c ↔
      (∀ s t : c.Vertex, (MostafaBoundedGeodesics.firstWalkLength c.graph s t).isSome = true) ∧
      Residual (Fintype.card c.Vertex) (univ.filter (fun v => c.graph.degree v = 1)).card
        (univ.filter (fun v => 3 ≤ c.graph.degree v)).card
        (univ.filter (fun v => 4 ≤ c.graph.degree v)).card
        (univ.filter (fun v => c.graph.degree v = 2 ∧ MostafaBoundedGeodesics.score c.graph v = 0)).card := by
      have hs := h.2
      dsimp only [shapeGuard] at hs
      simp only [← code_order_eq c] at hs
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hs
      constructor
      · rintro ⟨hr,_,_,_,_,_,_,_,_,_,hp⟩
        exact ⟨hr,hp⟩
      · rintro ⟨hr,hp⟩
        exact ⟨hr,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hp⟩
    rw [Bool.eq_iff_iff]
    dsimp only
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not]
    change ((¬ (∀ s t : c.Vertex,
        (lookup (MostafaFastGeodesics.geodesicTable c.graph) s t).isSome = true)
        ∨ ¬ Residual _ _ _ _ (univ.filter (fun v => c.graph.degree v = 2 ∧
          MostafaFastGeodesics.fastScore c.graph v = 0)).card)
        ∨ 4 * discordant _ (MostafaFastGeodesics.fastScore c.graph) <
            _ * concordant _ (MostafaFastGeodesics.fastScore c.graph)) ↔ _
    rw [href, hscore, hg]
    simp only [not_and_or, codeD, codeC]
  · have hg : ¬ finiteGuard c := by
      intro hc
      apply h
      refine ⟨cheapGuard_of_finiteGuard c hc, ?_⟩
      obtain ⟨_,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,_⟩ := hc
      dsimp only [shapeGuard]
      rw [← code_order_eq c]
      exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩
    simp [hg]

theorem fastCheckCode_sound {k : ℕ} {c : Code k (k+1)} (h : fastCheckCode c = true)
    (hc : Candidate c) : 4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c :=
  checkCode_sound ((fastCheckCode_eq c).symm ▸ h) hc

/-- The new Boolean checker can discharge the original universal certificate verbatim. -/
theorem original_checks_of_fast_checks
    (hfast : ∀ (k : Fin 7) (l r : Fin (k.val+1) → Fin k.val)
      (lengths : Fin (k.val+1) → Fin 16), fastCheckCode (decode k l r lengths) = true) :
    ∀ (k : Fin 7) (l r : Fin (k.val+1) → Fin k.val)
      (lengths : Fin (k.val+1) → Fin 16), checkCode (decode k l r lengths) = true := by
  intro k l r lengths
  rw [← fastCheckCode_eq]
  exact hfast k l r lengths


end MostafaLeaf
