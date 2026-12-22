/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaFiniteCertificate
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaCover
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaCover.strict_candidates_of_coverCheck; instance=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaFiniteCertificate.coverCheckerSample
   digest: State and transfer the finite strict score certificate. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaFiniteReduction

open SimpleGraph Finset MostafaPerfectReversal MostafaUnicyclic MostafaSubdivision
open scoped Sym2

namespace MostafaLeaf

/-- The finite encoding uses at most six core labels, one more edge than core
labels, and individual subdivision counts in Fin 16. -/
def decode (k : Fin 7) (l r : Fin (k.val+1) → Fin k.val)
    (lengths : Fin (k.val+1) → Fin 16) : Code k.val (k.val+1) :=
  ⟨l,r,fun i => (lengths i).val⟩

/-- All restrictions of Candidate admit finite checks. The score count uses the
same rational walk layer function as codeC and codeD. -/
def finiteGuard {k : ℕ} (c : Code k (k+1)) : Prop :=
  letI := codeOrder c
  let n := Fintype.card c.Vertex
  let d := fun v => c.graph.degree v
  let b := MostafaBoundedGeodesics.score c.graph
  (∀ s t : c.Vertex, (MostafaBoundedGeodesics.firstWalkLength c.graph s t).isSome = true) ∧
  10 ≤ n ∧ n ≤ 15 ∧ k ≤ 6 ∧
  (∀ i : Fin k, d (Sum.inl i) = 1 ∨ d (Sum.inl i) = 3 ∨ d (Sum.inl i) = 4) ∧
  (∀ i (j : Fin (c.extra i)), d (Sum.inr ⟨i,j⟩) = 2) ∧
  (∀ i, (c.edgeList i).Nodup) ∧
  (∀ i, ∀ e ∈ c.edgeList i, ¬ e.IsDiag) ∧
  (∀ i j, i ≠ j → ∀ e ∈ c.edgeList i, e ∉ c.edgeList j) ∧
  (∀ i, c.extra i ≤ 15) ∧
  Residual n (univ.filter (fun v => d v = 1)).card
    (univ.filter (fun v => 3 ≤ d v)).card
    (univ.filter (fun v => 4 ≤ d v)).card
    (univ.filter (fun v => d v = 2 ∧ b v = 0)).card

instance residualDecidable (n L H K Z : ℕ) : Decidable (Residual n L H K Z) := by
  unfold Residual
  infer_instance

set_option maxRecDepth 2048 in
instance {k : ℕ} (c : Code k (k+1)) : Decidable (finiteGuard c) := by
  unfold finiteGuard
  dsimp only
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

theorem candidate_guard {k : ℕ} {c : Code k (k+1)} (hc : Candidate c) : finiteGuard c := by
  let := codeOrder c
  have hscore : MostafaBoundedGeodesics.score c.graph = MostafaSpearmanGraph.betweenness c.graph :=
    funext (MostafaBoundedGeodesics.score_eq_betweenness c.graph)
  obtain ⟨hconn,hn,hn',hk,hcore,hint,hnd,hdis,hlen,hr⟩ := hc
  have hreach (s t : c.Vertex) :
      (MostafaBoundedGeodesics.firstWalkLength c.graph s t).isSome = true := by
    rw [MostafaBoundedGeodesics.firstWalkLength_eq, ite_eq_left (hconn.preconnected s t)]
    rfl
  unfold finiteGuard
  rw [hscore]
  exact ⟨hreach,hn,hn',hk,hcore,hint,(fun i => (hnd i).1),(fun i => (hnd i).2),fun i j hij => List.disjoint_left.mp (hdis i j hij),
    hlen,hr⟩

/-- A computable passing condition for each finite code. -/
def checkCode {k : ℕ} (c : Code k (k+1)) : Bool :=
  !decide (finiteGuard c) ||
    decide (4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c)

theorem checkCode_sound {k : ℕ} {c : Code k (k+1)} (h : checkCode c = true)
    (hc : Candidate c) : 4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  have hg := candidate_guard hc
  simpa [checkCode,hg] using h

private theorem candidate_of_finiteGuard {k : ℕ} {c : Code k (k+1)} (hg : finiteGuard c) :
    Candidate c := by
  let := codeOrder c
  have hscore := funext (MostafaBoundedGeodesics.score_eq_betweenness c.graph)
  unfold finiteGuard at hg
  rw [hscore] at hg
  obtain ⟨hreach, hn, hn', hk, hcore, hint, hnd, hdiag, hdis, hlen, hr⟩ := hg
  haveI : Nonempty c.Vertex := Fintype.card_pos_iff.mp (by omega)
  have hconn : c.graph.Connected :=
    ⟨fun s t => by
      by_contra h
      have hs := hreach s t
      simp [MostafaBoundedGeodesics.firstWalkLength_eq, h] at hs⟩
  exact ⟨hconn, hn, hn', hk, hcore, hint, fun i => ⟨hnd i, hdiag i⟩,
    fun i j hij => List.disjoint_left.mpr (hdis i j hij), hlen, hr⟩

private def sampleCode : Code 3 4 :=
  ⟨![0, 1, 1, 2], ![1, 2, 2, 2], ![0, 0, 1, 6]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
-- The bounded walk search checks every endpoint pair of the sample.
/-- The checker gives the strict inequality for a ten-vertex subdivision candidate. -/
def coverCheckerSample :
    {c : Code 3 4 // Candidate c ∧ checkCode c = true ∧
      4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c} := by
  have hc : Candidate sampleCode := candidate_of_finiteGuard (by decide +kernel)
  have hcheck : checkCode sampleCode = true := by decide +kernel
  exact ⟨sampleCode, hc, hcheck, checkCode_sound hcheck hc⟩

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The precise finite certificate obligation for the remaining leaf cases.
This quantifies over an explicitly finite domain of endpoint and length arrays. -/
theorem strict_small_leaves_of_finite_certificate
    (hcheck : ∀ (k : Fin 7) (l r : Fin (k.val+1) → Fin k.val)
      (lengths : Fin (k.val+1) → Fin 16), checkCode (decode k l r lengths) = true)
    (hG : G.Connected) (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 10 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 16)
    (hleaf : ∃ v, G.degree v = 1) :
    4 * discordant (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) <
      (Fintype.card V - 6) * concordant (fun v => G.degree v)
        (MostafaSpearmanGraph.betweenness G) := by
  apply strict_small_leaves_of_candidates G ?_ hG hm hn hn' hleaf
  intro k c hc
  have hk : k ≤ 6 := hc.2.2.2.1
  have hlen : ∀ i, c.extra i ≤ 15 := hc.2.2.2.2.2.2.2.2.1
  let ki : Fin 7 := ⟨k,by omega⟩
  let lens (i : Fin (k+1)) : Fin 16 := ⟨c.extra i,by have := hlen i; omega⟩
  have hd : decode ki c.left c.right lens = c := by cases c; rfl
  have h := hcheck ki c.left c.right lens
  rw [hd] at h
  exact checkCode_sound h hc

end
end MostafaLeaf
