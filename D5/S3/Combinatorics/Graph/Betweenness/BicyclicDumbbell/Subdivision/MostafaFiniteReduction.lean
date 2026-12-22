/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaFiniteReduction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Reduce exceptional small-order graphs to finite subdivision codes. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaProfile
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaSubdivisionCode
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leaves.MostafaIso
import Mathlib.Data.Nat.Pairing

open SimpleGraph Finset MostafaPerfectReversal MostafaUnicyclic MostafaSubdivision
open scoped BigOperators Sym2

namespace MostafaLeaf

set_option linter.unusedSectionVars false

/-- A computable total order on the vertices of any subdivision code. -/
@[instance_reducible]
def codeOrder {k m : ℕ} (c : Code k m) : LinearOrder c.Vertex := by
  let key : c.Vertex → ℕ := fun x => match x with
    | Sum.inl a => 2 * a.val
    | Sum.inr ⟨i,j⟩ => 2 * Nat.pair i.val j.val + 1
  refine LinearOrder.lift' key ?_
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      change 2 * a.val = 2 * b.val at h
      exact congrArg Sum.inl (Fin.ext (by omega))
    | inr b =>
      rcases b with ⟨i,j⟩
      change 2 * a.val = 2 * Nat.pair i.val j.val + 1 at h
      omega
  | inr a =>
    rcases a with ⟨i,j⟩
    cases y with
    | inl b =>
      change 2 * Nat.pair i.val j.val + 1 = 2 * b.val at h
      omega
    | inr b =>
      rcases b with ⟨i',j'⟩
      change 2 * Nat.pair i.val j.val + 1 = 2 * Nat.pair i'.val j'.val + 1 at h
      obtain ⟨hi,hj⟩ := Nat.pair_eq_pair.mp (show Nat.pair i.val j.val = Nat.pair i'.val j'.val by omega)
      have hidx : i = i' := Fin.ext hi
      subst i'
      have hj' : j = j' := Fin.ext hj
      subst j'
      rfl

/-- Computable concordant and discordant counts, using exact rational walk fractions. -/
def codeC {k m : ℕ} (c : Code k m) : ℕ :=
  letI := codeOrder c
  concordant (fun v => c.graph.degree v) (MostafaBoundedGeodesics.score c.graph)

def codeD {k m : ℕ} (c : Code k m) : ℕ :=
  letI := codeOrder c
  discordant (fun v => c.graph.degree v) (MostafaBoundedGeodesics.score c.graph)

theorem codeC_native {k m : ℕ} (c : Code k m) :
    codeC c = letI := codeOrder c
      concordant (fun v => c.graph.degree v) (MostafaSpearmanGraph.betweenness c.graph) := by
  let := codeOrder c
  unfold codeC
  rw [show MostafaBoundedGeodesics.score c.graph = MostafaSpearmanGraph.betweenness c.graph from
    funext (MostafaBoundedGeodesics.score_eq_betweenness c.graph)]

theorem codeD_native {k m : ℕ} (c : Code k m) :
    codeD c = letI := codeOrder c
      discordant (fun v => c.graph.degree v) (MostafaSpearmanGraph.betweenness c.graph) := by
  let := codeOrder c
  unfold codeD
  rw [show MostafaBoundedGeodesics.score c.graph = MostafaSpearmanGraph.betweenness c.graph from
    funext (MostafaBoundedGeodesics.score_eq_betweenness c.graph)]

/-- The candidate restrictions. Every endpoint and length is finite-bounded.
The no-diagonal and disjointness requirements enforce simplicity of the expansion. -/
def Candidate {k : ℕ} (c : Code k (k+1)) : Prop :=
  let n := Fintype.card c.Vertex
  let d := fun v => c.graph.degree v
  let b := MostafaSpearmanGraph.betweenness c.graph
  c.graph.Connected ∧ 10 ≤ n ∧ n ≤ 15 ∧ k ≤ 6 ∧
  (∀ i : Fin k, d (Sum.inl i) = 1 ∨ d (Sum.inl i) = 3 ∨ d (Sum.inl i) = 4) ∧
  (∀ i (j : Fin (c.extra i)), d (Sum.inr ⟨i,j⟩) = 2) ∧
  (∀ i, (c.edgeList i).Nodup ∧ ∀ e ∈ c.edgeList i, ¬ e.IsDiag) ∧
  (∀ i j, i ≠ j → List.Disjoint (c.edgeList i) (c.edgeList j)) ∧
  (∀ i, c.extra i ≤ 15) ∧
  Residual n (leaves d).card (hubs d).card (exceptionalHubs d).card (zeroTwos d b).card

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A failure at orders ten through sixteen yields an explicit bounded
subdivision candidate with the same native comparison failure. -/
theorem counterexample_yields_candidate (hG : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 10 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 16)
    (hleaf : ∃ v, G.degree v = 1)
    (hbad : (Fintype.card V - 6) * concordant (fun v => G.degree v)
      (MostafaSpearmanGraph.betweenness G) ≤
      4 * discordant (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G)) :
    ∃ (k : ℕ) (c : Code k (k+1)), Candidate c ∧
      (Fintype.card c.Vertex - 6) * codeC c ≤ 4 * codeD c := by
  obtain ⟨_,hd,hcore,hnmax⟩ := small_failure_profile G hG hm hn hn' hleaf hbad
  have hex : ∃ v, G.degree v ≠ 2 := by
    obtain ⟨v,hv⟩ := hleaf
    exact ⟨v,by omega⟩
  obtain ⟨c,e,hce,hie,hnd,hdis⟩ := bicyclic_code hG hex hm
  let := codeOrder c
  have hconn : c.graph.Connected := hG.map e.symm.toHom e.symm.surjective
  have hnEq : Fintype.card c.Vertex = Fintype.card V := Fintype.card_congr e.toEquiv
  have hcdeg (i : Fin _) : c.graph.degree (Sum.inl i) = 1 ∨
      c.graph.degree (Sum.inl i) = 3 ∨ c.graph.degree (Sum.inl i) = 4 := by
    rw [← e.degree_eq]
    have hh := hd (e (Sum.inl i))
    have hh' := hce i
    omega
  have hideg (i : Fin _) (j : Fin (c.extra i)) :
      c.graph.degree (Sum.inr ⟨i,j⟩) = 2 := by
    rw [← e.degree_eq]
    exact hie i j
  have hcleaf : ∃ v, c.graph.degree v = 1 := by
    obtain ⟨v,hv⟩ := hleaf
    exact ⟨e.symm v,by rw [← e.degree_eq]; simpa using hv⟩
  have hm' : c.graph.edgeFinset.card = Fintype.card c.Vertex + 1 := by
    rw [e.card_edgeFinset_eq, hnEq, hm]
  obtain ⟨hC,hD⟩ := counts_iso e hconn
  have hbad' : (Fintype.card c.Vertex - 6) *
      concordant (fun v => c.graph.degree v) (MostafaSpearmanGraph.betweenness c.graph) ≤
      4 * discordant (fun v => c.graph.degree v) (MostafaSpearmanGraph.betweenness c.graph) := by
    rwa [hnEq,hC,hD]
  have hr := residual_of_bicyclic_failure c.graph hconn hm' (by omega) (by omega) hcleaf hbad'
  have hlen (i : Fin _) : c.extra i ≤ 15 := by
    let f : Fin (c.extra i) → c.Vertex := fun j => Sum.inr ⟨i,j⟩
    have hf : Function.Injective f := by intro a b h; simpa [f] using h
    have hcard := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin] at hcard
    omega
  refine ⟨_,c, ⟨hconn, by omega, by omega, hcore,hcdeg,hideg,hnd,hdis,hlen,hr⟩,?_⟩
  rw [codeC_native,codeD_native]
  exact hbad'

/-- The finite leaf interval follows from exact rational comparisons on the
bounded subdivision candidates. -/
theorem strict_small_leaves_of_candidates
    (hcheck : ∀ (k : ℕ) (c : Code k (k+1)), Candidate c →
      4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c)
    (hG : G.Connected) (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 10 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 16)
    (hleaf : ∃ v, G.degree v = 1) :
    4 * discordant (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) <
      (Fintype.card V - 6) * concordant (fun v => G.degree v)
        (MostafaSpearmanGraph.betweenness G) := by
  by_contra! h
  obtain ⟨k,c,hc,hbad⟩ := counterexample_yields_candidate G hG hm hn hn' hleaf h
  exact (not_lt_of_ge hbad) (hcheck k c hc)

end
end MostafaLeaf
