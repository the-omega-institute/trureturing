/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaBudgets
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaCover
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Enumerate subdivision lengths with a fixed total. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaFiniteCertificate
import Mathlib.Algebra.BigOperators.Fin

open SimpleGraph Finset MostafaPerfectReversal MostafaUnicyclic MostafaSubdivision
open scoped BigOperators

namespace MostafaLeaf

/-- Ordered weak compositions. Each recursive call spends one entry of the
budget, so the search branches only over feasible prefixes. -/
def budgets : (m total : ℕ) → List (Fin m → ℕ)
  | 0, total => if total = 0 then [Fin.elim0] else []
  | m + 1, total =>
    (List.range (total + 1)).flatMap fun first =>
      (budgets m (total - first)).map (Fin.cons first)

theorem mem_budgets {m total : ℕ} {a : Fin m → ℕ} :
    a ∈ budgets m total ↔ ∑ i, a i = total := by
  induction m generalizing total with
  | zero =>
    have h : a = Fin.elim0 := funext fun i => Fin.elim0 i
    subst a
    simp [budgets, eq_comm]
  | succ m ih =>
    rw [budgets, Fin.sum_univ_succ]
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨first, hfirst, tail, ht, rfl⟩
      have := ih.mp ht
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · intro h
      refine ⟨a 0, by omega, fun i => a i.succ, ih.mpr (by omega), ?_⟩
      exact Fin.cons_self_tail a

theorem code_card {k m : ℕ} (c : Code k m) :
    Fintype.card c.Vertex = k + ∑ i, c.extra i := by
  simp [Code.Vertex, Fintype.card_sigma]

private theorem count_core {k m : ℕ} (c : Code k m) (P : ℕ → Prop)
    [DecidablePred P] (hP : ¬ P 2)
    (hint : ∀ i (j : Fin (c.extra i)), c.graph.degree (Sum.inr ⟨i,j⟩) = 2) :
    (univ.filter fun v : c.Vertex => P (c.graph.degree v)).card =
      (univ.filter fun i : Fin k => P (c.graph.degree (Sum.inl i))).card := by
  symm
  apply Finset.card_bij (fun i _ => Sum.inl i)
  · intro i hi
    simpa using hi
  · intro i _ j _ h
    exact Sum.inl.inj h
  · rintro (i | ⟨i,j⟩) hi
    · exact ⟨i, by simpa using hi, rfl⟩
    · simp [hint, hP] at hi

/-- The part of the residual profile independent of the betweenness scores. -/
def sizeProfile (k n L H K : ℕ) : Prop :=
  (k = 3 ∧ L = 1 ∧ H = 2 ∧ K = 1 ∧ 10 ≤ n ∧ n ≤ 13) ∨
  (k = 4 ∧ L = 1 ∧ H = 3 ∧ K = 0 ∧ 10 ≤ n ∧ n ≤ 15) ∨
  (k = 5 ∧ L = 2 ∧ H = 3 ∧ K = 1 ∧ n = 10) ∨
  (k = 6 ∧ L = 2 ∧ H = 4 ∧ K = 0 ∧ n = 10)

set_option maxHeartbeats 1000000 in
theorem candidate_sizeProfile {k : ℕ} {c : Code k (k+1)} (hc : Candidate c) :
    sizeProfile k (Fintype.card c.Vertex)
      (univ.filter fun i : Fin k => c.graph.degree (Sum.inl i) = 1).card
      (univ.filter fun i : Fin k => 3 ≤ c.graph.degree (Sum.inl i)).card
      (univ.filter fun i : Fin k => 4 ≤ c.graph.degree (Sum.inl i)).card := by
  obtain ⟨_,_,_,_,hcore,hint,_,_,_,hr⟩ := hc
  let d (i : Fin k) := c.graph.degree (Sum.inl i)
  let L := univ.filter fun i => d i = 1
  let H := univ.filter fun i => 3 ≤ d i
  let K := univ.filter fun i => 4 ≤ d i
  have hL := count_core c (· = 1) (by decide) hint
  have hH := count_core c (3 ≤ ·) (by decide) hint
  have hK := count_core c (4 ≤ ·) (by decide) hint
  change (univ.filter fun v : c.Vertex => c.graph.degree v = 1).card = L.card at hL
  change (univ.filter fun v : c.Vertex => 3 ≤ c.graph.degree v).card = H.card at hH
  change (univ.filter fun v : c.Vertex => 4 ≤ c.graph.degree v).card = K.card at hK
  simp only [leaves, hubs, exceptionalHubs, hL, hH, hK] at hr
  have hunion : L ∪ H = univ := by
    ext i
    have hi := hcore i
    simp only [L,H,mem_union,mem_filter,mem_univ,true_and,iff_true,d]
    change d i = 1 ∨ d i = 3 ∨ d i = 4 at hi
    dsimp [d] at hi
    omega
  have hdis : Disjoint L H := by
    simp only [Finset.disjoint_left,L,H,mem_filter,mem_univ,true_and]
    intro i
    omega
  have hcard := Finset.card_union_of_disjoint hdis
  rw [hunion,card_univ,Fintype.card_fin] at hcard
  change sizeProfile k (Fintype.card c.Vertex) L.card H.card K.card
  unfold Residual at hr
  unfold sizeProfile
  omega

/-- Small subdivision-budget portfolio, indexed by the number of core vertices. -/
def residualBudgets (k : ℕ) : List (Fin (k+1) → ℕ) :=
  let totals := match k with
    | 3 => [7, 8, 9, 10]
    | 4 => [6, 7, 8, 9, 10, 11]
    | 5 => [5]
    | 6 => [4]
    | _ => []
  totals.flatMap (budgets (k+1))

theorem candidate_mem_residualBudgets {k : ℕ} {c : Code k (k+1)} (hc : Candidate c) :
    c.extra ∈ residualBudgets k := by
  have h := candidate_sizeProfile hc
  unfold sizeProfile at h
  rw [code_card] at h
  obtain h | h | h | h := h
  all_goals
    obtain ⟨rfl,_,_,_,hs⟩ := h
    let total := ∑ i, c.extra i
    refine List.mem_flatMap.mpr ⟨total, ?_, mem_budgets.mpr rfl⟩
    dsimp [residualBudgets, total] at *
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem strict_small_leaves_of_budget_certificate
    {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcheck : ∀ (k : Fin 7) (l r : Fin (k.val+1) → Fin k.val)
      (extra : Fin (k.val+1) → ℕ), extra ∈ residualBudgets k.val →
        checkCode (⟨l,r,extra⟩ : Code k.val (k.val+1)) = true)
    (hG : G.Connected) (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 10 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 16)
    (hleaf : ∃ v, G.degree v = 1) :
    4 * discordant (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) <
      (Fintype.card V - 6) * concordant (fun v => G.degree v)
        (MostafaSpearmanGraph.betweenness G) := by
  apply strict_small_leaves_of_candidates G ?_ hG hm hn hn' hleaf
  intro k c hc
  have hk : k ≤ 6 := hc.2.2.2.1
  exact checkCode_sound
    (hcheck ⟨k, by omega⟩ c.left c.right c.extra (candidate_mem_residualBudgets hc)) hc

end MostafaLeaf
