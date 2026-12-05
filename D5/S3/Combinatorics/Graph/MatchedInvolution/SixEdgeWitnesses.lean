/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses
   mirror-E: none(waiver:deficit-six-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.originalCount_deficitSix; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/SixEdgeWitnesses.sixEdgeWitness_nonisomorphic
   digest: Twenty-two pairwise nonisomorphic supports give the exact count whenever they exhaust the six-edge census. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitSix

/-!
# Explicit six-edge witnesses
-/

namespace AndresRezan

open SimpleGraph

private structure Witness where
  order : ℕ
  transpositions : ℕ
  edges : List (ℕ × ℕ)

private def Witness.adj (w : Witness) (v u : Fin w.order) : Bool :=
  (v != u) && (w.edges.contains (v.val, u.val) || w.edges.contains (u.val, v.val))

private def Witness.graph (w : Witness) : SimpleGraph (Fin w.order) where
  Adj v u := w.adj v u = true
  symm.symm v u := by
    simp only [Witness.adj, Bool.or_comm, bne_comm, imp_self]
  loopless.irrefl v := by simp [Witness.adj]

private instance (w : Witness) : DecidableRel w.graph.Adj :=
  fun v u ↦ inferInstanceAs (Decidable (w.adj v u = true))

private def Witness.act (w : Witness) (v : Fin w.order) : Fin w.order :=
  let u := if v.val < 2 * w.transpositions then
      if v.val % 2 = 0 then v.val + 1 else v.val - 1
    else v.val
  if hu : u < w.order then ⟨u, hu⟩ else v

private def Witness.valid (w : Witness) : Prop :=
  (∀ v, ∃ u, w.graph.Adj v u) ∧
    Fintype.card w.graph.edgeSet = 6 ∧
    Function.Involutive w.act ∧
    (∀ v u, w.graph.Adj (w.act v) (w.act u) ↔ w.graph.Adj v u) ∧
    (∀ v u, w.graph.Adj v u →
      ¬ ((w.act v = v ∧ w.act u = u) ∨ (w.act v = u ∧ w.act u = v)))

private instance (w : Witness) : Decidable w.valid := by
  unfold Witness.valid Function.Involutive
  infer_instance

private theorem Witness.hasEdgeFree {w : Witness} (h : w.valid) : HasEdgeFree w.graph := by
  obtain ⟨_, _, hi, ha, hf⟩ := h
  let σ : w.graph ≃g w.graph := ⟨⟨w.act, w.act, hi, hi⟩, ha _ _⟩
  exact ⟨σ, (edgeFree_iff_endpoints σ).mpr ⟨hi, fun {v u} ↦ hf v u⟩⟩

private def witnesses : List Witness := [
  ⟨5, 1, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]⟩, -- K2,3
  ⟨5, 2, [(0, 2), (0, 4), (1, 3), (1, 4), (2, 4), (3, 4)]⟩, -- bowtie
  ⟨6, 2, [(0, 2), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5)]⟩, -- C4 two leaves opposite
  ⟨6, 2, [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (3, 4)]⟩, -- C4 two leaves same vertex
  ⟨6, 2, [(0, 2), (0, 4), (1, 3), (1, 4), (2, 5), (3, 5)]⟩, -- C6
  ⟨6, 3, [(0, 2), (0, 4), (1, 3), (1, 5), (2, 4), (3, 5)]⟩, -- K3 + K3
  ⟨7, 2, [(0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (3, 6)]⟩, -- C4 + P3
  ⟨7, 3, [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]⟩, -- K1,6
  ⟨7, 3, [(0, 2), (0, 4), (1, 3), (1, 5), (2, 6), (3, 6)]⟩, -- P7
  ⟨7, 3, [(0, 2), (0, 6), (1, 3), (1, 6), (4, 6), (5, 6)]⟩, -- arms 2/2/1/1
  ⟨7, 3, [(0, 2), (0, 4), (0, 6), (1, 3), (1, 5), (1, 6)]⟩, -- two forks
  ⟨8, 3, [(0, 2), (1, 3), (4, 6), (4, 7), (5, 6), (5, 7)]⟩, -- C4 + K2 + K2
  ⟨8, 4, [(0, 2), (0, 4), (0, 6), (1, 3), (1, 5), (1, 7)]⟩, -- K1,3 + K1,3
  ⟨8, 3, [(0, 6), (1, 6), (2, 6), (3, 6), (4, 7), (5, 7)]⟩, -- K1,4 + P3
  ⟨8, 3, [(0, 2), (0, 6), (1, 3), (1, 6), (4, 7), (5, 7)]⟩, -- P3 + P5
  ⟨8, 4, [(0, 2), (0, 4), (1, 3), (1, 5), (2, 6), (3, 7)]⟩, -- P4 + P4
  ⟨9, 4, [(0, 2), (1, 3), (4, 8), (5, 8), (6, 8), (7, 8)]⟩, -- K1,4 + K2 + K2
  ⟨9, 4, [(0, 2), (0, 8), (1, 3), (1, 8), (4, 6), (5, 7)]⟩, -- K2 + K2 + P5
  ⟨9, 3, [(0, 6), (1, 6), (2, 7), (3, 7), (4, 8), (5, 8)]⟩, -- P3 + P3 + P3
  ⟨10, 4, [(0, 2), (1, 3), (4, 8), (5, 8), (6, 9), (7, 9)]⟩, -- K2 + K2 + P3 + P3
  ⟨11, 5, [(0, 2), (1, 3), (4, 6), (5, 7), (8, 10), (9, 10)]⟩, -- K2 + K2 + K2 + K2 + P3
  ⟨12, 6, [(0, 2), (1, 3), (4, 6), (5, 7), (8, 10), (9, 11)]⟩, -- K2 + K2 + K2 + K2 + K2 + K2
  ]

private def candidate (i : Fin 22) : Witness := witnesses.get i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem candidate_valid : ∀ i : Fin 22, (candidate i).valid := by
  decide +kernel

private theorem candidate_order_le : ∀ i : Fin 22, (candidate i).order ≤ 12 := by decide

/-- The twenty-two explicit representatives in order of support size. -/
def sixEdgeWitness (i : Fin 22) : SupportGraphs 12 6 := by
  let w := candidate i
  have h := candidate_valid i
  refine ⟨⟨⟨w.order, Nat.lt_succ_of_le (candidate_order_le i)⟩, w.graph⟩, ?_, ?_, ?_⟩
  · exact Set.eq_univ_of_forall fun v ↦ w.graph.mem_support.mpr (h.1 v)
  · exact Nat.card_eq_fintype_card.trans h.2.1
  · exact Witness.hasEdgeFree h

/-- The support consisting of six independent edges has order twelve. -/
theorem sixEdgeWitness_top_order : (sixEdgeWitness (21 : Fin 22)).val.1.val = 12 :=
  rfl

/-- The plateau at order twelve is sharp throughout the admissible smaller orders. -/
theorem originalCount_deficitSix_lt_plateau (n : ℕ) (hn : 4 ≤ n) (hn' : n < 12) :
    originalCount n (n.choose 2 - 6) < originalCount 12 60 := by
  rw [originalCount_deficitSix_eq_supportCount n hn, min_eq_left hn'.le]
  change Nat.card (SupportClasses n 6) < originalCount 12 ((12 : ℕ).choose 2 - 6)
  rw [originalCount_deficitSix_eq_supportCount 12 (by decide)]
  exact card_supportClasses_lt_of_witness hn'.le (sixEdgeWitness 21)
    (by simpa only [sixEdgeWitness_top_order] using hn')


private theorem sum_iso {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) {f : A → ℕ} {g : B → ℕ} (h : ∀ v, f v = g (e v)) :
    ∑ v, f v = ∑ u, g u := by
  calc
    ∑ v, f v = ∑ v, g (e v) := Finset.sum_congr rfl (fun v _ ↦ h v)
    _ = ∑ u, g u := e.sum_comp g

private def countNeighbors {A : Type*} [Fintype A] (G : SimpleGraph A) [DecidableRel G.Adj]
    (v : A) (p : A → Prop) [DecidablePred p] : ℕ :=
  ∑ w, if G.Adj v w ∧ p w then 1 else 0

private theorem countNeighbors_iso {A B : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph A} {H : SimpleGraph B} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : A) {p : A → Prop} {q : B → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ w, q (e w) ↔ p w) :
    countNeighbors G v p = countNeighbors H (e v) q := by
  apply sum_iso e.toEquiv
  intro w
  change (if G.Adj v w ∧ p w then 1 else 0) =
    (if H.Adj (e v) (e w) ∧ q (e w) then 1 else 0)
  simp only [e.map_adj_iff, h]

private def vertexDegree {A : Type*} [Fintype A] (G : SimpleGraph A) [DecidableRel G.Adj]
    (v : A) : ℕ :=
  countNeighbors G v (fun _ ↦ True)

private def leafNeighbors {A : Type*} [Fintype A] (G : SimpleGraph A) [DecidableRel G.Adj]
    (v : A) : ℕ :=
  countNeighbors G v (fun w ↦ vertexDegree G w = 1)

private def graphSignature {A : Type*} [Fintype A] (G : SimpleGraph A) [DecidableRel G.Adj] :
    ℕ × ℕ × ℕ × ℕ × ℕ :=
  (Fintype.card A,
    ∑ v, vertexDegree G v ^ 2,
    ∑ v, leafNeighbors G v ^ 2,
    ∑ v, if vertexDegree G v = 1 then leafNeighbors G v else 0,
    ∑ v, ∑ u, if G.Adj v u then countNeighbors G u (G.Adj v) else 0)

private theorem graphSignature_iso {A B : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph A} {H : SimpleGraph B} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : graphSignature G = graphSignature H := by
  have hd (v : A) : vertexDegree G v = vertexDegree H (e v) :=
    countNeighbors_iso e v (fun _ ↦ Iff.rfl)
  have hl (v : A) : leafNeighbors G v = leafNeighbors H (e v) := by
    apply countNeighbors_iso e v
    intro w
    rw [hd w]
  have ht (v u : A) : countNeighbors G u (G.Adj v) = countNeighbors H (e u) (H.Adj (e v)) :=
    countNeighbors_iso e u (fun _ ↦ e.map_adj_iff)
  have he (v : A) : e.toEquiv v = e v := rfl
  unfold graphSignature
  refine Prod.ext (Fintype.card_congr e.toEquiv) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact sum_iso e.toEquiv fun v ↦ congrArg (· ^ 2) (hd v)
  · exact sum_iso e.toEquiv fun v ↦ congrArg (· ^ 2) (hl v)
  · apply sum_iso e.toEquiv
    intro v
    simp only [he, hd, hl]
  · apply sum_iso e.toEquiv
    intro v
    apply sum_iso e.toEquiv
    intro u
    simp only [he, e.map_adj_iff, ht]

private def candidateSignature (i : Fin 22) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  graphSignature (candidate i).graph

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
private theorem candidate_signatures_nodup : (List.ofFn candidateSignature).Nodup := by
  decide +kernel

/-- Distinct listed supports represent distinct ordinary graph isomorphism classes. -/
theorem sixEdgeWitness_nonisomorphic {i j : Fin 22}
    (h : Nonempty ((sixEdgeWitness i).val.2 ≃g (sixEdgeWitness j).val.2)) : i = j := by
  obtain ⟨e⟩ := h
  change (candidate i).graph ≃g (candidate j).graph at e
  have he : candidateSignature i = candidateSignature j := graphSignature_iso e
  exact (List.nodup_ofFn.mp candidate_signatures_nodup) he

/-- Each of the twenty-two witnesses contributes one class to the plateau. -/
theorem originalCount_twelve_sixty_ge_22 : 22 ≤ originalCount 12 60 := by
  rw [show originalCount 12 60 = Nat.card (SupportClasses 12 6) from
    originalCount_deficitSix_eq_supportCount 12 (by decide)]
  have h := Nat.card_le_card_of_injective
    (fun i : Fin 22 ↦ (Quotient.mk _ (sixEdgeWitness i) : SupportClasses 12 6))
    (fun _ _ he ↦ sixEdgeWitness_nonisomorphic (Quotient.exact he))
  simpa using h


/-- Exhaustiveness of the finite census, expressed on arbitrary labeled supports. -/
def SixEdgeCensusComplete : Prop :=
  ∀ a : SupportGraphs 12 6, ∃ i : Fin 22,
    Nonempty (a.val.2 ≃g (sixEdgeWitness i).val.2)

private abbrev BoundedWitnessIndex (b : ℕ) :=
  {i : Fin 22 // (candidate i).order ≤ b}

private def boundedWitness (b : ℕ) (x : BoundedWitnessIndex b) : SupportGraphs b 6 :=
  ⟨⟨⟨(candidate x.val).order, Nat.lt_succ_of_le x.property⟩, (candidate x.val).graph⟩,
    (sixEdgeWitness x.val).property⟩

private def boundedWitnessClass (b : ℕ) (x : BoundedWitnessIndex b) : SupportClasses b 6 :=
  Quotient.mk _ (boundedWitness b x)

private theorem boundedWitnessClass_injective (b : ℕ) :
    Function.Injective (boundedWitnessClass b) := by
  intro x y h
  apply Subtype.ext
  apply sixEdgeWitness_nonisomorphic
  exact Quotient.exact h

private theorem boundedWitnessClass_surjective {b : ℕ} (hb : b ≤ 12)
    (hc : SixEdgeCensusComplete) : Function.Surjective (boundedWitnessClass b) := by
  intro c
  induction c using Quotient.inductionOn with
  | _ a =>
    let a' : SupportGraphs 12 6 :=
      ⟨⟨⟨a.val.1.val, a.val.1.isLt.trans_le (Nat.succ_le_succ hb)⟩, a.val.2⟩, a.property⟩
    obtain ⟨i, ⟨e⟩⟩ := hc a'
    have he : a.val.1.val = (candidate i).order := by
      have h := Fintype.card_congr e.toEquiv
      change Fintype.card (Fin a.val.1.val) = Fintype.card (Fin (candidate i).order) at h
      simpa only [Fintype.card_fin] using h
    let x : BoundedWitnessIndex b := ⟨i, he ▸ Nat.le_of_lt_succ a.val.1.isLt⟩
    exact ⟨x, Quotient.sound ⟨e.symm⟩⟩

private theorem boundedWitness_card_compute :
    ∀ b : Fin 13, Fintype.card (BoundedWitnessIndex b.val) = sixCumulative b.val := by
  decide +kernel

/-- The witnesses alone give the pointwise lower bound on the entire admissible domain. -/
theorem sixCumulative_le_originalCount_deficitSix (n : ℕ) (hn : 4 ≤ n) :
    sixCumulative n ≤ originalCount n (n.choose 2 - 6) := by
  let b := min n 12
  have hb : b ≤ 12 := min_le_right ..
  have hncount := originalCount_deficitSix_eq_supportCount n hn
  rw [hncount]
  have hl := Nat.card_le_card_of_injective (boundedWitnessClass b)
    (boundedWitnessClass_injective b)
  rw [Nat.card_eq_fintype_card (α := BoundedWitnessIndex b),
    boundedWitness_card_compute ⟨b, Nat.lt_succ_of_le hb⟩] at hl
  simpa only [sixCumulative, min_eq_left hb, b] using hl

/-- Exhaustiveness is the remaining finite premise for the entire deficit-six formula. -/
theorem originalCount_deficitSix_of_complete_witnesses (hc : SixEdgeCensusComplete) :
    originalCount 12 60 = 22 ∧
      ∀ n : ℕ, 4 ≤ n → originalCount n (n.choose 2 - 6) = sixCumulative n := by
  have h := originalCount_deficitSix_of_bounded_census (fun b _ hb ↦ by
    let e := Equiv.ofBijective (boundedWitnessClass b)
      ⟨boundedWitnessClass_injective b, boundedWitnessClass_surjective hb hc⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    exact boundedWitness_card_compute ⟨b, Nat.lt_succ_of_le hb⟩)
  exact ⟨h 12 (by decide), h⟩

end AndresRezan
