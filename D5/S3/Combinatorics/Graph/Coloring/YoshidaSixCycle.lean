/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaSixCycle
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/YoshidaSixCycle
   mirror-E: none(waiver:algebraically-proved)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.CycleGraph]
   utility: none
   digest: Eight is the ordinary and target Ramsey number of the six-cycle. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Threshold

/-! The six-cycle case of Yoshida's target Ramsey question. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaSixCycle

open SimpleGraph Set YoshidaCycleProbe YoshidaTargetRamsey

private def edgeColoring {n : ℕ} (R : SimpleGraph (Fin n)) [DecidableRel R.Adj] :
    Coloring n :=
  Sym2.lift ⟨fun a b => decide (R.Adj a b), fun a b =>
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using R.adj_comm a b)⟩

private theorem colorGraph_edge_iff {n : ℕ} (R : SimpleGraph (Fin n))
    [DecidableRel R.Adj] {b : Bool} {a w : Fin n} (hne : a ≠ w) :
    (colorGraph R b).Adj a w ↔ edgeColoring R s(a, w) = b := by
  cases b <;> simp [edgeColoring, colorGraph, hne]

private theorem cycle_edge_count : (cycleGraph 6).edgeSet.ncard = 6 := by
  rw [← Nat.card_coe_set_eq]
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem chain_of_readout (R : SimpleGraph (Fin 8)) [DecidableRel R.Adj]
    (h : HasChain (edgeColoring R)) : HasRamseyChain R (cycleGraph 6) := by
  obtain ⟨L, hsize, hmono, hdisjoint, hnext, hterminal⟩ := h
  refine ⟨5, L, cycle_edge_count.symm, ?_, ?_, hdisjoint, ?_, hterminal⟩
  · simpa only [Nat.card_coe_set_eq] using hsize
  · intro i
    obtain ⟨b, hb⟩ := hmono i
    exact ⟨b, fun a w haw => (colorGraph_edge_iff R haw.ne).mpr (hb _ haw)⟩
  · intro i j hij
    let k : Fin 5 := ⟨i.val, by omega⟩
    have hi : k.castSucc = i := Fin.ext rfl
    have hj : k.succ = j := Fin.ext hij
    rw [← hi, ← hj]
    exact hnext k

private theorem avoider_restrict {n : ℕ} (hn : n ≤ 7) :
    ¬ HasCycle (avoider ∘ Sym2.map (Fin.castLEEmb hn)) := by
  let f : Fin n ↪ Fin 7 := Fin.castLEEmb hn
  rintro ⟨g, b, hb⟩
  refine k7_avoids_cycle ⟨g.trans f, b, fun e he => ?_⟩
  change e ∈ ((SimpleGraph.cycleGraph 6).map (f ∘ g)).edgeSet at he
  rw [← SimpleGraph.map_map, SimpleGraph.edgeSet_map] at he
  obtain ⟨e, he, rfl⟩ := he
  exact hb e he

private def restrictedAvoider {n : ℕ} (hn : n ≤ 7) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ avoider (Sym2.map (Fin.castLEEmb hn) s(a, b)) = true
  symm.symm _ _ h := ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

private theorem ordinary_lower {n : ℕ} (hn : n ≤ 7) :
    ¬ OrdinaryForces (cycleGraph 6) n := by
  intro h
  obtain ⟨b, ⟨f⟩⟩ := h (restrictedAvoider hn)
  apply avoider_restrict hn
  refine ⟨f.toEmbedding, b, ?_⟩
  intro e he
  rw [SimpleGraph.edgeSet_map] at he
  obtain ⟨e, he, rfl⟩ := he
  induction e using Sym2.inductionOn with
  | hf a w =>
    have haw := f.toHom.map_adj he
    cases b
    · change _ ≠ _ ∧ ¬ (restrictedAvoider hn).Adj (f a) (f w) at haw
      change avoider (Sym2.map (Fin.castLEEmb hn) s(f a, f w)) = false
      exact Bool.eq_false_iff.mpr (fun hc => haw.2 ⟨haw.1, hc⟩)
    · exact haw.2

/-- Eight is the least positive host order forcing a monochromatic six-cycle,
and the least positive host order forcing a Ramsey chain ending in a six-cycle. -/
theorem sixCycle_exact :
    IsLeast {n | 0 < n ∧ OrdinaryForces (cycleGraph 6) n} 8 ∧
    IsLeast {n | 0 < n ∧ TargetForces (cycleGraph 6) n} 8 := by
  classical
  have upper : TargetForces (cycleGraph 6) 8 :=
    fun R => chain_of_readout R (k8_hasChain (edgeColoring R))
  have lower (n : ℕ) (h : OrdinaryForces (cycleGraph 6) n) : 8 ≤ n := by
    by_contra hn
    exact ordinary_lower (by omega) h
  exact ⟨⟨⟨by decide, upper.ordinary⟩, fun n hn => lower n hn.2⟩,
    ⟨⟨by decide, upper⟩, fun n hn => lower n hn.2.ordinary⟩⟩

/--
info: 'D5.S3.Combinatorics.Graph.Coloring.YoshidaSixCycle.sixCycle_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sixCycle_exact

end D5.S3.Combinatorics.Graph.Coloring.YoshidaSixCycle
