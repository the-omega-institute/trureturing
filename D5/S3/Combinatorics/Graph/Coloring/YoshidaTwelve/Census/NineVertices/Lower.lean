/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Lower
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An eight-vertex red clique and a three-vertex blue cover give an order-eleven avoider. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaRamseyBounds

/-! The shared lower coloring for nine-vertex targets with no isolated vertices and a four-edge matching. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices

open YoshidaSeven.ChainWitness YoshidaCycleProbe YoshidaTargetRamsey YoshidaRamseyBounds

private def avoidMask : Nat := graph6Mask 11 "J~~~~{?????"
private theorem avoidMask_eq : avoidMask = 268435455 := rfl

private theorem avoid_bit (a b : Fin 11) (hne : a ≠ b) :
    packedColoring 11 avoidMask s(a,b) = decide (a.val < 8 ∧ b.val < 8) := by
  rw [avoidMask_eq]
  revert a b
  decide

/-- A red copy would need nine clique vertices. A blue copy would need four cover vertices. -/
theorem lower_of_clique_and_matching {E : Edges 9} (hne : ∀ i, (E i).1 ≠ (E i).2)
    (incident : ∀ v, ∃ i, (E i).1 = v ∨ (E i).2 = v)
    (matching : Fin 4 → Fin 6)
    (disjoint : Function.Injective fun x : Fin 4 × Bool =>
      if x.2 then (E (matching x.1)).1 else (E (matching x.1)).2)
    {m : Nat} (hm : m ≤ 11) : ¬ OrdinaryForces (graph E hne) m := by
  let endpoint (x : Fin 4 × Bool) : Fin 9 :=
    if x.2 then (E (matching x.1)).1 else (E (matching x.1)).2
  apply lower_of_avoider hne (packedColoring 11 avoidMask) _ hm
  intro f b
  intro mono
  have eq (i : Fin 6) :
      decide ((f (E i).1).val < 8 ∧ (f (E i).2).val < 8) = b :=
    (avoid_bit _ _ (f.injective.ne (hne i))).symm.trans (mono i)
  cases b with
  | true =>
    have small (v : Fin 9) : (f v).val < 8 := by
      obtain ⟨i, h | h⟩ := incident v
      · exact h ▸ (of_decide_eq_true (eq i)).1
      · exact h ▸ (of_decide_eq_true (eq i)).2
    let g (v : Fin 9) : Fin 8 := ⟨(f v).val, small v⟩
    have hg : Function.Injective g := fun _ _ h =>
      f.injective (Fin.ext (congrArg (Fin.val : Fin 8 → Nat) h))
    have bound := Fintype.card_le_of_injective g hg
    simp at bound
  | false =>
    let choose (j : Fin 4) : Bool := decide (8 ≤ (f (E (matching j)).1).val)
    have large (j : Fin 4) : 8 ≤ (f (endpoint (j, choose j))).val := by
      have forbidden := of_decide_eq_false (eq (matching j))
      by_cases h : 8 ≤ (f (E (matching j)).1).val
      · simp [endpoint, choose, h]
      · have hb : 8 ≤ (f (E (matching j)).2).val := by omega
        simpa [endpoint, choose, h] using hb
    let g (j : Fin 4) : Fin 3 :=
      ⟨(f (endpoint (j, choose j))).val - 8, by
        have := (f (endpoint (j, choose j))).isLt
        omega⟩
    have hg : Function.Injective g := by
      intro i j h
      have hv := congrArg Fin.val h
      change (f (endpoint (i, choose i))).val - 8 =
        (f (endpoint (j, choose j))).val - 8 at hv
      have hi := large i
      have hj := large j
      have he : endpoint (i, choose i) = endpoint (j, choose j) :=
        f.injective (Fin.ext (by omega))
      exact congrArg Prod.fst (disjoint he)
    have bound := Fintype.card_le_of_injective g hg
    simp at bound

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices
