/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Lower
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Lower.lower_bound
   digest: Rule out monochromatic copies in an explicit eleven-vertex coloring. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Data
import D5.S3.Combinatorics.Graph.Coloring.YoshidaRamseyBounds

/-! The red clique and the blue vertex cover obstruct the two colors. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55

open YoshidaSeven.ChainWitness YoshidaCycleProbe YoshidaTargetRamsey YoshidaRamseyBounds

private def avoidMask : Nat := graph6Mask 11 "J~~~~{?????"
private theorem avoidMask_eq : avoidMask = 268435455 := rfl

private theorem avoid_bit (a b : Fin 11) (hne : a ≠ b) :
    packedColoring 11 avoidMask s(a,b) = decide (a.val < 8 ∧ b.val < 8) := by
  rw [avoidMask_eq]
  revert a b
  decide

private theorem incident (v : Fin 9) : ∃ i, (edges i).1 = v ∨ (edges i).2 = v := by
  revert v
  decide

private def matching : Fin 4 → Fin 6 := ![0, 1, 2, 5]

private def endpoint (x : Fin 4 × Bool) : Fin 9 :=
  if x.2 then (edges (matching x.1)).1 else (edges (matching x.1)).2

private theorem endpoint_injective : Function.Injective endpoint := by decide

private theorem avoider_noMono (f : Fin 9 ↪ Fin 11) (b : Bool) :
    ¬ ∀ i, packedColoring 11 avoidMask (placed edges f i) = b := by
  intro mono
  have eq (i : Fin 6) :
      decide ((f (edges i).1).val < 8 ∧ (f (edges i).2).val < 8) = b :=
    (avoid_bit _ _ (f.injective.ne (edges_ne i))).symm.trans (mono i)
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
    let choose (j : Fin 4) : Bool := decide (8 ≤ (f (edges (matching j)).1).val)
    have large (j : Fin 4) : 8 ≤ (f (endpoint (j, choose j))).val := by
      have forbidden := of_decide_eq_false (eq (matching j))
      by_cases h : 8 ≤ (f (edges (matching j)).1).val
      · simp [endpoint, choose, h]
      · have hb : 8 ≤ (f (edges (matching j)).2).val := by omega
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
      exact congrArg Prod.fst (endpoint_injective he)
    have bound := Fintype.card_le_of_injective g hg
    simp at bound

theorem lower_bound {m : Nat} (hm : m ≤ 11) : ¬ OrdinaryForces target m :=
  lower_of_avoider edges_ne (packedColoring 11 avoidMask) avoider_noMono hm

set_option linter.style.longLine.maxLineLength 106

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55
