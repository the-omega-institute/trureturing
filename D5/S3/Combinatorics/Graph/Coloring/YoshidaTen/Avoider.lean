/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Avoider
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06/Lower.lower_bound; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06/Lower.lower_bound
   digest: Backtracking proves lower bounds from avoiding colorings of any order. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaRamseyBounds

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaSeven.ChainWitness YoshidaTargetRamsey YoshidaRamseyBounds

-- Only edges with both endpoints already assigned can cause pruning.
private def compatible {t n : Nat} (E : Edges t) (mask : Nat) (b : Bool)
    (partialMap : List (Fin n)) : Bool :=
  (List.finRange 6).all fun i =>
    match partialMap[(E i).1.val]?, partialMap[(E i).2.val]? with
    | some a, some c => mask.testBit (edgeIndex s(a, c)) == b
    | _, _ => true

private def blocked {t n : Nat} (E : Edges t) (mask : Nat) (b : Bool) :
    Nat → List (Fin n) → Bool
  | 0, partialMap => !compatible E mask b partialMap
  | fuel + 1, partialMap => !compatible E mask b partialMap ||
      (List.finRange n).all fun v =>
        partialMap.contains v || blocked E mask b fuel (partialMap ++ [v])

private theorem compatible_copy {t n : Nat} {E : Edges t} {mask : Nat} {b : Bool}
    {f : Fin t ↪ Fin n} (h : ∀ i, packedColoring n mask (placed E f i) = b) (k : Nat) :
    compatible E mask b ((List.ofFn f).take k) = true := by
  apply List.all_eq_true.mpr
  intro i _
  have elem (v : Fin t) :
      ((List.ofFn f).take k)[v.val]? = if v.val < k then some (f v) else none := by
    rw [List.getElem?_take, List.getElem?_ofFn, dite_eq_left v.isLt]
  change (match ((List.ofFn f).take k)[(E i).1.val]?,
      ((List.ofFn f).take k)[(E i).2.val]? with
    | some a, some c => mask.testBit (edgeIndex s(a, c)) == b
    | _, _ => true) = true
  rw [elem, elem]
  by_cases ha : (E i).1.val < k <;> by_cases hc : (E i).2.val < k <;>
    simp only [ha, hc, ite_true, ite_false]
  exact beq_iff_eq.mpr (h i)

private theorem blocked_copy {t n : Nat} {E : Edges t} {mask : Nat}
    {b : Bool} {f : Fin t ↪ Fin n}
    (h : ∀ i, packedColoring n mask (placed E f i) = b)
    (fuel k : Nat) (hk : k + fuel = t) :
    blocked E mask b fuel ((List.ofFn f).take k) = false := by
  induction fuel generalizing k with
  | zero => simp [blocked, compatible_copy h]
  | succ fuel ih =>
    have hkt : k < t := by omega
    let v : Fin t := ⟨k, hkt⟩
    have hnot : ¬ f v ∈ (List.ofFn f).take k := by
      rw [List.mem_take_iff_getElem]
      rintro ⟨j, hj, hget⟩
      rw [List.getElem_ofFn] at hget
      have heq := congrArg Fin.val (f.injective hget)
      have hjk : j < k := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      exact (Nat.ne_of_lt hjk) heq
    have htake : (List.ofFn f).take (k+1) = (List.ofFn f).take k ++ [f v] := by
      rw [List.take_succ_eq_append_getElem (by simpa), List.getElem_ofFn]
    simp only [blocked, compatible_copy h, Bool.not_true, Bool.false_or]
    cases hcheck : (List.finRange n).all (fun a =>
        ((List.ofFn f).take k).contains a ||
          blocked E mask b fuel ((List.ofFn f).take k ++ [a]))
    · rfl
    · have hb := List.all_eq_true.mp hcheck (f v) (List.mem_finRange _)
      have hc : ((List.ofFn f).take k).contains (f v) = false := by simpa
      rw [hc, Bool.false_or, ← htake, ih (k+1) (by omega)] at hb
      cases hb

def checkAvoider {t : Nat} (n : Nat) (E : Edges t) (mask : Nat) (b : Bool) : Bool :=
  blocked (n := n) E mask b t []

/-- Exhaustive backtracking excludes any injective monochromatic placement. -/
private theorem checkAvoider_sound {t n : Nat} {E : Edges t} {mask : Nat} {b : Bool}
    (checked : checkAvoider n E mask b = true) (f : Fin t ↪ Fin n) :
    ¬ ∀ i, packedColoring n mask (placed E f i) = b := by
  intro h
  have hf : checkAvoider n E mask b = false := blocked_copy h t 0 (by simp)
  rw [checked] at hf
  cases hf

/-- Change the variable order in the search while keeping the original target labels. -/
private theorem checkAvoider_reordered {t n : Nat} {E : Edges t} {mask : Nat} {b : Bool}
    (q : Equiv.Perm (Fin t))
    (checked : checkAvoider n (fun i => (q (E i).1, q (E i).2)) mask b = true)
    (f : Fin t ↪ Fin n) :
    ¬ ∀ i, packedColoring n mask (placed E f i) = b := by
  intro h
  apply checkAvoider_sound checked (q.symm.toEmbedding.trans f)
  intro i
  simpa [placed] using h i

/-- A checked avoiding coloring at any host order also avoids the target at
every smaller order. The permutation controls the search order. -/
theorem lower_of_reordered_avoider {t n m mask : Nat} {E : Edges t}
    (hne : ∀ i, (E i).1 ≠ (E i).2) (q : Equiv.Perm (Fin t))
    (checked : ∀ b, checkAvoider n (fun i => (q (E i).1, q (E i).2)) mask b = true)
    (hm : m ≤ n) : ¬ OrdinaryForces (graph E hne) m :=
  lower_of_avoider hne (packedColoring n mask)
    (fun f b => checkAvoider_reordered q (checked b) f) hm

set_option linter.style.longLine.maxLineLength 234

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen
