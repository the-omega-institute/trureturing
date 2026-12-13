/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaRamseyBounds
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transfer a coloring avoider to smaller hosts and combine lower and upper Ramsey bounds. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.ChainWitness

/-! Lower bounds from explicit avoiders and the conversion to exact orders. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaRamseyBounds

open SimpleGraph Set YoshidaCycleProbe YoshidaEdgeColoring YoshidaTargetRamsey
open YoshidaSeven.ChainWitness

/-- Decode a short graph6 label in column-major order, with bit zero for edge 01. -/
def graph6Mask (n : Nat) (row : String) : Nat :=
  let digits := row.toList.drop 1
  (List.range (n * (n - 1) / 2)).foldl (fun mask i =>
    let digit := (digits[i / 6]?.getD '?').toNat - 63
    if digit.testBit (5 - i % 6) then mask ||| (1 <<< i) else mask) 0

/-- Pull an ordinary Ramsey avoider back along the inclusion of each smaller host. -/
theorem lower_of_avoider {t m : Nat} {E : Edges t} (hne : ∀ i, (E i).1 ≠ (E i).2)
    (c : Coloring m)
    (h : ∀ (f : Fin t ↪ Fin m) (b : Bool), ¬ ∀ i, c (placed E f i) = b)
    {n : Nat} (hn : n ≤ m) : ¬ OrdinaryForces (graph E hne) n := by
  let f : Fin n ↪ Fin m := Fin.castLEEmb hn
  let restr : Coloring n := c ∘ Sym2.map f
  intro hforces
  obtain ⟨b, ⟨g⟩⟩ := hforces (redGraph restr)
  apply h (g.toEmbedding.trans f) b
  intro i
  have hedge : (graph E hne).Adj (E i).1 (E i).2 := ⟨i, Finset.mem_univ _, rfl⟩
  have hmono := g.toHom.map_adj hedge
  exact (redGraph_color restr hmono.ne).mp hmono

/-- A chain at the given order and ordinary avoidance below it give both least positive orders. -/
theorem exact_of_bounds {V : Type*} {G : SimpleGraph V} {order : Nat} (hp : 0 < order)
    (upper : TargetForces G order) (lower : ∀ n < order, ¬ OrdinaryForces G n) :
    IsLeast {n | 0 < n ∧ OrdinaryForces G n} order ∧
    IsLeast {n | 0 < n ∧ TargetForces G n} order := by
  have least (n : Nat) (h : OrdinaryForces G n) : order ≤ n := by
    by_contra hn
    exact lower n (Nat.lt_of_not_ge hn) h
  exact ⟨⟨⟨hp, upper.ordinary⟩, fun n hn => least n hn.2⟩,
    ⟨⟨hp, upper⟩, fun n hn => least n hn.2.ordinary⟩⟩

end D5.S3.Combinatorics.Graph.Coloring.YoshidaRamseyBounds
