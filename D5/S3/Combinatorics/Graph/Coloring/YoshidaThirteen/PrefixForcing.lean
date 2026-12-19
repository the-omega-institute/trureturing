/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/PrefixForcing
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Transfer an arbitrary depth of checked prefixes to target forcing. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven
open YoshidaTen YoshidaEdgeColoring

private theorem allExtensions_last {P : Nat → Nat → Prop} (depth n host : Nat)
    (h : AllExtensions P n host (depth + 1)) :
    AllExtensions (fun m mask =>
      ∀ suffix < 2 ^ m, P (m + 1) (appendMask (edgeWidth m) mask suffix)) n host depth := by
  induction depth generalizing n host with
  | zero => exact h
  | succ depth ih =>
    intro suffix hs
    exact ih _ _ (h suffix hs)

private theorem normalize_of_prefixes (depth : Nat) {P : Nat → Nat → Prop}
    (covered : ∀ i < 6178, AllExtensions P 8 (catalog8 i) depth)
    (c : Coloring (8 + depth)) :
    ∃ host < 2 ^ edgeWidth (8 + depth),
      P (8 + depth) host ∧ Relabels c (packedColoring (8 + depth) host) := by
  induction depth generalizing P with
  | zero =>
    obtain ⟨i, hi, relabel⟩ := cover8 c
    exact ⟨catalog8 i, catalog_bound i, covered i hi, relabel⟩
  | succ depth ih =>
    obtain ⟨host, hb, next, relabel⟩ :=
      ih (fun i hi => allExtensions_last depth 8 (catalog8 i) (covered i hi))
        (c ∘ Sym2.map Fin.castSucc)
    obtain ⟨suffix, hs, extended⟩ := normalize_extension (edgePartition (8 + depth)) hb relabel
    refine ⟨_, ?_, next suffix hs, extended⟩
    rw [show 8 + (depth + 1) = (8 + depth) + 1 from rfl, edgeWidth_succ]
    exact appendMask_bound hb hs

/-- A checked witness on every extension of each catalog root forces a chain
in every coloring at the corresponding host order. -/
theorem forces_of_prefixes {t : Nat} {E : Edges t}
    (hne : ∀ i, (E i).1 ≠ (E i).2) (he : Function.Injective (edge E)) (depth : Nat)
    (covered : ∀ i < 6178, AllExtensions (HasWitness E) 8 (catalog8 i) depth) :
    TargetForces (graph E hne) (8 + depth) := by
  classical
  intro R
  obtain ⟨_, _, ⟨row, hrow⟩, relabel⟩ := normalize_of_prefixes depth covered (edgeColoring R)
  exact checkWitness_sound E hne he R hrow relabel

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen
