/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/ForcingExtension
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52.forces_of_le; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/ForcingExtension.targetForces_of_le
   digest: Lift forcing chains through an injective inclusion of the host. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven

open D5.S3.Combinatorics.Graph.Coloring
open SimpleGraph YoshidaTargetRamsey

private noncomputable def linkIso {V W : Type*} (f : V ↪ W)
    (g : (⊤ : SimpleGraph V) →g (⊤ : SimpleGraph W)) (hg : ∀ v, g v = f v)
    (H : (⊤ : SimpleGraph V).Subgraph) : H.coe ≃g (H.map g).coe where
  toEquiv := Equiv.ofBijective (fun v => ⟨g v, Set.mem_image_of_mem g v.property⟩) (by
    constructor
    · intro a b h
      apply Subtype.ext
      apply f.injective
      simpa only [← hg] using congrArg Subtype.val h
    · rintro ⟨_, v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩)
  map_rel_iff' := by
    intro a b
    change Relation.Map H.Adj g g (g a) (g b) ↔ H.Adj a b
    constructor
    · rintro ⟨u, v, h, hu, hv⟩
      rw [hg, hg] at hu hv
      simpa only [f.injective hu, f.injective hv] using h
    · intro h
      exact ⟨a, b, h, rfl, rfl⟩

/-- Restrict a host coloring, then lift the disjoint links of its forcing chain. -/
theorem targetForces_of_le {V : Type*} {G : SimpleGraph V} {n m : Nat}
    (hn : n ≤ m) (h : TargetForces G n) : TargetForces G m := by
  classical
  intro R
  let f : Fin n ↪ Fin m := Fin.castLEEmb hn
  let g : (⊤ : SimpleGraph (Fin n)) →g (⊤ : SimpleGraph (Fin m)) :=
    ⟨f, fun h => f.injective.ne h⟩
  have hg : ∀ v, g v = f v := fun _ => rfl
  have hinj : Function.Injective g := fun _ _ h => f.injective (by simpa only [hg] using h)
  obtain ⟨k, links, hcount, hsize, hmono, hdisjoint, hchain, ⟨last⟩⟩ := h (R.comap f)
  refine ⟨k, fun i => (links i).map g, hcount, ?_, ?_, ?_, ?_,
    ⟨(linkIso f g hg _).symm.trans last⟩⟩
  · intro i
    rw [Subgraph.edgeSet_map, Set.ncard_image_of_injective _ (Sym2.map.injective hinj), hsize]
  · intro i
    obtain ⟨b, hb⟩ := hmono i
    refine ⟨b, ?_⟩
    rintro _ _ ⟨a, d, had, rfl, rfl⟩
    have hc := hb had
    cases b
    · exact ⟨f.injective.ne hc.1, hc.2⟩
    · exact hc
  · intro i j hij
    simp only [Subgraph.edgeSet_map]
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    have hab := (Sym2.map.injective hinj) he
    exact Set.disjoint_left.mp (hdisjoint i j hij) ha (hab ▸ hb)
  · intro i j hij
    obtain ⟨copy⟩ := hchain i j hij
    exact ⟨(linkIso f g hg _).toCopy.comp (copy.comp (linkIso f g hg _).symm.toCopy)⟩

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven
