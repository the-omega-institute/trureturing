/- GID: D5/S3/Combinatorics/Graph/Forts/DisjointCopies
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Forts/DisjointCopies
   mirror-E: none(waiver:symbolic-proof-with-in-source-certificates)
   anchors: []
   utility: none
   digest: Fort containment in disjoint copies of a finite simple graph. -/

import D5.S3.Combinatorics.Graph.Forts.FortParameters
import Mathlib.Combinatorics.SimpleGraph.Prod

/-! Forts in a finite disjoint union of copies of a simple graph. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Forts.DisjointCopies

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite (IsFort)

variable {ι V : Type*}

def graph (ι : Type*) (G : SimpleGraph V) : SimpleGraph (ι × V) :=
  (⊥ : SimpleGraph ι).boxProd G

def vertex (i : ι) : V ↪ ι × V :=
  ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩

theorem adj_iff (G : SimpleGraph V) (x y : ι × V) :
    (graph ι G).Adj x y ↔ G.Adj x.2 y.2 ∧ x.1 = y.1 := by
  simp [graph]

instance [DecidableEq ι] (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (graph ι G).Adj := fun x y => decidable_of_iff _ (adj_iff G x y).symm

variable [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem map_isFort (i : ι) {T : Finset V} (hT : IsFort G T) :
    IsFort (graph ι G) (T.map (vertex i)) := by
  apply (isFort_iff (graph ι G) _).mpr
  obtain ⟨z, hz⟩ := hT.1
  refine ⟨⟨vertex i z, Finset.mem_map_of_mem _ hz⟩, ?_⟩
  rintro ⟨j, v⟩ hv w hw hadj
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
  have h := (adj_iff G _ _).mp hadj
  change G.Adj v x ∧ j = i at h
  obtain ⟨hvx, hji⟩ := h
  subst j
  obtain ⟨y, hy, hvy, hyx⟩ := ((isFort_iff G T).mp hT).2 v
    (fun h => hv (Finset.mem_map_of_mem (vertex i) h)) x hx hvx
  exact ⟨vertex i y, Finset.mem_map_of_mem _ hy, (adj_iff G _ _).mpr ⟨hvy, rfl⟩,
    fun h => hyx ((vertex i).injective h)⟩

theorem fort_contains_copy {F : Finset (ι × V)} (hF : IsFort (graph ι G) F) :
    ∃ (i : ι) (T : Finset V), IsFort G T ∧ T.map (vertex i) ⊆ F := by
  obtain ⟨⟨i, x⟩, hx⟩ := hF.1
  let T := Finset.univ.filter fun y : V => vertex i y ∈ F
  have hm (y : V) : y ∈ T ↔ vertex i y ∈ F := by simp [T]
  refine ⟨i, T, (isFort_iff G T).mpr ⟨⟨x, (hm x).mpr hx⟩, ?_⟩, ?_⟩
  · intro v hv y hy hvy
    obtain ⟨⟨j, z⟩, hz, hvz, hzy⟩ := ((isFort_iff (graph ι G) F).mp hF).2 (vertex i v)
      (fun h => hv ((hm v).mpr h)) (vertex i y) ((hm y).mp hy) ((adj_iff G _ _).mpr ⟨hvy, rfl⟩)
    have h := (adj_iff G _ _).mp hvz
    change G.Adj v z ∧ i = j at h
    obtain ⟨hvz', rfl⟩ := h
    exact ⟨z, (hm z).mpr hz, hvz', fun h => hzy (congrArg (vertex i) h)⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    exact (hm z).mp hz

end D5.S3.Combinatorics.Graph.Forts.DisjointCopies
