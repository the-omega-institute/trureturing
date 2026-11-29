/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/CliqueTreeBirth
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Global birth bags and ancestor incidence in rooted clique trees. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.CliqueTreeGroupSeparator

compile_only_with_mathlib

/-! # Birth bags in rooted clique trees -/

namespace SimpleGraph.FiniteHeight

open CliqueTreeGroupSeparator

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {K : I → Set V}
  (hK : IsCliqueTree T G K) (r : I)

local notation "R" => RootedAncestors.ofTree hK.isTree r

private noncomputable def localBirth (b : I) (v : V) : I :=
  (R).atDepth b (birthIndex R K b v)

private theorem localBirth_adj {b c : I} (hbc : T.Adj b c) {v : V}
    (hv : v ∈ K b ∩ K c) : localBirth hK r b v = localBirth hK r c v := by
  have orient {b c : I} (hadj : T.Adj b c)
      (he : route hK.isTree r c = (route hK.isTree r b).concat hadj)
      (hb : v ∈ K b) : localBirth hK r b v = localBirth hK r c v := by
    have hd : (R).depth b ≤ (R).depth c := by
      change (route hK.isTree r b).length ≤ (route hK.isTree r c).length
      rw [he, Walk.length_concat]
      omega
    have hb' : (R).atDepth c ((R).depth b) = b := by
      change (route hK.isTree r c).getVert (route hK.isTree r b).length = b
      rw [he, Walk.concat_eq_append, Walk.getVert_append]
      simp
    have hv' : v ∈ K ((R).atDepth c ((R).depth b)) := by rwa [hb']
    have hout : localBirth hK r ((R).atDepth c ((R).depth b)) v = localBirth hK r c v := by
      unfold localBirth
      rw [birth_prefix R hd hv', (R).atDepth_atDepth _ _ _ (birth_le R hd hv') hd]
    simpa only [hb'] using hout
  rcases route_adj hK.isTree r hbc with he | he
  · exact orient hbc he hv.1
  · exact (orient hbc.symm he hv.2).symm

/-- The first bag containing a vertex on its rooted clique tree. -/
noncomputable def birthBag (v : V) : I :=
  localBirth hK r (hK.cover v).choose v

/-- Every root path to a containing bag has the same first occurrence. -/
theorem birthBag_eq {b : I} {v : V} (hv : v ∈ K b) :
    birthBag hK r v = (R).atDepth b (birthIndex R K b v) := by
  obtain ⟨f, hf⟩ := glue_values hK (p := localBirth hK r)
    (fun _ _ he _ hx => localBirth_adj hK r he hx)
  exact (hf _ _ (hK.cover v).choose_spec).symm.trans (hf b v hv)

/-- Each vertex belongs to its birth bag. -/
theorem mem_birthBag (v : V) : v ∈ K (birthBag hK r v) := by
  exact (birth_spec R _ v (hK.cover v).choose_spec).2

/-- The depth of the birth bag can be read on any containing root path. -/
theorem birthBag_depth_eq {b : I} {v : V} (hv : v ∈ K b) :
    (R).depth (birthBag hK r v) = birthIndex R K b v := by
  rw [birthBag_eq hK r hv, (R).depth_atDepth _ _ (birth_spec R b v hv).1]

/-- If a vertex occurs at a bag, its birth bag lies on that bag's root path. -/
theorem birthBag_ancestor {b : I} {v : V} (hv : v ∈ K b) :
    (R).depth (birthBag hK r v) ≤ (R).depth b ∧
      (R).atDepth b ((R).depth (birthBag hK r v)) = birthBag hK r v := by
  rw [birthBag_depth_eq hK r hv]
  exact ⟨(birth_spec R b v hv).1, (birthBag_eq hK r hv).symm⟩

/-- An earlier endpoint belongs to the later endpoint's birth bag, and its own birth bag
occurs on the same root path. -/
theorem adj_birthBag_of_depth_le {x y : V} (hxy : G.Adj x y)
    (hdepth : (R).depth (birthBag hK r x) ≤ (R).depth (birthBag hK r y)) :
    x ∈ K (birthBag hK r y) ∧
      (R).atDepth (birthBag hK r y) ((R).depth (birthBag hK r x)) = birthBag hK r x := by
  obtain ⟨b, hx, hy⟩ := hK.edge x y hxy
  obtain ⟨hby, hey⟩ := birthBag_ancestor hK r hy
  have hmem : x ∈ K (birthBag hK r y) := by
    rw [← hey]
    exact birth_mem_prefix hK r b hby le_rfl (by simpa only [(R).atDepth_self] using hx)
      (by simpa only [birthBag_depth_eq hK r hx] using hdepth)
  exact ⟨hmem, (birthBag_ancestor hK r hmem).2⟩

end SimpleGraph.FiniteHeight
