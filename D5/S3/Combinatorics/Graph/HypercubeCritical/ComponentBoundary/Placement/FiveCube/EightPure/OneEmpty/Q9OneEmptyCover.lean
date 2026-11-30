/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyCover
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyUnionCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyOrbitData

/-! Transport the actual two-colour profile to a checked representative. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyCover

open Finset
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9OneEmptyColourProfile
open Q9OneEmptyUnionCover (remaining exists_remaining_layout)
open private supportAt support_covered actionAt axesAt actionAt_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits

private theorem remaining_impossible (s : Fin 15) (K : ColourProfile)
    (L R : Finset Mask) (hlr : Disjoint L R) (hl : L.Nonempty) (hr : R.Nonempty)
    (hshape : L ∪ R = (remaining s).1)
    (h : Admissible K (fun c => if c then R else L) {(remaining s).2}) : False := by
  have hR : (remaining s).1 \ L = R := by rw [← hshape, union_sdiff_cancel_left hlr]
  have hm : L ∈ (((remaining s).1.powerset.erase ∅).erase (remaining s).1) := by
    apply mem_erase.mpr
    refine ⟨?_, mem_erase.mpr ⟨hl.ne_empty, mem_powerset.mpr ?_⟩⟩
    · intro he
      rw [← hR, ← he, sdiff_self] at hr
      exact not_nonempty_empty hr
    · rw [← hshape]
      exact subset_union_left
  rw [← all_colours] at hm
  obtain ⟨w, hw, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  change w.1 = L at he
  have hok := List.all_eq_true.mp (colours_valid s) w hw
  let A := actionAt w.2.1
  let M := L.map A.toEmbedding
  let N := R.map A.toEmbedding
  let z := A (remaining s).2
  change decide ((if w.2.2.1 then (((remaining s).1 \ w.1).map A.toEmbedding,
      w.1.map A.toEmbedding, z) else (w.1.map A.toEmbedding,
        ((remaining s).1 \ w.1).map A.toEmbedding,z)) ∈ colourLayouts w.2.2.2) = true at hok
  rw [he,hR] at hok
  have hg := h.reindex A (axesAt w.2.1) (actionAt_flip w.2.1)
  have hg' : Admissible (K.reindex A (axesAt w.2.1)) (fun c => if c then N else M) {z} := by
    simpa only [A, M, N, z, map_singleton, Equiv.toEmbedding_apply, apply_ite] using hg
  by_cases hs : w.2.2.1 = true
  · have hp : (N,M,z) ∈ colourLayouts w.2.2.2 := by
      apply of_decide_eq_true
      simpa only [M,N,hs,Bool.false_eq_true,↓reduceIte] using hok
    apply colour_impossible _ _ _ _ _ hp
    have hswap := hg'.swap
    have hcol : (fun c => if !c then N else M) = (fun c => if c then M else N) := by
      funext c
      cases c <;> rfl
    exact hcol ▸ hswap
  · have hp : (M,N,z) ∈ colourLayouts w.2.2.2 := by
      apply of_decide_eq_true
      simpa only [M,N,hs,Bool.false_eq_true,↓reduceIte] using hok
    exact colour_impossible _ _ _ _ _ hp hg'

/-- No one-empty geometry can supply the prescribed transverse incidence counts. -/
theorem no_one_empty {K : ColourProfile} {P : Bool → Finset Mask} {Z : Finset Mask}
    (h : Admissible K P Z) (hP : (P false ∪ P true).card = 8)
    (hZ : Z.card = 1) (hDis : Disjoint (P false) (P true))
    (hE : Disjoint (P false ∪ P true) Z)
    (hL : (P false).Nonempty) (hR : (P true).Nonempty) : False := by
  obtain ⟨q, hq⟩ := card_eq_one.mp hZ
  subst Z
  have hq' : q ∉ P false ∪ P true := fun hp => disjoint_left.mp hE hp (mem_singleton_self _)
  obtain ⟨s, E, π, hLayout, hE⟩ := exists_remaining_layout h.union_profile hP hq'
  let L := (P false).map E.toEmbedding
  let R := (P true).map E.toEmbedding
  have hShape : L ∪ R = (remaining s).1 := by
    rw [← map_union]
    exact congrArg Prod.fst hLayout
  have hz : E q = (remaining s).2 := congrArg Prod.snd hLayout
  have hh := h.reindex E π hE
  have hParts : (fun c => (P c).map E.toEmbedding) = (fun c => if c then R else L) := by
    funext c
    cases c <;> rfl
  rw [hParts, map_singleton, Equiv.toEmbedding_apply, hz] at hh
  exact remaining_impossible _ _ L R ((disjoint_map E.toEmbedding).2 hDis)
    hL.map hR.map hShape hh

#print axioms no_one_empty

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyCover
