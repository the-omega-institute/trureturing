/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyCover
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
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
  obtain ⟨q,hq⟩ := card_eq_one.mp hZ
  subst Z
  obtain ⟨s,A,σ,hA,hS⟩ := support_covered (P false ∪ P true) hP
  have hn : A q ∈ (univ : Finset Mask) \ supportAt s := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rw [← hS]
    intro hp
    have hp' : q ∈ P false ∪ P true := by simpa only [mem_map_equiv, A.symm_apply_apply] using hp
    exact disjoint_left.mp hE hp' (mem_singleton_self _)
  rw [← (every_layout s).2] at hn
  obtain ⟨w,hw,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  let B := actionAt w.2.1
  let T := A.trans B
  let τ := σ.trans (axesAt w.2.1)
  have hT (p : Mask) (i : Fin 4) : T (maskFlip p i) = maskFlip (T p) (τ i) := by
    simp only [T, τ, Equiv.trans_apply, hA, B, actionAt_flip]
  let L := (P false).map T.toEmbedding
  let R := (P true).map T.toEmbedding
  let z := T q
  have hLR : L ∪ R = (supportAt s).map B.toEmbedding := by
    change (P false).map T.toEmbedding ∪ (P true).map T.toEmbedding = _
    rw [← map_union]
    rw [show T.toEmbedding = A.toEmbedding.trans B.toEmbedding from rfl, ← map_map, hS]
  have hz : z = B w.1 := by simpa only [z, T, Equiv.trans_apply] using congrArg B he.symm
  have hRel := h.reindex T τ hT
  have ho := List.all_eq_true.mp (every_layout s).1 w hw
  change (if w.2.2.val < 22 then
      decide (((supportAt s).map B.toEmbedding, B w.1) ∈ unionLayouts (Fin.ofNat 22 w.2.2.val))
    else decide (((supportAt s).map B.toEmbedding, B w.1) =
      remaining (Fin.ofNat 15 (w.2.2.val - 22)))) = true at ho
  rw [← hLR, ← hz] at ho
  split at ho
  · rename_i hb
    have hp := of_decide_eq_true ho
    have hu := hRel.union_profile
    change Q9OneEmptyUnionProfile.Admissible (K.reindex T τ).union (L ∪ R)
      (({q} : Finset Mask).map T.toEmbedding) at hu
    rw [map_singleton] at hu
    exact union_impossible _ _ _ z hp hu
  · rename_i hb
    have hp : (L ∪ R,z) = remaining (Fin.ofNat 15 (w.2.2.val - 22)) := of_decide_eq_true ho
    have hLeft : L.Nonempty := hL.map
    have hRight : R.Nonempty := hR.map
    have hLRdis : Disjoint L R := (disjoint_map T.toEmbedding).2 hDis
    have hShape : L ∪ R = (remaining (Fin.ofNat 15 (w.2.2.val - 22))).1 :=
      congrArg Prod.fst hp
    have hzShape : z = (remaining (Fin.ofNat 15 (w.2.2.val - 22))).2 :=
      congrArg Prod.snd hp
    have hh : Admissible (K.reindex T τ) (fun c => if c then R else L) {z} := by
      have hParts : (fun c => (P c).map T.toEmbedding) = (fun c => if c then R else L) := by
        funext c
        cases c <;> rfl
      rw [hParts, map_singleton] at hRel
      exact hRel
    exact remaining_impossible _ _ L R hLRdis hLeft hRight hShape (hzShape ▸ hh)

#print axioms no_one_empty

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyCover
