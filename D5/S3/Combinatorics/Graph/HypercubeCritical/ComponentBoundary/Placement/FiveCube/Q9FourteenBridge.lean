/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9FourteenBridge
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The local two-defect calculation transfers to adjacent ambient fibres. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9NearFifteenBridge
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FourteenLocalScreen

/-! The same residual three-cube coordinates describe one or two missing chosen slots. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenBridge

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q IsBalanced flip_adj)
open BalancedCubeComponentBoundary (directions mem_directions)
open BalancedCubeGirth (adjacent_exists_flip)
open Q9FibreTransverseDegree (parityBank)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9NearFifteenOppositeEdge (Occupancy neighbours bit)
open Q9FourteenLocalScreen
open Q9NearFifteenBridge (Axes)
open private Axes.point Axes.centre Axes.point_project_eq Axes.point_side_eq
  Axes.point_corner_eq Axes.card_bank Axes.card_selected Axes.selected
  Axes.selected_iff Axes.exclusive Axes.degreeAxes Axes.flip_k Axes.flip_j
  Axes.flip_i Axes.flip_active next sideSupport colour_of_adjacent from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9NearFifteenBridge
open private two_step_first_direction_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeGirth

local notation "cubeFlip" => BalancedCriticalSpectrum.flip

private theorem no_square {S : Finset (Q 9)} (hbal : IsBalanced S)
    {x y u v : Q 9} (hxy : x ≠ y) (huv : u ≠ v)
    (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S) (hv : v ∈ S)
    (hxu : (hypercube 9).Adj x u) (huy : (hypercube 9).Adj u y)
    (hxv : (hypercube 9).Adj x v) (hvy : (hypercube 9).Adj v y) : False := by
  obtain ⟨i, hi⟩ := adjacent_exists_flip hxu
  obtain ⟨j, hj⟩ := adjacent_exists_flip huy
  obtain ⟨a, ha⟩ := adjacent_exists_flip hxv
  obtain ⟨b, hb⟩ := adjacent_exists_flip hvy
  have hij : i ≠ j := by
    rintro rfl
    exact hxy (by rw [hj, hi, BalancedCriticalSpectrum.flip_flip])
  have hab : a ≠ b := by
    rintro rfl
    exact hxy (by rw [hb, ha, BalancedCriticalSpectrum.flip_flip])
  have hword : cubeFlip (cubeFlip x i) j = cubeFlip (cubeFlip x a) b := by
    rw [← hi, ← hj, ← ha, ← hb]
  have hfirst := two_step_first_direction_eq hbal hij hab hx
    (by simpa only [hi] using hu) (by simpa only [hi, hj] using hy)
    (by simpa only [ha] using hv) hword
  exact huv (by rw [hi, ha, hfirst])

open Classical in
private theorem local_geometry (a : Axes) {C D : Finset (Q 9)} (x : Q 9) (b : Bool)
    (hmj : ({a.i, a.j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({a.i, a.k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ (hypercube 9).Adj u v)
    (hdeg : ∀ u ∈ C ∪ D, (directions (C ∪ D) u).card ≤ 3)
    (hbal : IsBalanced (C ∪ D)) :
    Geometry (Axes.selected a C D x b)
      (fun r s c => decide (Axes.point a x (!b) r s c ∈ C ∪ D))
      (fun r s c => decide (Axes.point a x (!b) r s c ∈ D)) := by
  let point (par : Bool) (u : Slot) := Axes.point a x par u.1 u.2.1 u.2.2
  let Ch := Axes.selected a C D x b
  let Op : Occupancy := fun r s c => decide (Axes.point a x (!b) r s c ∈ C ∪ D)
  have hChoice (u : Slot) : atSlot Ch u = true ↔ point b u ∈ sideSupport C D u.2.1 :=
    Axes.selected_iff a C D x b u.1 u.2.1 u.2.2
  have hUnion {v : Q 9} {s : Bool} (hv : v ∈ sideSupport C D s) : v ∈ C ∪ D := by
    cases s
    · exact mem_union_left D hv
    · exact mem_union_right C hv
  have hCh (u : Slot) (hu : atSlot Ch u = true) : point b u ∈ C ∪ D :=
    hUnion ((hChoice u).mp hu)
  have hOp (u : Slot) (hu : atSlot Op u = true) : point (!b) u ∈ C ∪ D :=
    of_decide_eq_true hu
  let neighbour (u : Slot) (t : Fin 6) : Slot :=
    ![u, (u.1, u.2.1, !u.2.2),
      (next u.1 0, u.2.1, u.2.2), (next u.1 1, u.2.1, u.2.2),
      (next u.1 2, u.2.1, u.2.2), across u] t
  have hTable (u : Slot) :
      localNeighbours u = [neighbour u 5, neighbour u 0, neighbour u 1,
        neighbour u 2, neighbour u 3, neighbour u 4] := by
    rcases u with ⟨r,s,c⟩
    rfl
  have hFlip (par : Bool) (u : Slot) (t : Fin 6) :
      point (!par) (neighbour u t) = cubeFlip (point par u) (Axes.degreeAxes a t) := by
    rcases u with ⟨r,s,c⟩
    fin_cases t
    · exact (Axes.flip_k a x par r s c).symm
    · exact (Axes.flip_j a x par r s c).symm
    · exact (Axes.flip_active a x par r s c 0).symm
    · exact (Axes.flip_active a x par r s c 1).symm
    · exact (Axes.flip_active a x par r s c 2).symm
    · exact (Axes.flip_i a x par r s c).symm
  have hLocal {par : Bool} {u v : Slot} (hv : v ∈ localNeighbours u) :
      (hypercube 9).Adj (point par u) (point (!par) v) := by
    rw [hTable] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    have he : ∃ t, v = neighbour u t := by
      rcases hv with h | h | h | h | h | h
      · exact ⟨5,h⟩
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
      · exact ⟨4,h⟩
    obtain ⟨t, ht⟩ := he
    rw [ht, hFlip]
    exact flip_adj _ _
  have hDegree {par : Bool} {B : Occupancy} (u : Slot)
      (hu : point par u ∈ C ∪ D)
      (hm : ∀ v, atSlot B v = true → point (!par) v ∈ C ∪ D) :
      localDegree B u ≤ 3 := by
    let F := univ.filter fun i : Fin 6 => atSlot B (neighbour u i) = true
    have hF : F.map (Axes.degreeAxes a) ⊆ directions (C ∪ D) (point par u) := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      exact (mem_directions _ _ _).mpr (hFlip par u i ▸ hm _ (mem_filter.mp hi).2)
    have hcard := (card_le_card hF).trans (hdeg _ hu)
    rw [card_map] at hcard
    have he : F.card = localDegree B u := by
      dsimp only [F]
      rw [card_eq_sum_ones, sum_filter]
      simp only [localDegree, hTable, Fin.sum_univ_succ, Fin.sum_univ_zero,
        List.countP_cons, List.countP_nil]
      rw [show (0 : Fin 5).succ = (1 : Fin 6) from rfl,
        show (0 : Fin 4).succ.succ = (2 : Fin 6) from rfl,
        show (0 : Fin 3).succ.succ.succ = (3 : Fin 6) from rfl,
        show (0 : Fin 2).succ.succ.succ.succ = (4 : Fin 6) from rfl,
        show (0 : Fin 1).succ.succ.succ.succ.succ = (5 : Fin 6) from rfl]
      omega
    exact he ▸ hcard
  have hInj (par : Bool) : Function.Injective (point par) := by
    rintro ⟨r,s,c⟩ ⟨r',s',c'⟩ he
    have hs := Axes.point_side_eq a x par par r r' s c s' c' he
    subst s'
    have hr := (Axes.point_project_eq a x par par r r' s c s c').mp
      (congrArg (fun y : Q 9 => y ∘ a.f) he)
    have hc := Axes.point_corner_eq a x par par r r' s c s c' he
    subst r'
    subst c'
    rfl
  refine ⟨Axes.exclusive a hmj hmk, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact hDegree (par := !b) u (hOp u hu) fun v hv => by simpa only [Bool.not_not] using hCh v hv
  · intro u hu
    exact hDegree (par := b) u (hCh u hu) hOp
  · intro u v hu hv hvc
    have hs : v.2.1 = u.2.1 := by
      rcases u with ⟨r,s,c⟩
      simp [freeNeighbours] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> rfl
    have ha := hLocal (par := !b) (u := u) (v := v) (by simp [localNeighbours, hv])
    rw [Bool.not_not] at ha
    exact (colour_of_adjacent hsep (hOp u hu) ((hChoice v).mp hvc) ha).trans hs
  · intro u hu hv
    have ha := hLocal (par := !b) (u := u) (v := across u) (by simp [localNeighbours])
    rw [Bool.not_not] at ha
    exact colour_of_adjacent hsep (hOp u hu) ((hChoice _).mp hv) ha
  · intro u v z t huv hzt hu hv hz ht hzu hzv htu htv
    have hlink (k l : Slot) (hl : l ∈ localNeighbours k) :
        (hypercube 9).Adj (point (!b) k) (point b l) := by
      simpa only [Bool.not_not] using hLocal (par := !b) (u := k) (v := l) hl
    exact no_square hbal ((hInj (!b)).ne huv) ((hInj b).ne hzt)
      (hOp u hu) (hOp v hv) (hCh z hz) (hCh t ht)
      (hlink u z hzu) (hlink v z hzv).symm (hlink u t htu) (hlink v t htv).symm


open Classical in
/-- On an opposite-colour pure edge, fourteen chosen slots and fifteen
opposite slots require at least twelve chosen slots on one side. -/
theorem fourteen_slot_occupancy {C D : Finset (Q 9)} (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {i j k : Fin 9} (hi : i ∉ univ.map e)
    (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmj : ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hsep : ∀ u ∈ C, ∀ v ∈ D, ¬ (hypercube 9).Adj u v)
    (hdeg : ∀ u ∈ C ∪ D, (directions (C ∪ D) u).card ≤ 3)
    (hbal : IsBalanced (C ∪ D)) :
    let L := (parityBank C (univ.map e) z b).card
    let R := (parityBank D (univ.map e) (cubeFlip z i) b).card
    let M := (parityBank (C ∪ D) (univ.map e) z (!b)).card
    let N := (parityBank (C ∪ D) (univ.map e) (cubeFlip z i) (!b)).card
    L + R = 14 → 0 < L → 0 < R → L + M ≤ 17 → R + N ≤ 17 → 15 ≤ M + N →
      12 ≤ max L R ∧ M + N ≤ 16 := by
  intro L R M N h14 hL hR hLM hRN h15
  let A : Finset (Fin 9) := univ.map e
  let E : Finset (Fin 9) := A \ {j, k}
  have hsub : ({j, k} : Finset (Fin 9)) ⊆ A := insert_subset hj (singleton_subset_iff.mpr hk)
  have hE : E.card = 3 := by
    dsimp only [E]
    rw [card_sdiff_of_subset hsub, card_pair hjk] <;> simp [A]
  let equiv : Fin 3 ≃ ↥E := (Finset.equivFinOfCardEq hE).symm
  let f : Fin 3 ↪ Fin 9 := equiv.toEmbedding.trans (Function.Embedding.subtype (· ∈ E))
  have hf : univ.map f = E := by
    ext l
    rw [mem_map]
    constructor
    · rintro ⟨t, _, rfl⟩
      exact (equiv t).property
    · intro hl
      refine ⟨equiv.symm ⟨l, hl⟩, mem_univ _, ?_⟩
      change (equiv (equiv.symm ⟨l, hl⟩)).val = l
      rw [Equiv.apply_symm_apply]
  let a : Axes := ⟨A, i, j, k, f, hi, hj, hk, hjk, hf⟩
  let Ch := Axes.selected a C D z b
  let Op : Occupancy := fun r s c => decide (Axes.point a z (!b) r s c ∈ C ∪ D)
  have hCh (s : Bool) : bankCount Ch s =
      (parityBank (sideSupport C D s) A (Axes.centre a z s) b).card := by
    rw [bankCount_eq_sum]
    exact (Axes.card_selected a C D z b s).symm
  have hOp (s : Bool) : bankCount Op s =
      (parityBank (C ∪ D) A (Axes.centre a z s) (!b)).card := by
    rw [bankCount_eq_sum]
    exact (Axes.card_bank a z (!b) s (C ∪ D)).symm
  have hleft : bankCount Ch false = L := hCh false
  have hright : bankCount Ch true = R := hCh true
  have hnear : bankCount Op false = M := hOp false
  have hfar : bankCount Op true = N := hOp true
  have hLocal := local_geometry a z b hmj hmk hsep hdeg hbal
  have hcap (s : Bool) : bankCount Ch s + bankCount Op s ≤ 17 := by
    cases s
    · simpa only [hleft, hnear] using hLM
    · simpa only [hright, hfar] using hRN
  have h := fourteen_local_screen hLocal (by rw [hleft, hright]; exact h14)
    (hleft.symm ▸ hL) (hright.symm ▸ hR) hcap (by rw [hnear, hfar]; exact h15)
  change 12 ≤ max (bankCount Ch false) (bankCount Ch true) ∧
    bankCount Op false + bankCount Op true ≤ 16 at h
  rw [hleft, hright, hnear, hfar] at h
  exact h

#print axioms fourteen_slot_occupancy

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenBridge
