/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseActionGeometry
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transverse cube actions lift to balanced cubic supports and their forbidden contacts. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenSquareOrbitCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.HuangBalancedSymmetry

/-! Transport of a pair of chosen colour supports to a transverse layout representative. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TransverseActionGeometry

open Finset
open scoped Classical
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip_adj IsBalanced)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeGirth (adjacent_exists_flip)
open Q9IsotropicHuang (parity)
open Q9ChosenBankTransport (lift transverse chosenSupport mem_chosenSupport_iff maskWord)
open Q9ChosenSquareOrbitCapacity (NoChosenContact chosenAt Mask maskWord_flip)
open private flip_lift_free flip_lift_transverse from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private maskWord_injective from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenSquareOrbitCapacity
open private parity_flip foldl_flip_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

/-- Extend the action on the transverse word by the identity on the free word. -/
def extend (g : Q 4 ≃ Q 4) : Q 9 ≃ Q 9 :=
  (Fin.appendEquiv 5 4).symm.trans
    (((Equiv.refl (Q 5)).prodCongr g).trans (Fin.appendEquiv 5 4))

@[simp] theorem extend_lift (g : Q 4 ≃ Q 4) (u : Q 5) (p : Q 4) :
    extend g (lift u p) = lift u (g p) := by
  change extend g (Fin.appendEquiv 5 4 (u, p)) = _
  simp only [extend, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  rfl

@[simp] theorem extend_refl : extend (Equiv.refl (Q 4)) = Equiv.refl (Q 9) := by
  ext x : 1
  obtain ⟨⟨u, p⟩, rfl⟩ := (Fin.appendEquiv (α := Bool) 5 4).surjective x
  change extend (Equiv.refl (Q 4)) (lift u p) = lift u p
  exact extend_lift _ _ _

theorem extend_trans (g h : Q 4 ≃ Q 4) :
    extend (g.trans h) = (extend g).trans (extend h) := by
  ext x : 1
  obtain ⟨⟨u, p⟩, rfl⟩ := (Fin.appendEquiv (α := Bool) 5 4).surjective x
  change extend (g.trans h) (lift u p) = extend h (extend g (lift u p))
  simp only [extend_lift, Equiv.trans_apply]

/-- The lifted direction permutation fixes all five free coordinates. -/
def extendAxes (pi : Fin 4 ≃ Fin 4) : Fin 9 ≃ Fin 9 :=
  finSumFinEquiv.symm.trans
    (((Equiv.refl (Fin 5)).sumCongr pi).trans finSumFinEquiv)

@[simp] theorem extendAxes_free (pi : Fin 4 ≃ Fin 4) (i : Fin 5) :
    extendAxes pi (i.castAdd 4) = i.castAdd 4 := by
  change finSumFinEquiv
    (Sum.map id pi (finSumFinEquiv.symm (i.castAdd 4))) = i.castAdd 4
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] theorem extendAxes_transverse (pi : Fin 4 ≃ Fin 4) (i : Fin 4) :
    extendAxes pi (transverse i) = transverse (pi i) := by
  change finSumFinEquiv
    (Sum.map id pi (finSumFinEquiv.symm (Fin.natAdd 5 i))) = Fin.natAdd 5 (pi i)
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

variable {g : Q 4 ≃ Q 4} {pi : Fin 4 ≃ Fin 4}

theorem extend_flip
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) (x : Q 9) (k : Fin 9) :
    extend g (flip x k) = flip (extend g x) (extendAxes pi k) := by
  obtain ⟨⟨u, p⟩, rfl⟩ := (Fin.appendEquiv (α := Bool) 5 4).surjective x
  change extend g (flip (lift u p) k) = _
  refine Fin.addCases (m := 5) (n := 4) (motive := fun k =>
    extend g (flip (lift u p) k) = flip (extend g (lift u p)) (extendAxes pi k)) ?_ ?_ k
  · intro i
    simp only [flip_lift_free, extend_lift, extendAxes_free]
  · intro i
    change extend g (flip (lift u p) (transverse i)) =
      flip (extend g (lift u p)) (extendAxes pi (transverse i))
    simp only [flip_lift_transverse, extend_lift, extendAxes_transverse, hg]

/-- The image of the zero vertex determines whether the ambient parity classes swap. -/
def shiftParity (g : Q 4 ≃ Q 4) (b : Bool) : Bool :=
  if parity (extend g (fun _ => false)) then !b else b

theorem parity_extend
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) (x : Q 9) :
    parity (extend g x) = shiftParity g (parity x) := by
  let origin : Q 9 := fun _ => false
  have hzero : parity origin = false := by
    change (∑ _ : Fin 9, (0 : Bool)) = 0
    simp
  have hstep (word : List (Fin 9)) (y : Q 9)
      (hy : parity (extend g y) = shiftParity g (parity y)) :
      parity (extend g (word.foldl flip y)) = shiftParity g (parity (word.foldl flip y)) := by
    induction word generalizing y with
    | nil => exact hy
    | cons i word ih =>
      rw [List.foldl_cons]
      apply ih
      rw [extend_flip hg, parity_flip, parity_flip, hy]
      by_cases ht : parity (extend g (fun _ => false)) = true <;> simp [shiftParity, ht]
  let axes : Finset (Fin 9) := univ.filter (fun i => x i = true)
  have hx : axes.toList.foldl flip origin = x := by
    funext i
    rw [foldl_flip_apply _ (nodup_toList _) origin i]
    cases hi : x i <;> simp [axes, origin, hi]
  rw [← hx]
  apply hstep
  rw [hzero]
  unfold shiftParity
  cases parity (extend g origin) <;> rfl

theorem parity_extend_iff
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) (x : Q 9) (b : Bool) :
    parity (extend g x) = shiftParity g b ↔ parity x = b := by
  rw [parity_extend hg]
  unfold shiftParity
  split <;> simp

theorem chosenSupport_map
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) (C : Finset (Q 9)) (b : Bool) :
    chosenSupport (C.map (extend g).toEmbedding) (shiftParity g b) =
      (chosenSupport C b).map g.toEmbedding := by
  ext q
  obtain ⟨p, rfl⟩ := g.surjective q
  simp only [mem_map_equiv, Equiv.symm_apply_apply, mem_chosenSupport_iff,
    ← extend_lift, parity_extend_iff hg]

theorem card_chosen_map
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) (C : Finset (Q 9)) (b : Bool) :
    ((C.map (extend g).toEmbedding).filter (fun x => parity x = shiftParity g b)).card =
      (C.filter (fun x => parity x = b)).card := by
  rw [Finset.filter_map, Finset.card_map]
  exact congrArg Finset.card (Finset.filter_congr fun x _ => parity_extend_iff hg x b)

theorem regular_balanced_map
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) {C : Finset (Q 9)} {d : ℕ}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree d)
    (hb : IsBalanced C) :
    ((hypercube 9).induce ((C.map (extend g).toEmbedding : Finset (Q 9)) : Set (Q 9))).IsRegularOfDegree d ∧
      IsBalanced (C.map (extend g).toEmbedding) := by
  rw [map_eq_image]
  exact HuangBalancedSymmetry.cube_action_regular_balanced
    (extend g) (extendAxes pi) (extend_flip hg) hr hb

theorem adj_extend_iff
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) (x y : Q 9) :
    (hypercube 9).Adj (extend g x) (extend g y) ↔ (hypercube 9).Adj x y := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := adjacent_exists_flip h
    obtain ⟨i, rfl⟩ := (extendAxes pi).surjective j
    rw [← extend_flip hg] at hj
    rw [(extend g).injective hj]
    exact flip_adj x i
  · intro h
    obtain ⟨i, rfl⟩ := adjacent_exists_flip h
    rw [extend_flip hg]
    exact flip_adj _ _

theorem no_adjacency_map
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) {C D : Finset (Q 9)}
    (h : ∀ x ∈ C, ∀ y ∈ D, ¬(hypercube 9).Adj x y) :
    ∀ x ∈ C.map (extend g).toEmbedding, ∀ y ∈ D.map (extend g).toEmbedding,
      ¬(hypercube 9).Adj x y := by
  intro x hx y hy hxy
  obtain ⟨x₀, hx₀, rfl⟩ := mem_map.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := mem_map.mp hy
  exact h x₀ hx₀ y₀ hy₀ ((adj_extend_iff hg x₀ y₀).mp hxy)

private theorem maskWord_surjective : Function.Surjective maskWord :=
  ((Fintype.bijective_iff_injective_and_card maskWord).mpr
    ⟨maskWord_injective, by decide⟩).surjective

/-- The contact condition in transverse words, independent of mask numbering. -/
theorem noChosenContact_iff {C D : Finset (Q 9)} {b : Bool} :
    NoChosenContact C D b ↔
      ∀ (u : Q 5) (p : Q 4) (i : Fin 4),
        (lift u p ∈ C ∧ parity (lift u p) = b) →
          ¬(lift (flip u 0) (flip p i) ∈ D ∧ parity (lift (flip u 0) (flip p i)) = b) := by
  unfold NoChosenContact
  simp only [chosenAt, mem_filter, mem_univ, true_and, maskWord_flip]
  constructor
  · intro h u p i
    obtain ⟨m, rfl⟩ := maskWord_surjective p
    exact h u m i
  · intro h u m i
    exact h u (maskWord m) i

theorem noChosenContact_comm {C D : Finset (Q 9)} {b : Bool} :
    NoChosenContact C D b ↔ NoChosenContact D C b := by
  rw [noChosenContact_iff, noChosenContact_iff]
  constructor <;> intro h u p i hp hq <;>
    exact h (flip u 0) (flip p i) i hq (by simpa only [BalancedCriticalSpectrum.flip_flip] using hp)

theorem noChosenContact_map_iff
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) (C D : Finset (Q 9)) (b : Bool) :
    NoChosenContact (C.map (extend g).toEmbedding) (D.map (extend g).toEmbedding)
        (shiftParity g b) ↔ NoChosenContact C D b := by
  rw [noChosenContact_iff, noChosenContact_iff]
  have hpair (u : Q 5) (p : Q 4) (i : Fin 4) :
      ((lift u (g p) ∈ C.map (extend g).toEmbedding ∧
        parity (lift u (g p)) = shiftParity g b) →
        ¬(lift (flip u 0) (flip (g p) (pi i)) ∈ D.map (extend g).toEmbedding ∧
          parity (lift (flip u 0) (flip (g p) (pi i))) = shiftParity g b)) ↔
      ((lift u p ∈ C ∧ parity (lift u p) = b) →
        ¬(lift (flip u 0) (flip p i) ∈ D ∧ parity (lift (flip u 0) (flip p i)) = b)) := by
    simp only [← hg, ← extend_lift, mem_map_equiv, Equiv.symm_apply_apply, parity_extend_iff hg]
  constructor
  · intro h u p i
    exact (hpair u p i).mp (h u (g p) (pi i))
  · intro h u q j
    obtain ⟨p, rfl⟩ := g.surjective q
    obtain ⟨i, rfl⟩ := pi.surjective j
    exact (hpair u p i).mpr (h u p i)

/-- Transport the two components to the same representative coordinates and parity. -/
theorem transport
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) {C D : Finset (Q 9)} (b : Bool)
    (hC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hAdj : ∀ x ∈ C, ∀ y ∈ D, ¬(hypercube 9).Adj x y)
    (hContact : NoChosenContact C D b) :
    let C' := C.map (extend g).toEmbedding
    let D' := D.map (extend g).toEmbedding
    let b' := shiftParity g b
    chosenSupport C' b' = (chosenSupport C b).map g.toEmbedding ∧
    chosenSupport D' b' = (chosenSupport D b).map g.toEmbedding ∧
    C'.card = C.card ∧ D'.card = D.card ∧
    (C'.filter (fun x => parity x = b')).card = (C.filter (fun x => parity x = b)).card ∧
    (D'.filter (fun x => parity x = b')).card = (D.filter (fun x => parity x = b)).card ∧
    (((hypercube 9).induce (C' : Set (Q 9))).IsRegularOfDegree 3 ∧ IsBalanced C') ∧
    (((hypercube 9).induce (D' : Set (Q 9))).IsRegularOfDegree 3 ∧ IsBalanced D') ∧
    (∀ x ∈ C', ∀ y ∈ D', ¬(hypercube 9).Adj x y) ∧ NoChosenContact C' D' b' :=
  ⟨chosenSupport_map hg C b, chosenSupport_map hg D b, card_map _, card_map _,
    card_chosen_map hg C b, card_chosen_map hg D b,
    regular_balanced_map hg hC hbC, regular_balanced_map hg hD hbD,
    no_adjacency_map hg hAdj, (noChosenContact_map_iff hg C D b).mpr hContact⟩

/-- A cover by any of the three capacity layouts gives the exclusion in the original coordinates. -/
theorem no_129_of_transverse_layout
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) {C D : Finset (Q 9)} {b : Bool}
    {L : Q9ChosenSquareOrbitCapacity.Layout}
    (hC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hContact : NoChosenContact C D b)
    (hred : ∀ p, maskWord p ∈ (chosenSupport C b).map g.toEmbedding → p ∈ L.red)
    (hblue : ∀ p, maskWord p ∈ (chosenSupport D b).map g.toEmbedding → p ∈ L.blue) :
    (C.filter (fun x => parity x = b)).card + (D.filter (fun x => parity x = b)).card ≠ 129 := by
  obtain ⟨hrC, hbalC⟩ := regular_balanced_map hg hC hbC
  obtain ⟨hrD, hbalD⟩ := regular_balanced_map hg hD hbD
  rw [← card_chosen_map hg C b, ← card_chosen_map hg D b]
  exact Q9ChosenSquareOrbitCapacity.no_129_component_chosen hrC hrD hbalC hbalD
    (by rwa [chosenSupport_map hg]) (by rwa [chosenSupport_map hg])
    ((noChosenContact_map_iff hg C D b).mpr hContact)

#print axioms extend_flip
#print axioms parity_extend
#print axioms noChosenContact_comm
#print axioms transport
#print axioms no_129_of_transverse_layout

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TransverseActionGeometry
