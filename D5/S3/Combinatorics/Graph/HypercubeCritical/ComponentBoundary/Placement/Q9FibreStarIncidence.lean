/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9FibreStarIncidence
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Cubic degree and common-neighbour bounds constrain holes in adjacent cube fibres. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.HuangThreeColumnIntegrality
import D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.BinaryCubeKernelSupport
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

/-! A local bound on one parity bank in terms of holes in its four adjacent fibres. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9FibreStarIncidence

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
open BalancedCubeComponentBoundary (directions mem_directions flip_injective)
open BalancedCubeGirth (flip_comm)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (restrictToFibre sameFibre freeEdges)
open CoordinateHalves.BinaryCubeKernelSupport (cubeFinsetEquiv cubeFinsetEquiv_flip)
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

private theorem sum_card_filter_comm {α β : Type*} (U : Finset α) (V : Finset β)
    (p : α → β → Prop) [∀ a b, Decidable (p a b)] :
    (∑ a ∈ U, (V.filter (p a)).card) = ∑ b ∈ V, (U.filter fun a => p a b).card := by
  simpa only [bipartiteAbove, bipartiteBelow] using
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := V) p)

-- Count the same free edges from either end, with a test on the opposite endpoint.
open Classical in
private theorem sum_free_flip {L Y : Finset (Q 9)} {A : Finset (Fin 9)}
    (hflip : ∀ x ∈ L, ∀ j ∈ A, BalancedCriticalSpectrum.flip x j ∈ Y) (p : Q 9 → Prop)
    [DecidablePred p] :
    (∑ x ∈ L, (A.filter fun j => p (BalancedCriticalSpectrum.flip x j)).card) =
      ∑ y ∈ Y, if p y then (A.filter fun j => BalancedCriticalSpectrum.flip y j ∈ L).card else 0 := by
  calc
    _ = ∑ j ∈ A, (L.filter fun x => p (BalancedCriticalSpectrum.flip x j)).card :=
      sum_card_filter_comm L A (fun x j => p (BalancedCriticalSpectrum.flip x j))
    _ = ∑ j ∈ A, (Y.filter fun y => BalancedCriticalSpectrum.flip y j ∈ L ∧ p y).card := by
      apply sum_congr rfl
      intro j hj
      apply card_bij' (fun x _ => BalancedCriticalSpectrum.flip x j) (fun y _ => BalancedCriticalSpectrum.flip y j)
      · intro x hx
        obtain ⟨hxL, hp⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hflip x hxL j hj, by simpa only [BalancedCriticalSpectrum.flip_flip] using hxL, hp⟩
      · intro y hy
        obtain ⟨_, hyL, hp⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hyL, by simpa only [BalancedCriticalSpectrum.flip_flip] using hp⟩
      · intro x _
        exact BalancedCriticalSpectrum.flip_flip x j
      · intro y _
        exact BalancedCriticalSpectrum.flip_flip y j
    _ = ∑ y ∈ Y, (A.filter fun j => BalancedCriticalSpectrum.flip y j ∈ L ∧ p y).card :=
      sum_card_filter_comm A Y (fun j y => BalancedCriticalSpectrum.flip y j ∈ L ∧ p y)
    _ = _ := by
      apply sum_congr rfl
      intro y _
      by_cases hp : p y <;> simp [hp]

private theorem sameFibre_flip_both {A : Finset (Fin 9)} {z x : Q 9}
    (h : sameFibre A z x) (i : Fin 9) : sameFibre A (BalancedCriticalSpectrum.flip z i) (BalancedCriticalSpectrum.flip x i) := by
  intro j hj
  by_cases hji : j = i
  · subst j
    simp only [BalancedCriticalSpectrum.flip_apply_same, h i hj]
  · simpa only [BalancedCriticalSpectrum.flip, Function.update_of_ne hji] using h j hj

private def freeAdjacent (A : Finset (Fin 9)) (x y : Q 9) : Prop :=
  ∃ j ∈ A, BalancedCriticalSpectrum.flip x j = y

private theorem freeAdjacent_symm {A : Finset (Fin 9)} {x y : Q 9}
    (h : freeAdjacent A x y) : freeAdjacent A y x := by
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨j, hj, BalancedCriticalSpectrum.flip_flip x j⟩

open Classical in
private theorem card_filter_freeAdjacent (A : Finset (Fin 9)) (x : Q 9) (V : Finset (Q 9)) :
    (V.filter (freeAdjacent A x)).card = (A.filter fun j => BalancedCriticalSpectrum.flip x j ∈ V).card := by
  symm
  apply card_bij (fun j _ => BalancedCriticalSpectrum.flip x j)
  · intro j hj
    obtain ⟨hjA, hjV⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hjV, j, hjA, rfl⟩
  · intro j _ k _ h
    exact flip_injective x h
  · intro y hy
    obtain ⟨hyV, j, hj, rfl⟩ := mem_filter.mp hy
    exact ⟨j, mem_filter.mpr ⟨hj, hyV⟩, rfl⟩

open Classical in
-- Count incidences from the neighbours of y to the other holes.
private theorem card_incident_hole_le {A : Finset (Fin 9)} {X T : Finset (Q 9)}
    {y : Q 9} (hy : y ∈ T) (hX : ∀ x ∈ X, freeAdjacent A x y)
    (hT : ∀ x ∈ X, 3 ≤ (T.filter (freeAdjacent A x)).card) :
    X.card ≤ A.card ∧ X.card ≤ T.card - 1 := by
  have haxes : X ⊆ A.image (BalancedCriticalSpectrum.flip y) := by
    intro x hx
    obtain ⟨j, hj, he⟩ := freeAdjacent_symm (hX x hx)
    exact mem_image.mpr ⟨j, hj, he⟩
  have haxis_bound : X.card ≤ A.card := by
    simpa only [card_image_of_injective A (flip_injective y)] using card_le_card haxes
  have hother (x : Q 9) (hx : x ∈ X) :
      2 ≤ ((T.erase y).filter (freeAdjacent A x)).card := by
    have hyx : y ∈ T.filter (freeAdjacent A x) := mem_filter.mpr ⟨hy, hX x hx⟩
    have herase : (T.erase y).filter (freeAdjacent A x) =
        (T.filter (freeAdjacent A x)).erase y := by
      ext v
      simp only [mem_filter, mem_erase]
      tauto
    rw [herase, card_erase_of_mem hyx]
    have := hT x hx
    omega
  let encode := cubeFinsetEquiv 9
  have hneighbor {v x : Q 9} (h : freeAdjacent A v x) :
      encode x ∈ HuangThreeColumnIntegrality.neighbors (encode v) := by
    obtain ⟨j, _, rfl⟩ := h
    unfold HuangThreeColumnIntegrality.neighbors
    exact mem_image.mpr ⟨j, mem_univ _, (cubeFinsetEquiv_flip v j).symm⟩
  have hcommon (v : Q 9) (hv : v ∈ T.erase y) :
      (X.filter fun x => freeAdjacent A x v).card ≤ 2 := by
    let C := X.filter fun x => freeAdjacent A x v
    have hsub : C.image encode ⊆
        HuangThreeColumnIntegrality.neighbors (encode y) ∩
          HuangThreeColumnIntegrality.neighbors (encode v) := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      obtain ⟨hxX, hxv⟩ := mem_filter.mp hx
      exact mem_inter.mpr
        ⟨hneighbor (freeAdjacent_symm (hX x hxX)), hneighbor (freeAdjacent_symm hxv)⟩
    have hne : encode y ≠ encode v := fun he => (mem_erase.mp hv).1 (encode.injective he).symm
    change C.card ≤ 2
    rw [← card_image_of_injective C encode.injective]
    exact (card_le_card hsub).trans (HuangThreeColumnIntegrality.common_neighbors_card_le_two hne)
  have hd : X.card * 2 ≤ (T.erase y).card * 2 :=
    card_mul_le_card_mul (freeAdjacent A) hother hcommon
  rw [card_erase_of_mem hy] at hd
  exact ⟨haxis_bound, by omega⟩

open Classical in
/-- The strengthened hole bound, exact count of holes over the occupied centre,
and pointwise supply of holes in occupied transverse directions.
`U i` consists of the literal holes in neighbour `i` whose transverse flip back
to the centre lies outside the opposite occupied parity bank `P`. -/
theorem fibre_star_outside_incidence (S : Finset (Q 9))
    (hreg : ∀ x ∈ S, (directions S x).card = 3)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (z : Q 9) (b : Bool) :
    let A := univ.map e
    let L := (restrictToFibre S A z).filter (fun x => parity x = b)
    let Y := (restrictToFibre univ A z).filter (fun y => parity y = !b)
    let P := Y.filter (fun y => y ∈ S)
    let H (i : Fin 4) :=
      (restrictToFibre univ A (BalancedCriticalSpectrum.flip z (g i))).filter (fun x => parity x = b ∧ x ∉ S)
    let U (i : Fin 4) := (H i).filter (fun u => BalancedCriticalSpectrum.flip u (g i) ∉ P)
    let r (x : Q 9) := (A.filter fun j => BalancedCriticalSpectrum.flip x j ∈ S).card
    (9 * L.card + 5 * P.card + (∑ i : Fin 4, (6 - (H i).card) * (U i).card) ≤
      5 * (∑ i : Fin 4, (H i).card)) ∧
    ((∑ i : Fin 4, ((H i).card - (U i).card)) = (freeEdges S L A).card + P.card) ∧
    (∀ x ∈ L, 3 - r x ≤ (univ.filter fun i : Fin 4 =>
      BalancedCriticalSpectrum.flip x (g i) ∈ S ∧ 3 - r x ≤ (U i).card).card) ∧
    (∀ i : Fin 4, (H i).card - (U i).card ≤ P.card) ∧
    ((freeEdges S L A).card ≤ 3 * P.card) ∧
    ((∑ x ∈ L, r x) = (freeEdges S L A).card) ∧
    (∀ x ∈ L, r x ≤ 3) := by
  intro A L Y P H U r
  let outside (x : Q 9) := univ.filter fun i : Fin 4 => BalancedCriticalSpectrum.flip x (g i) ∈ S
  let k (y : Q 9) := (A.filter fun j => BalancedCriticalSpectrum.flip y j ∈ L).card
  let m (y : Q 9) := (univ.filter fun i : Fin 4 => BalancedCriticalSpectrum.flip y (g i) ∉ S).card
  let missing (x : Q 9) (i : Fin 4) := (A.filter fun j => BalancedCriticalSpectrum.flip (BalancedCriticalSpectrum.flip x (g i)) j ∉ S).card
  let T (i : Fin 4) := Y.filter fun y => BalancedCriticalSpectrum.flip y (g i) ∉ S
  let W (i : Fin 4) := (T i).filter fun y => y ∉ P

  have hA : A.card = 5 := by simp [A]
  have hout (i : Fin 4) : g i ∉ A := (hcover _).mpr ⟨i, rfl⟩
  have memL {x : Q 9} : x ∈ L ↔ x ∈ S ∧ sameFibre A z x ∧ parity x = b := by
    simp [L, restrictToFibre, and_assoc]
  have memY {y : Q 9} : y ∈ Y ↔ sameFibre A z y ∧ parity y = !b := by
    simp [Y, restrictToFibre]
  have memH {i : Fin 4} {x : Q 9} :
      x ∈ H i ↔ sameFibre A (BalancedCriticalSpectrum.flip z (g i)) x ∧ parity x = b ∧ x ∉ S := by
    simp [H, restrictToFibre]
  have hactive {x : Q 9} {j : Fin 9} (hx : sameFibre A z x) (hj : j ∈ A) :
      sameFibre A z (BalancedCriticalSpectrum.flip x j) :=
    fun l hl => (flip_same_fibre (z := x) hj l hl).trans (hx l hl)
  have hLY : ∀ x ∈ L, ∀ j ∈ A, BalancedCriticalSpectrum.flip x j ∈ Y := by
    intro x hx j hj
    obtain ⟨_, hf, hp⟩ := memL.mp hx
    exact memY.mpr ⟨hactive hf hj, by rw [parity_flip, hp]⟩

  have hdegree (x : Q 9) (hx : x ∈ S) : r x + (outside x).card = 3 := by
    have hfree : (A.filter fun j => BalancedCriticalSpectrum.flip x j ∈ S) = directions S x ∩ A := by
      ext j
      simp only [mem_filter, mem_inter, mem_directions, and_comm]
    have hoff : (outside x).map g = directions S x \ A := by
      ext j
      simp only [outside, mem_map, mem_filter, mem_univ, true_and, mem_sdiff, mem_directions]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, hout i⟩
      · rintro ⟨hj, hjA⟩
        obtain ⟨i, rfl⟩ := (hcover j).mp hjA
        exact ⟨i, hj, rfl⟩
    calc
      r x + (outside x).card = (directions S x ∩ A).card + (directions S x \ A).card := by
        rw [← hoff, card_map, ← hfree]
      _ = (directions S x).card := card_inter_add_card_sdiff _ _
      _ = 3 := hreg x hx
  have hsplitOutside (y : Q 9) : (outside y).card + m y = 4 := by
    simpa [outside, m] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin 4))) (fun i => BalancedCriticalSpectrum.flip y (g i) ∈ S))
  have hk_eq (y : Q 9) (hy : y ∈ Y) : k y = r y := by
    dsimp only [k, r]
    congr 1
    ext j
    simp only [mem_filter, memL]
    constructor
    · rintro ⟨hj, hs, _, _⟩
      exact ⟨hj, hs⟩
    · rintro ⟨hj, hs⟩
      obtain ⟨hf, hp⟩ := memY.mp hy
      exact ⟨hj, hs, hactive hf hj, by rw [parity_flip, hp, Bool.not_not]⟩

  -- Each selected outside neighbour already spends one of its three edges
  -- on the return to the centre, leaving at least three free holes.
  have hmissing (x : Q 9) (i : Fin 4) (hx : x ∈ S) (hi : BalancedCriticalSpectrum.flip x (g i) ∈ S) :
      3 ≤ missing x i := by
    let u := BalancedCriticalSpectrum.flip x (g i)
    have hback : 0 < (outside u).card := card_pos.mpr ⟨i, mem_filter.mpr
      ⟨mem_univ _, by simpa [u] using hx⟩⟩
    have hd := hdegree u hi
    have hf : r u + missing x i = 5 := by
      simpa only [r, missing, u, hA] using
        (card_filter_add_card_filter_not (s := A) (fun j => BalancedCriticalSpectrum.flip u j ∈ S))
    omega
  -- Transport the holes, preserving any test on their centre positions.
  have htransport (i : Fin 4) (p : Q 9 → Prop) [DecidablePred p] :
      ((T i).filter p).card = ((H i).filter fun u => p (BalancedCriticalSpectrum.flip u (g i))).card := by
    apply card_bij' (fun y _ => BalancedCriticalSpectrum.flip y (g i)) (fun u _ => BalancedCriticalSpectrum.flip u (g i))
    · intro y hy
      obtain ⟨hyT, hp⟩ := mem_filter.mp hy
      obtain ⟨hyY, hs⟩ := mem_filter.mp hyT
      obtain ⟨hf, hb⟩ := memY.mp hyY
      exact mem_filter.mpr
        ⟨memH.mpr ⟨sameFibre_flip_both hf _, by rw [parity_flip, hb, Bool.not_not], hs⟩,
          by simpa only [BalancedCriticalSpectrum.flip_flip] using hp⟩
    · intro u hu
      obtain ⟨huH, hp⟩ := mem_filter.mp hu
      obtain ⟨hf, hb, hs⟩ := memH.mp huH
      have hf' := sameFibre_flip_both hf (g i)
      exact mem_filter.mpr
        ⟨mem_filter.mpr
          ⟨memY.mpr ⟨by simpa only [BalancedCriticalSpectrum.flip_flip] using hf', by rw [parity_flip, hb]⟩,
            by simpa only [BalancedCriticalSpectrum.flip_flip] using hs⟩, hp⟩
    · intro y _
      exact BalancedCriticalSpectrum.flip_flip y (g i)
    · intro u _
      exact BalancedCriticalSpectrum.flip_flip u (g i)
  have hTcard (i : Fin 4) : (T i).card = (H i).card := by
    simpa only [filter_true] using htransport i (fun _ => True)
  have hUcard (i : Fin 4) : (W i).card = (U i).card :=
    htransport i (fun y => y ∉ P)

  have hE : (freeEdges S L A).card = ∑ x ∈ L, r x := by
    have hmap (p : Q 9 × Fin 9) (hp : p ∈ freeEdges S L A) : p.1 ∈ L :=
      (mem_product.mp (mem_filter.mp hp).1).1
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := L) hmap]
    apply sum_congr rfl
    intro x hx
    symm
    apply card_bij' (fun j _ => (x, j)) (fun p _ => p.2)
    · intro j hj
      obtain ⟨hjA, hjS⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx, hjA⟩, hjS⟩, rfl⟩
    · intro p hp
      obtain ⟨hpE, hpx⟩ := mem_filter.mp hp
      obtain ⟨hpLA, hpS⟩ := mem_filter.mp hpE
      exact mem_filter.mpr ⟨(mem_product.mp hpLA).2, hpx ▸ hpS⟩
    · intro j _
      rfl
    · intro p hp
      exact Prod.ext (mem_filter.mp hp).2.symm rfl
  have hcenter : (∑ y ∈ P, k y) = (freeEdges S L A).card := by
    rw [hE]
    calc
      _ = ∑ y ∈ Y, if y ∈ S then k y else 0 := by
        change (∑ y ∈ Y.filter (fun y => y ∈ S), k y) = _
        rw [sum_filter]
      _ = _ := (sum_free_flip hLY (fun y => y ∈ S)).symm

  have hinP (i : Fin 4) :
      (H i).card - (U i).card = (P.filter fun y => BalancedCriticalSpectrum.flip y (g i) ∉ S).card := by
    have hinside : (T i).filter (fun y => y ∈ P) =
        P.filter (fun y => BalancedCriticalSpectrum.flip y (g i) ∉ S) := by
      ext y
      simp only [T, P, mem_filter]
      tauto
    have hpart := card_filter_add_card_filter_not (s := T i) (fun y => y ∈ P)
    change ((T i).filter (fun y => y ∈ P)).card + (W i).card = (T i).card at hpart
    rw [hinside, hUcard i, hTcard i] at hpart
    omega
  have hcenterCap : (freeEdges S L A).card ≤ 3 * P.card := by
    rw [← hcenter]
    calc
      _ ≤ ∑ y ∈ P, 3 := by
        apply sum_le_sum
        intro y hy
        obtain ⟨hyY, hyS⟩ := mem_filter.mp hy
        have := hk_eq y hyY
        have := hdegree y hyS
        omega
      _ = _ := by simp [Nat.mul_comm]
  -- Holes transported to P contribute exactly one plus the free degree at P.
  have hbalance :
      (∑ i : Fin 4, ((H i).card - (U i).card)) = (freeEdges S L A).card + P.card := by
    calc
      _ = ∑ i : Fin 4, (P.filter fun y => BalancedCriticalSpectrum.flip y (g i) ∉ S).card :=
        sum_congr rfl (fun i _ => hinP i)
      _ = ∑ y ∈ P, m y :=
        (sum_card_filter_comm P univ (fun (y : Q 9) (i : Fin 4) => BalancedCriticalSpectrum.flip y (g i) ∉ S)).symm
      _ = ∑ y ∈ P, (k y + 1) := by
        apply sum_congr rfl
        intro y hy
        obtain ⟨hyY, hyS⟩ := mem_filter.mp hy
        have := hk_eq y hyY
        have := hdegree y hyS
        have := hsplitOutside y
        omega
      _ = _ := by
        rw [sum_add_distrib, hcenter]
        simp

  have hmissing_eq (x : Q 9) (hx : x ∈ L) (i : Fin 4) :
      ((T i).filter (freeAdjacent A x)).card = missing x i := by
    rw [card_filter_freeAdjacent]
    dsimp only [missing]
    congr 1
    ext j
    simp only [T, mem_filter]
    constructor
    · rintro ⟨hj, _, hhole⟩
      exact ⟨hj, by simpa only [flip_comm x j (g i)] using hhole⟩
    · rintro ⟨hj, hhole⟩
      exact ⟨hj, hLY x hx j hj, by simpa only [flip_comm x j (g i)] using hhole⟩

  have hrow (x : Q 9) (hx : x ∈ L) (i : Fin 4) (hi : BalancedCriticalSpectrum.flip x (g i) ∈ S) :
      3 - r x ≤ ((W i).filter (freeAdjacent A x)).card := by
    let N := (T i).filter (freeAdjacent A x)
    have hin : (N.filter (fun y => y ∈ P)).card ≤ r x := by
      calc
        _ ≤ (P.filter (freeAdjacent A x)).card := by
          apply card_le_card
          intro y hy
          obtain ⟨hyN, hyP⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨hyP, (mem_filter.mp hyN).2⟩
        _ ≤ _ := by
          rw [card_filter_freeAdjacent]
          apply card_le_card
          intro j hj
          obtain ⟨hjA, hjP⟩ := mem_filter.mp hj
          exact mem_filter.mpr ⟨hjA, (mem_filter.mp hjP).2⟩
    have houtside : N.filter (fun y => y ∉ P) = (W i).filter (freeAdjacent A x) := by
      ext y
      simp only [N, W, mem_filter]
      tauto
    have hpart := card_filter_add_card_filter_not (s := N) (fun y => y ∈ P)
    rw [houtside] at hpart
    have hN : 3 ≤ N.card := (hmissing x i (memL.mp hx).1 hi).trans_eq (hmissing_eq x hx i).symm
    omega

  let occupied (i : Fin 4) := L.filter fun x => BalancedCriticalSpectrum.flip x (g i) ∈ S
  let X (i : Fin 4) (y : Q 9) := (occupied i).filter fun x => freeAdjacent A x y
  let incidence := ∑ i : Fin 4, ∑ y ∈ W i, (X i y).card
  have hcolumn (i : Fin 4) (y : Q 9) (hy : y ∈ W i) :
      (X i y).card + (6 - (H i).card) ≤ 5 := by
    have hyT : y ∈ T i := (mem_filter.mp hy).1
    obtain ⟨hfive, hoverlap⟩ :=
      card_incident_hole_le (X := X i y) hyT (fun _ hx => (mem_filter.mp hx).2) (by
        intro x hx
        obtain ⟨hxL, hi⟩ := mem_filter.mp (mem_filter.mp hx).1
        rw [hmissing_eq x hxL i]
        exact hmissing x i (memL.mp hxL).1 hi)
    rw [hA] at hfive
    rw [hTcard i] at hoverlap
    have hpos : 0 < (H i).card := by
      rw [← hTcard i]
      exact card_pos.mpr ⟨y, hyT⟩
    omega
  have hupper (i : Fin 4) :
      (∑ y ∈ W i, (X i y).card) + (6 - (H i).card) * (U i).card ≤ 5 * (U i).card := by
    rw [← hUcard i]
    calc
      _ = ∑ y ∈ W i, ((X i y).card + (6 - (H i).card)) := by
        rw [sum_add_distrib]
        simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ W i, 5 := sum_le_sum (hcolumn i)
      _ = _ := by simp [Nat.mul_comm]
  have htotal :
      incidence + (∑ i : Fin 4, (6 - (H i).card) * (U i).card) ≤
        5 * (∑ i : Fin 4, (U i).card) := by
    simpa only [incidence, sum_add_distrib, mul_sum] using
      (sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => hupper i))

  have houtside_card (x : Q 9) (hx : x ∈ L) : (outside x).card = 3 - r x := by
    have := hdegree x (memL.mp hx).1
    omega
  have hlower : (∑ x ∈ L, (3 - r x) * (3 - r x)) ≤ incidence := by
    calc
      _ = ∑ x ∈ L, ∑ i ∈ outside x, (3 - r x) := by
        apply sum_congr rfl
        intro x hx
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, houtside_card x hx]
      _ ≤ ∑ x ∈ L, ∑ i ∈ outside x, ((W i).filter (freeAdjacent A x)).card :=
        sum_le_sum (fun x hx => sum_le_sum (fun i hi => hrow x hx i (mem_filter.mp hi).2))
      _ = ∑ x ∈ L, ∑ i : Fin 4, if BalancedCriticalSpectrum.flip x (g i) ∈ S then
            ((W i).filter (freeAdjacent A x)).card else 0 := by
        apply sum_congr rfl
        intro x _
        change (∑ i ∈ univ.filter (fun i : Fin 4 => BalancedCriticalSpectrum.flip x (g i) ∈ S),
          ((W i).filter (freeAdjacent A x)).card) = _
        rw [sum_filter]
      _ = ∑ i : Fin 4, ∑ x ∈ L, if BalancedCriticalSpectrum.flip x (g i) ∈ S then
            ((W i).filter (freeAdjacent A x)).card else 0 := Finset.sum_comm
      _ = incidence := by
        apply sum_congr rfl
        intro i _
        calc
          _ = ∑ x ∈ occupied i, ((W i).filter (freeAdjacent A x)).card := by
            exact (Finset.sum_filter (s := L)
              (fun x => BalancedCriticalSpectrum.flip x (g i) ∈ S)
              (fun x => ((W i).filter (freeAdjacent A x)).card)).symm
          _ = _ := sum_card_filter_comm (occupied i) (W i) (freeAdjacent A)
  have hsquare (d : ℕ) (hd : d ≤ 3) : 9 ≤ (3 - d) * (3 - d) + 5 * d := by
    interval_cases d <;> decide
  have hlowerLinear : 9 * L.card ≤ incidence + 5 * (freeEdges S L A).card := by
    calc
      _ = ∑ x ∈ L, 9 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ L, ((3 - r x) * (3 - r x) + 5 * r x) := by
        apply sum_le_sum
        intro x hx
        apply hsquare
        have := hdegree x (memL.mp hx).1
        omega
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← hE]
        exact Nat.add_le_add_right hlower _
  have hpartition : (∑ i : Fin 4, (H i).card) =
      (∑ i : Fin 4, ((H i).card - (U i).card)) + (∑ i : Fin 4, (U i).card) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have : (U i).card ≤ (H i).card := card_filter_le _ _
    omega
  refine ⟨?_, hbalance, ?_, ?_, hcenterCap, hE.symm, ?_⟩
  · omega
  · intro x hx
    calc
      3 - r x = (outside x).card := (houtside_card x hx).symm
      _ ≤ _ := by
        apply card_le_card
        intro i hi
        have hiS := (mem_filter.mp hi).2
        have hle := (hrow x hx i hiS).trans (card_filter_le _ _)
        exact mem_filter.mpr ⟨mem_univ _, hiS, hle.trans_eq (hUcard i)⟩
  · intro i
    rw [hinP i]
    exact card_filter_le _ _
  · intro x hx
    have := hdegree x (memL.mp hx).1
    omega

open Classical in
/-- A parity bank in a five-dimensional fibre of a cubic support requires at
least twelve sevenths as many parity holes across the four adjacent fibres. -/
theorem fibre_star_incidence (S : Finset (Q 9))
    (hreg : ∀ x ∈ S, (directions S x).card = 3)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (z : Q 9) (b : Bool) :
    let A := univ.map e
    let L := (restrictToFibre S A z).filter (fun x => parity x = b)
    let H (i : Fin 4) :=
      (restrictToFibre univ A (BalancedCriticalSpectrum.flip z (g i))).filter (fun x => parity x = b ∧ x ∉ S)
    12 * L.card ≤ 7 * (∑ i : Fin 4, (H i).card) := by
  intro A L H
  have h := (fibre_star_outside_incidence S hreg e g hcover z b).1
  change 9 * L.card + _ + _ ≤ 5 * (∑ i : Fin 4, (H i).card) at h
  omega

#print axioms fibre_star_outside_incidence
#print axioms fibre_star_incidence

end Q9FibreStarIncidence
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
