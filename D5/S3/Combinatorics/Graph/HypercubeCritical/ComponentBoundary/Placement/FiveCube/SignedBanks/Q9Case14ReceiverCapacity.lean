/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9Case14ReceiverCapacity
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full distance-four shells force an adjacent receiver into a degree-constrained radius-two ball. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AnyTransverseStar
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAmbient
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBank
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The local receiver capacity in section 4 of the structural proof of Q9 case 14. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9Case14ReceiverCapacity

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip)
open BalancedCubeComponentBoundary (directions mem_directions directions_card regular_directions)
open Q9MixedOppositeBank (Q5 neighborCount)
open Q9ChosenBankTransport (transverse maskWord)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9FourteenPureAmbient (standardFreeAxes)
open private standardFreeAxes_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAmbient
open private freeAxis_cover from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AnyTransverseStar
open Q9InactiveContactFibre (restrictToFibre sameFibre)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open private projected_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
open private diff_pair flip_same_fibre five_axis_cross_distance from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private differingAxes mem_minimumDisplacements from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

private def zeroWord : Q5 := fun _ => false

/-- Hamming weight of a normalized free word. -/
def weight (u : Q5) : ℕ := hammingDist zeroWord u

private def units : Finset Q5 := univ.filter fun u => weight u = 1
private def pairs : Finset Q5 := univ.filter fun u => weight u = 2
private def shell : Finset Q5 := univ.filter fun u => weight u = 4

/-- The radius-two ball about the zero free word. -/
def radiusTwoBall : Finset Q5 := univ.filter fun u => weight u ≤ 2

private def extraTriples (j k : Fin 5) : Finset Q5 :=
  univ.filter fun u => weight u = 3 ∧ u j = true ∧ u k = true

/-- The allowed normalized words for the adjacent receiver, with the two inactive
free axes labelled `j` and `k`. -/
def receiverCandidates (j k : Fin 5) : Finset Q5 :=
  radiusTwoBall ∪ extraTriples j k

private theorem ball_shape : radiusTwoBall = insert zeroWord (units ∪ pairs) := by decide
private theorem ball_card : radiusTwoBall.card = 16 := by decide
private theorem units_card : units.card = 5 := by decide
private theorem shell_card : shell.card = 5 := by decide
private theorem zero_not_in_layers : zeroWord ∉ units ∪ pairs := by decide

private theorem unit_ball_degree :
    ∀ u ∈ units, neighborCount radiusTwoBall u = 5 := by decide

private theorem unit_unit_degree :
    ∀ u ∈ units, neighborCount units u = 0 := by decide

private theorem pair_unit_degree :
    ∀ u ∈ pairs, neighborCount units u = 2 := by decide

private theorem triples_card :
    ∀ j k : Fin 5, j ≠ k → (extraTriples j k).card = 3 := by decide

private theorem avoids_shell_iff :
    ∀ (j k : Fin 5) (u : Q5), j ≠ k →
      ((u ∉ shell ∧ flip u j ∉ shell ∧ flip u k ∉ shell) ↔
        u ∈ receiverCandidates j k) := by decide

private theorem neighborCount_mono {S T : Finset Q5} (h : S ⊆ T) (u : Q5) :
    neighborCount S u ≤ neighborCount T u :=
  card_le_card (filter_subset_filter _ h)

private theorem sum_neighborCount_comm (S T : Finset Q5) :
    (∑ u ∈ S, neighborCount T u) = ∑ v ∈ T, neighborCount S v := by
  simp only [neighborCount, Finset.card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [hammingDist_comm]

/-- At most twelve vertices of the radius-two ball can have induced maximum degree three.
Each retained unit has at least two missing neighbours. A missing pair serves at
most two retained units, and the missing centre can serve each retained unit once. -/
theorem radius_two_ball_card_le_twelve (T : Finset Q5) (hT : T ⊆ radiusTwoBall)
    (hDegree : ∀ u ∈ T, neighborCount T u ≤ 3) : T.card ≤ 12 := by
  classical
  by_contra! hLarge
  let missing := radiusTwoBall \ T
  let keptUnits := units ∩ T
  let missingUnits := units \ T
  let missingPairs := pairs \ T
  let missingCentre := {zeroWord} \ T
  have hBudget : missing.card ≤ 3 := by
    have h := card_sdiff_of_subset hT
    rw [ball_card] at h
    change missing.card = 16 - T.card at h
    omega
  have hUnitCount : missingUnits.card + keptUnits.card = 5 := by
    simpa only [units_card] using card_sdiff_add_card_inter units T
  have hPartition : missing = (missingUnits ∪ missingPairs) ∪ missingCentre := by
    ext v
    simp only [missing, missingUnits, missingPairs, missingCentre, ball_shape,
      mem_sdiff, mem_union, mem_singleton, mem_insert]
    tauto
  have hDisjoint : Disjoint missingUnits missingPairs := disjoint_left.mpr (by
    intro u hu hv
    have hOne : weight u = 1 := (mem_filter.mp (mem_sdiff.mp hu).1).2
    have hTwo : weight u = 2 := (mem_filter.mp (mem_sdiff.mp hv).1).2
    omega)
  have hCentreDisjoint : Disjoint (missingUnits ∪ missingPairs) missingCentre :=
    disjoint_left.mpr (by
      intro u hu hc
      have he : u = zeroWord := mem_singleton.mp (mem_sdiff.mp hc).1
      subst u
      exact zero_not_in_layers (mem_union.mp hu |>.elim
        (fun h => mem_union_left _ (mem_sdiff.mp h).1)
        (fun h => mem_union_right _ (mem_sdiff.mp h).1)))
  have hParts : missing.card = missingUnits.card + missingPairs.card + missingCentre.card := by
    rw [hPartition, card_union_of_disjoint hCentreDisjoint, card_union_of_disjoint hDisjoint]
  have hAtLeast (u : Q5) (hu : u ∈ keptUnits) : 2 ≤ neighborCount missing u := by
    have hAll : neighborCount radiusTwoBall u = 5 := unit_ball_degree u (mem_inter.mp hu).1
    have hFew := hDegree u (mem_inter.mp hu).2
    have he : (missing.filter fun v => hammingDist u v = 1) =
        (radiusTwoBall.filter fun v => hammingDist u v = 1) \
          (T.filter fun v => hammingDist u v = 1) := by
      ext v
      simp only [missing, mem_filter, mem_sdiff]
      tauto
    have hCount := card_sdiff_of_subset (filter_subset_filter (fun v => hammingDist u v = 1) hT)
    rw [← he] at hCount
    change neighborCount missing u = neighborCount radiusTwoBall u - neighborCount T u at hCount
    omega
  have hLower : 2 * keptUnits.card ≤ ∑ u ∈ keptUnits, neighborCount missing u := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (fun u hu => hAtLeast u hu) :
        (∑ _u ∈ keptUnits, (2 : ℕ)) ≤ ∑ u ∈ keptUnits, neighborCount missing u)
  have hUnitSum : (∑ v ∈ missingUnits, neighborCount keptUnits v) = 0 := by
    apply sum_eq_zero
    intro v hv
    have h := neighborCount_mono (inter_subset_left : keptUnits ⊆ units) v
    rw [unit_unit_degree v (mem_sdiff.mp hv).1] at h
    exact Nat.eq_zero_of_le_zero h
  have hPairSum : (∑ v ∈ missingPairs, neighborCount keptUnits v) ≤ 2 * missingPairs.card := by
    have h (v : Q5) (hv : v ∈ missingPairs) : neighborCount keptUnits v ≤ 2 :=
      (neighborCount_mono (inter_subset_left : keptUnits ⊆ units) v).trans_eq
        (pair_unit_degree v (mem_sdiff.mp hv).1)
    simpa [Nat.mul_comm] using
      (sum_le_sum h : (∑ v ∈ missingPairs, neighborCount keptUnits v) ≤ ∑ _v ∈ missingPairs, 2)
  rw [sum_neighborCount_comm, hPartition, sum_union hCentreDisjoint,
    sum_union hDisjoint, hUnitSum, zero_add] at hLower
  by_cases hz : zeroWord ∈ T
  · have he : missingCentre = ∅ := by simp [missingCentre, hz]
    rw [he, sum_empty, add_zero] at hLower
    rw [he, card_empty, add_zero] at hParts
    omega
  · have he : missingCentre = {zeroWord} := by simp [missingCentre, hz]
    have hZeroDegree : neighborCount keptUnits zeroWord ≤ keptUnits.card :=
      card_filter_le _ _
    rw [he, sum_singleton] at hLower
    rw [he, card_singleton] at hParts
    omega

/-- A translated projected receiver contained in the prescribed nineteen positions
has at most fifteen vertices when its induced free degree is at most three. -/
theorem projected_receiver_card_le_fifteen (S : Finset Q5) {j k : Fin 5} (hjk : j ≠ k)
    (hSubset : S ⊆ receiverCandidates j k)
    (hDegree : ∀ u ∈ S, neighborCount S u ≤ 3) : S.card ≤ 15 := by
  classical
  have hBall := radius_two_ball_card_le_twelve (S ∩ radiusTwoBall) inter_subset_right
    (fun u hu => (neighborCount_mono inter_subset_left u).trans (hDegree u (mem_inter.mp hu).1))
  have hExtra : (S \ radiusTwoBall).card ≤ 3 := by
    rw [← triples_card j k hjk]
    exact card_le_card fun u hu =>
      (mem_union.mp (hSubset (mem_sdiff.mp hu).1)).resolve_left (mem_sdiff.mp hu).2
  have hSplit := card_sdiff_add_card_inter S radiusTwoBall
  omega

private def project (e : Fin 5 ↪ Fin 9) (z x : Q 9) : Q5 :=
  fun j => Bool.xor (z (e j)) (x (e j))

private theorem project_inj_on_fibre (e : Fin 5 ↪ Fin 9) (z : Q 9) {w x y : Q 9}
    (hx : sameFibre (univ.map e) w x) (hy : sameFibre (univ.map e) w y)
    (he : project e z x = project e z y) : x = y := by
  funext l
  by_cases hl : l ∈ univ.map e
  · obtain ⟨j, _, rfl⟩ := mem_map.mp hl
    have h := congrFun he j
    change Bool.xor (z (e j)) (x (e j)) = Bool.xor (z (e j)) (y (e j)) at h
    cases hz : z (e j) <;> simpa [hz] using h
  · exact (hx l hl).trans (hy l hl).symm

private theorem project_weight (e : Fin 5 ↪ Fin 9) (z x : Q 9)
    (hx : sameFibre (univ.map e) z x) : weight (project e z x) = hammingDist z x := by
  classical
  have he : differingAxes z x =
      (univ.filter fun j : Fin 5 => zeroWord j ≠ project e z x j).map e := by
    ext l
    simp only [differingAxes, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hl
      by_cases hm : l ∈ univ.map e
      · obtain ⟨j, _, rfl⟩ := mem_map.mp hm
        refine ⟨j, ?_, rfl⟩
        cases hz : z (e j) <;> cases hxl : x (e j) <;> simp_all [zeroWord, project]
      · exact (hl (hx l hm).symm).elim
    · rintro ⟨j, hj, rfl⟩
      cases hz : z (e j) <;> cases hxl : x (e j) <;> simp_all [zeroWord, project]
  change _ = (differingAxes z x).card
  rw [he, card_map]
  rfl

private theorem project_flip_free (e : Fin 5 ↪ Fin 9) (z x : Q 9) (j : Fin 5) :
    project e z (flip x (e j)) = flip (project e z x) j := by
  funext k
  have hk := congrFun (projected_flip e x j) k
  change Bool.xor (z (e k)) ((flip x (e j) ∘ e) k) = _
  rw [hk]
  by_cases hkj : k = j
  · subst k
    rw [BalancedCriticalSpectrum.flip_apply_same, BalancedCriticalSpectrum.flip_apply_same]
    change Bool.xor (z (e j)) (!(x (e j))) = !(Bool.xor (z (e j)) (x (e j)))
    cases z (e j) <;> cases x (e j) <;> rfl
  · simp [BalancedCriticalSpectrum.flip, Function.comp_def, hkj, project]

private theorem project_flip_transverse (e : Fin 5 ↪ Fin 9) (z x : Q 9) {i : Fin 9}
    (hi : i ∉ univ.map e) : project e z (flip x i) = project e z x := by
  funext j
  have hji : e j ≠ i := fun h => hi (mem_map.mpr ⟨j, mem_univ _, h⟩)
  simp [project, BalancedCriticalSpectrum.flip, hji]

private theorem flip_to_adjacent_fibre (e : Fin 5 ↪ Fin 9) {z x : Q 9} {i : Fin 9}
    (hi : i ∉ univ.map e) (hx : sameFibre (univ.map e) z x) :
    sameFibre (univ.map e) (flip z i) (flip x i) := by
  intro l hl
  by_cases hli : l = i
  · subst l
    simp [BalancedCriticalSpectrum.flip, hx i hi]
  · simp [BalancedCriticalSpectrum.flip, hli, hx l hl]

private theorem project_degree_le (e : Fin 5 ↪ Fin 9) (z w : Q 9) (D : Finset (Q 9))
    (x : Q 9) (hx : sameFibre (univ.map e) w x) :
    neighborCount ((restrictToFibre D (univ.map e) w).image (project e z)) (project e z x) ≤
      (directions D x).card := by
  classical
  let S := (restrictToFibre D (univ.map e) w).image (project e z)
  change neighborCount S (project e z x) ≤ _
  have hNeighbors : (S.filter fun y => (hypercube 5).Adj (project e z x) y) =
      S.filter (fun y => hammingDist (project e z x) y = 1) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyS, hAdj⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hyS, hAdj⟩
    · intro hy
      obtain ⟨hyS, hDist⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hyS, hDist⟩
  rw [show neighborCount S (project e z x) = (directions S (project e z x)).card by
    rw [directions_card, hNeighbors]
    rfl]
  have hsub : (directions S (project e z x)).map e ⊆ directions D x := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hl
    obtain ⟨y, hy, hey⟩ := mem_image.mp ((mem_directions _ _ _).mp hj)
    obtain ⟨hyD, hyf⟩ := mem_filter.mp hy
    have hxf := flip_same_fibre (z := x) (mem_map_of_mem e (mem_univ j))
    have hsame : sameFibre (univ.map e) w (flip x (e j)) :=
      fun k hk => (hxf k hk).trans (hx k hk)
    have hEq := project_inj_on_fibre e z hyf hsame
      (hey.trans (project_flip_free e z x j).symm)
    exact (mem_directions _ _ _).mpr (hEq ▸ hyD)
  simpa only [card_map] using card_le_card hsub

open Classical in
/-- A full chosen distance-four shell in the source fibre excludes its direct
transverse image and its two inactive-axis translates from the receiver.
The receiver count includes both parities. -/
theorem adjacent_fibre_card_le_fifteen_of_full_shell {C D : Finset (Q 9)}
    (b : Bool) (z : Q 9) (e : Fin 5 ↪ Fin 9) {i : Fin 9}
    (hi : i ∉ univ.map e) {j k : Fin 5} (hjk : j ≠ k)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmj : ({i, e j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, e k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hDegree : ∀ y ∈ D, (directions D y).card ≤ 3) :
    let L := (restrictToFibre C (univ.map e) z).filter (fun x => parity x = b)
    L.card = 5 →
      (∀ x ∈ L, hammingDist z x = 4) →
      (restrictToFibre D (univ.map e) (flip z i)).card ≤ 15 := by
  intro L hLcard hLdist
  let A := univ.map e
  let B := restrictToFibre D A (flip z i)
  let S := B.image (project e z)
  have hShell : L.image (project e z) = shell := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      have hxf : sameFibre A z x := (mem_filter.mp (mem_filter.mp hx).1).2
      exact mem_filter.mpr ⟨mem_univ _, (project_weight e z x hxf).trans (hLdist x hx)⟩
    · rw [shell_card, card_image_of_injOn, hLcard]
      intro x hx y hy hxy
      exact project_inj_on_fibre e z (mem_filter.mp (mem_filter.mp hx).1).2
        (mem_filter.mp (mem_filter.mp hy).1).2 hxy
  have hSubset : S ⊆ receiverCandidates j k := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨hyD, hyf⟩ := mem_filter.mp hy
    have hDirect : project e z y ∉ shell := by
      intro h
      rw [← hShell] at h
      obtain ⟨x, hx, he⟩ := mem_image.mp h
      obtain ⟨hxC, hxf⟩ := mem_filter.mp (mem_filter.mp hx).1
      have hEq := project_inj_on_fibre e z (flip_to_adjacent_fibre e hi hxf) hyf
        ((project_flip_transverse e z x hi).trans he)
      have h := hsep x hxC y hyD
      rw [← hEq, BalancedCriticalSpectrum.flip_adj] at h
      omega
    have hTranslate (a : Fin 5)
        (hm : ({i, e a} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2) :
        flip (project e z y) a ∉ shell := by
      intro h
      rw [← hShell] at h
      obtain ⟨x, hx, he⟩ := mem_image.mp h
      obtain ⟨hxF, hxb⟩ := mem_filter.mp hx
      obtain ⟨hxC, hxf⟩ := mem_filter.mp hxF
      have ha : e a ∈ A := mem_map_of_mem e (mem_univ a)
      have hia : i ≠ e a := fun hia => hi (hia ▸ ha)
      have hxf' := flip_to_adjacent_fibre e hi hxf
      have hxf'' : sameFibre A (flip z i) (flip (flip x i) (e a)) :=
        fun l hl => (flip_same_fibre ha l hl).trans (hxf' l hl)
      have hp : project e z (flip (flip x i) (e a)) = project e z y := by
        rw [project_flip_free, project_flip_transverse e z x hi, he,
          BalancedCriticalSpectrum.flip_flip]
      have hEq := project_inj_on_fibre e z hxf'' hyf hp
      have hd := diff_pair x hia
      have hDist : hammingDist x (flip (flip x i) (e a)) = 2 := by
        change (differingAxes x (flip (flip x i) (e a))).card = 2
        rw [hd, card_pair hia]
      have hContact := mem_minimumDisplacements.mpr
        ⟨x, hxC, y, hyD, hxb, hEq ▸ hDist, hEq ▸ hd⟩
      exact hm hContact
    exact (avoids_shell_iff j k (project e z y) hjk).mp
      ⟨hDirect, hTranslate j hmj, hTranslate k hmk⟩
  have hFreeDegree : ∀ u ∈ S, neighborCount S u ≤ 3 := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨hyD, hyf⟩ := mem_filter.mp hy
    exact (project_degree_le e z (flip z i) D y hyf).trans (hDegree y hyD)
  have hS := projected_receiver_card_le_fifteen S hjk hSubset hFreeDegree
  have hCard : S.card = B.card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    exact project_inj_on_fibre e z (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy
  exact hCard ▸ hS

open Classical in
/-- In a mixed five-axis fibre with five chosen vertices of `C`, the chosen
vertex `z` of `D` is the centre of their distance-four shell. Any adjacent
`D` bank reached along a transverse axis with the two specified inactive
free-axis contacts has total capacity fifteen. -/
theorem adjacent_fibre_card_le_fifteen_of_full_mixed {C D : Finset (Q 9)}
    (b : Bool) {z : Q 9} (hz : z ∈ D) (hzb : parity z = b)
    (e : Fin 5 ↪ Fin 9) {i : Fin 9} (hi : i ∉ univ.map e)
    {j k : Fin 5} (hjk : j ≠ k)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hmj : ({i, e j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hmk : ({i, e k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hD : ((hypercube 9).induce
      (D : Set (Q 9))).IsRegularOfDegree 3)
    (hFull : ((restrictToFibre C (univ.map e) z).filter (fun x => parity x = b)).card = 5) :
    (restrictToFibre D (univ.map e) (flip z i)).card ≤ 15 := by
  refine adjacent_fibre_card_le_fifteen_of_full_shell b z e hi hjk hsep hmj hmk
    (fun y hy => (regular_directions D hD hy).le) hFull ?_
  intro x hx
  obtain ⟨hxF, hxb⟩ := mem_filter.mp hx
  obtain ⟨hxC, hxf⟩ := mem_filter.mp hxF
  rw [hammingDist_comm]
  exact five_axis_cross_distance b z (univ.map e) (by simp) hsep hinside hxC hz hxb hzb
    hxf (fun _ _ => rfl)

open Classical in
/-- Both parities of a bank in the normalized coordinates of case 14. -/
noncomputable def normalizedBank (D : Finset (Q 9)) (p : Fin 16) : Finset (Q 9) :=
  D.filter fun x => x ∘ transverse = maskWord p

private theorem restrict_eq_normalizedBank (D : Finset (Q 9)) (z : Q 9)
    (p : Fin 16) (hz : z ∘ transverse = maskWord p) :
    restrictToFibre D (univ.map (Fin.castAddEmb 4)) z = normalizedBank D p := by
  classical
  ext x
  simp only [restrictToFibre, normalizedBank, mem_filter]
  refine and_congr_right fun _ => ?_
  rw [← hz]
  constructor
  · intro h
    funext t
    exact h (transverse t) ((freeAxis_cover (transverse t)).mpr ⟨t, rfl⟩)
  · intro h l hl
    obtain ⟨t, rfl⟩ := (freeAxis_cover l).mp hl
    exact congrFun h t

open Classical in
/-- Section 4 of the structural proof, with the source banks and receivers
given by their normalized transverse masks. The two source centres can have
independent free coordinates. -/
theorem case14_receiver_banks_le_fifteen {C D : Finset (Q 9)} (b : Bool)
    (z₀ z₃ : Q 9) (hz₀ : z₀ ∈ bank D transverse b (maskWord 0))
    (hz₃ : z₃ ∈ bank D transverse b (maskWord 3))
    (hFull₀ : (bank C transverse b (maskWord 0)).card = 5)
    (hFull₃ : (bank C transverse b (maskWord 3)).card = 5)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ standardFreeAxes)
    (hinactive : ∀ t ∈ ({1, 3} : Finset (Fin 4)),
      ({0, transverse t} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({1, transverse t} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3) :
    (normalizedBank D 2).card ≤ 15 ∧
      (normalizedBank D 8).card ≤ 15 ∧
      (normalizedBank D 11).card ≤ 15 := by
  rw [standardFreeAxes_eq] at hinside
  have hReceiver (z : Q 9) (p q : Fin 16) (t : Fin 4)
      (hz : z ∈ bank D transverse b (maskWord p))
      (hFull : (bank C transverse b (maskWord p)).card = 5)
      (ht : t ∈ ({1, 3} : Finset (Fin 4)))
      (hAdj : flip (maskWord p) t = maskWord q) : (normalizedBank D q).card ≤ 15 := by
    obtain ⟨hzD, hb, hzP⟩ := mem_bank.mp hz
    have hNext : flip z (transverse t) ∘ transverse = maskWord q := by
      rw [projected_flip, hzP, hAdj]
    have hChosen :
        ((restrictToFibre C (univ.map (Fin.castAddEmb 4)) z).filter
          (fun x => parity x = b)) = bank C transverse b (maskWord p) := by
      rw [restrict_eq_normalizedBank C z p hzP]
      ext x
      simp only [normalizedBank, mem_filter, mem_bank]
      tauto
    have hm₀ : ({transverse t, 0} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 := by
      rw [pair_comm]
      exact (hinactive t ht).1
    have hm₁ : ({transverse t, 1} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 := by
      rw [pair_comm]
      exact (hinactive t ht).2
    rw [← restrict_eq_normalizedBank D _ q hNext]
    exact adjacent_fibre_card_le_fifteen_of_full_mixed b hzD hb (Fin.castAddEmb 4)
      ((freeAxis_cover (transverse t)).mpr ⟨t, rfl⟩)
      (j := 0) (k := 1) (by decide) hsep hinside hm₀ hm₁ hD (by simpa only [hChosen] using hFull)
  exact ⟨hReceiver z₀ 0 2 1 hz₀ hFull₀ (by simp) (by decide),
    hReceiver z₀ 0 8 3 hz₀ hFull₀ (by simp) (by decide),
    hReceiver z₃ 3 11 3 hz₃ hFull₃ (by simp) (by decide)⟩

#print axioms radius_two_ball_card_le_twelve
#print axioms projected_receiver_card_le_fifteen
#print axioms adjacent_fibre_card_le_fifteen_of_full_shell
#print axioms adjacent_fibre_card_le_fifteen_of_full_mixed
#print axioms case14_receiver_banks_le_fifteen

end Q9Case14ReceiverCapacity
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
