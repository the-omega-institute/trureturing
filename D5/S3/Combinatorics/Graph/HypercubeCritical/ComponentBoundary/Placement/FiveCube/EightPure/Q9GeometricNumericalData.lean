/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/Q9GeometricNumericalData
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Seven-pure cubic contact configurations satisfy the transverse integer profile. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedFibreDeficits
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SevenPureNumericalProfile
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9CompanionOrderBound
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

/-!
The transverse counts use the four-bit mask order and distinguish the two colours.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9GeometricNumericalBridge

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q directionEdges direction_edge_count)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (freeEdges restrictToFibre)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9FibreTransverseDegree (parityBank)
open Q9TransverseEdgeProfile
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9SevenPureNumericalProfile
open Q9PureFibreEdgeCapacity (adjacent_fibre_five_point_capacity)
open Q9ExposedFibreEdgeCapacity (adjacent_fibre_exposed_edge_capacity)
open private decode_flip relabel relabel_flip relabel_zero star_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private projected_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
open private mixed_five_axis_fibre_shape five_axis_cross_distance
  freeEdges_le_of_five_near_antipodes from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private regular_parity_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9BoundaryGram
open private paritySide from
  D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeLowerBound
open private balanced_union from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram
open private joint_le_thirty_of_interior from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

private def component (C D : Finset (Q 9)) (c : Bool) : Finset (Q 9) :=
  if c then D else C

noncomputable def counts (C D : Finset (Q 9)) (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9) : Counts where
  chosen c p := (bank (component C D c) g b (cubeMask p)).card
  opposite c p := (bank (component C D c) g (!b) (cubeMask p)).card
  free c p := (freeEdges (component C D c) (bank (component C D c) g b (cubeMask p))
    (univ.map e)).card
  transverse c p i := transverseEdgeCount (component C D c) g b (cubeMask p) i
  direction c := directionEdges (component C D c) 0

/-- The geometric pure set in the hypothesis of the seven-pure implication. -/
noncomputable def pureWords (C D : Finset (Q 9)) (b : Bool) (g : Fin 4 ↪ Fin 9) :
    Finset (Q 4) := by
  classical
  exact univ.filter (fun p => ((bank C g b p).Nonempty ∧ bank D g b p = ∅) ∨
    (bank C g b p = ∅ ∧ (bank D g b p).Nonempty))

noncomputable def pureMasks (C D : Finset (Q 9)) (b : Bool) (g : Fin 4 ↪ Fin 9)
    (c : Bool) : Finset Mask := by
  classical
  exact univ.filter (fun p => (bank (component C D c) g b (cubeMask p)).Nonempty ∧
    bank (component C D (!c)) g b (cubeMask p) = ∅)

private theorem maskFlip_flip (p : Mask) (i : Fin 4) :
    maskFlip (maskFlip p i) i = p := by
  apply cubeMask.injective
  rw [decode_flip, decode_flip, BalancedCriticalSpectrum.flip_flip]

private theorem sum_bank_card (S : Finset (Q 9)) (g : Fin 4 ↪ Fin 9) (t : Bool) :
    (∑ p : Mask, (bank S g t (cubeMask p)).card) =
      (S.filter fun x => parity x = t).card := by
  classical
  rw [Equiv.sum_comp cubeMask (fun q => (bank S g t q).card)]
  exact (card_eq_sum_card_fiberwise (f := fun x : Q 9 => x ∘ g)
    (s := S.filter fun x => parity x = t) (t := (univ : Finset (Q 4)))
    (fun _ _ => mem_univ _)).symm

open Classical in
/-- Each parity contributes exactly half the vertices, hence three times the axis count. -/
private theorem sum_bank_eq_three_direction (S : Finset (Q 9)) (g : Fin 4 ↪ Fin 9)
    (t : Bool) (hS : BalancedCriticalSpectrum.IsBalanced S)
    (hr : ((hypercube 9).induce (S : Set (Q 9))).IsRegularOfDegree 3) :
    (∑ p : Mask, (bank S g t (cubeMask p)).card) = 3 * directionEdges S 0 := by
  classical
  rw [sum_bank_card]
  have hpar : (paritySide S t).card = (S.filter fun x => parity x = t).card := by
    refine card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨x.property, (mem_filter.mp hx).2⟩
    · intro x _ y _ he
      exact Subtype.ext he
    · intro x hx
      obtain ⟨hxS, hxT⟩ := mem_filter.mp hx
      let y : (S : Set (Q 9)) := ⟨x, hxS⟩
      have hy : y ∈ paritySide S t := mem_filter.mpr ⟨mem_univ y, hxT⟩
      exact ⟨y, hy, rfl⟩
  have h := regular_parity_card S t (by decide : 0 < 3) hr
  rw [hpar] at h
  have hd := direction_edge_count (d := 3) S hr hS (0 : Fin 9)
  omega

/-- Sum the chosen degree equations and subtract the four transverse axis totals. -/
private theorem sum_free_eq_five_direction (K : Counts) (c : Bool)
    (hchosen : (∑ p : Mask, K.chosen c p) = 3 * K.direction c)
    (haxes : ∀ i, (∑ p : Mask, K.transverse c p i) = K.direction c)
    (hdeg : ∀ p, K.free c p + (∑ i : Fin 4, K.transverse c p i) =
      3 * K.chosen c p) :
    (∑ p : Mask, K.free c p) = 5 * K.direction c := by
  have h := sum_congr rfl (fun p (_ : p ∈ (univ : Finset Mask)) => hdeg p)
  rw [sum_add_distrib, sum_comm (s := (univ : Finset Mask)) (t := (univ : Finset (Fin 4))),
    ← mul_sum, hchosen] at h
  simp_rw [haxes] at h
  -- The constant sum has four terms.
  simp only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at h
  omega

/-- A missing chosen bank forces the other bank to use only incoming transverse edges.
Each allowed direction can supply at most one edge per vertex in the other bank. -/
private theorem absent_opposite_of_degree (K : Counts) (c : Bool) (p : Mask)
    (hzero : K.chosen c p = 0)
    (hchosen : K.free c p + (∑ i : Fin 4, K.transverse c p i) = 3 * K.chosen c p)
    (hopp : K.free c p + (∑ i : Fin 4, K.transverse c (maskFlip p i) i) =
      3 * K.opposite c p)
    (hsource : ∀ q i, K.transverse c q i ≤ K.chosen c q)
    (htarget : ∀ q i, K.transverse c q i ≤ K.opposite c (maskFlip q i))
    (R : Finset (Fin 4)) (hR : R.card ≤ 2)
    (hout : ∀ i ∉ R, K.chosen c (maskFlip p i) = 0) :
    K.opposite c p = 0 := by
  have hf : K.free c p = 0 := by omega
  have hle (i : Fin 4) : K.transverse c (maskFlip p i) i ≤ K.opposite c p := by
    simpa only [maskFlip_flip] using htarget (maskFlip p i) i
  have hs : (∑ i : Fin 4, K.transverse c (maskFlip p i) i) =
      ∑ i ∈ R, K.transverse c (maskFlip p i) i := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have h := hsource (maskFlip p i) i
    rw [hout i hi] at h
    omega
  have hbound : (∑ i ∈ R, K.transverse c (maskFlip p i) i) ≤
      2 * K.opposite c p := calc
    _ ≤ ∑ _i ∈ R, K.opposite c p := sum_le_sum (fun i _ => hle i)
    _ = R.card * K.opposite c p := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hR
  omega

/-- Layout facts used to route an assignment to an orbit table. -/
structure SevenPureLayout (pure : Bool → Finset Mask) : Prop where
  disjoint : Disjoint (pure false) (pure true)
  pure_card : (pure false).card + (pure true).card = 7
  mixed_card : (mixed pure).card = 9
  bichromatic : ∀ c, (pure c).Nonempty
  no_opposite_edge : ∀ c, ∀ p ∈ pure c, ∀ i, maskFlip p i ∉ pure (!c)
  fully_exposed : ∀ c, ∀ p ∈ pure c, exposed pure p
  singleton_colour : (pure false).card = 1 ∨ (pure true).card = 1

/-- Explicit variable caps and cross-colour matching rows in the Python probe. -/
structure ProbeBounds (K : Counts) : Prop where
  variable_caps : ∀ c p, K.chosen c p ≤ 16 ∧ K.opposite c p ≤ 16 ∧ K.free c p ≤ 48
  direction_upper : ∀ c, K.direction c ≤ 32
  edge_upper : ∀ c p i, K.transverse c p i ≤ 16
  edge_other_source : ∀ c p i, K.transverse c p i + K.chosen (!c) p ≤ 16
  edge_other_target : ∀ c p i, K.transverse c p i + K.opposite (!c) (maskFlip p i) ≤ 16

/-- The joint cap needs the extra eight-point bound when a mixed bank totals six. -/
private theorem midpoint_joint_of_rows {K : Counts} {pure : Bool → Finset Mask}
    (hzero : ∀ c, ∀ p ∈ pure c, K.chosen (!c) p = 0)
    (htotal : ∀ p, K.total p ≤ 17)
    (hmixed : ∀ p ∈ mixed pure, K.joint p ≤ 21 ∧ K.totalChosen p ≤ 6 ∧
      K.chosen false p ≤ 5 ∧ K.chosen true p ≤ 5 ∧
      (1 < K.chosen false p → K.chosen true p ≤ 2) ∧
      (1 < K.chosen true p → K.chosen false p ≤ 2))
    (hexposed : ∀ c, ∀ p ∈ pure c, exposed pure p → K.joint p ≤ 29 ∧ K.chosen c p ≤ 14)
    (hlarge : ∀ c p, K.largeExposure pure c p → K.chosen c p ≤ 8)
    {p q r : Mask} (hp : p ∈ pure false) (hq : q ∈ pure true) (hr : r ∈ mixed pure)
    {i j : Fin 4} (hi : maskFlip r i = p) (hj : maskFlip r j = q)
    (hcap : K.chosen false p + K.chosen true q + K.totalOpposite r ≤ 32) :
    K.joint p + K.joint r + K.joint q ≤ 76 := by
  have hi' : maskFlip p i = r := by rw [← hi, maskFlip_flip]
  have hj' : maskFlip q j = r := by rw [← hj, maskFlip_flip]
  have hpJ := (hexposed false p hp ⟨i, hi'.symm ▸ hr⟩).1
  have hqJ := (hexposed true q hq ⟨j, hj'.symm ▸ hr⟩).1
  have hpC : K.totalChosen p = K.chosen false p := by
    have h : K.chosen true p = 0 := hzero false p hp
    simp only [Counts.totalChosen, h, Nat.add_zero]
  have hqC : K.totalChosen q = K.chosen true q := by
    have h : K.chosen false q = 0 := hzero true q hq
    simp only [Counts.totalChosen, h, Nat.zero_add]
  have ⟨hrJ, hrC, ha, hb, hab, hba⟩ := hmixed r hr
  have hbranch : K.totalChosen r ≤ 5 ∨ K.chosen false p ≤ 8 ∨ K.chosen true q ≤ 8 := by
    by_cases hs : K.totalChosen r ≤ 5
    · exact Or.inl hs
    have hsum : K.chosen false r + K.chosen true r = 6 := by
      unfold Counts.totalChosen at hs hrC
      omega
    have hf : K.chosen false r = 5 ∨ K.chosen true r = 5 := by
      by_contra! h
      have := hab (by omega)
      omega
    rcases hf with hf | hf
    · exact Or.inr (Or.inr (hlarge true q ⟨hq, j, by simpa only [hj', Bool.not_true] using And.intro hr hf⟩))
    · exact Or.inr (Or.inl (hlarge false p ⟨hp, i, by simpa only [hi', Bool.not_false] using And.intro hr hf⟩))
  simp only [Counts.joint, hpC, hqC] at hpJ hqJ ⊢
  have hr' : 2 * K.totalChosen r + K.totalOpposite r ≤ 21 := by
    unfold Counts.joint Counts.total at hrJ
    omega
  have h := opposite_midpoint_joint_occupancy (htotal p) (htotal q) hpJ hqJ hr' hcap hbranch
  have hrt : K.total r = K.totalChosen r + K.totalOpposite r := rfl
  rw [hrt]
  omega

private theorem mem_pureMasks {C D : Finset (Q 9)} {b : Bool} {g : Fin 4 ↪ Fin 9}
    {c : Bool} {p : Mask} :
    p ∈ pureMasks C D b g c ↔
      (bank (component C D c) g b (cubeMask p)).Nonempty ∧
        bank (component C D (!c)) g b (cubeMask p) = ∅ := by
  classical
  simp only [pureMasks, mem_filter, mem_univ, true_and]

private theorem pure_union_iff {C D : Finset (Q 9)} {b : Bool} {g : Fin 4 ↪ Fin 9}
    (p : Mask) :
    p ∈ pureMasks C D b g false ∪ pureMasks C D b g true ↔ cubeMask p ∈ pureWords C D b g := by
  rw [mem_union, mem_pureMasks, mem_pureMasks]
  classical
  simp only [pureWords, mem_filter, mem_univ, true_and, component, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, if_false, if_true, and_comm]

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9GeometricNumericalBridge
