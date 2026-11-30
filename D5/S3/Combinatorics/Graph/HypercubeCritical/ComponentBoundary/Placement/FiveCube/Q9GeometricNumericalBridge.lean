/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9GeometricNumericalBridge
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

set_option maxHeartbeats 6500000 in
open Classical in
private theorem seven_pure_geometry {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hc : BalancedCriticalSpectrum.IsBalanced C) (hd : BalancedCriticalSpectrum.IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : C.card + D.card = 258) (hseven : (pureWords C D b g).card = 7) :
    let K := counts C D b e g
    let pure := pureMasks C D b g
    SevenPureLayout pure ∧
      (∀ p ∈ mixed pure, (bank C g b (cubeMask p)).Nonempty ∧
        (bank D g b (cubeMask p)).Nonempty) ∧
      (∀ c d p q, K.largeExposure pure c p → K.largeExposure pure d q → p = q) := by
  classical
  let K := counts C D b e g
  let pure := pureMasks C D b g
  let P := pureWords C D b g
  let B (S : Finset (Q 9)) (p : Q 4) := bank S g b p
  let M : Finset (Q 4) := univ.filter (fun p => (B C p).Nonempty ∧ (B D p).Nonempty)
  let L := P.filter (fun p => ∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M ∧
    (((B C p).Nonempty ∧ (B D (BalancedCriticalSpectrum.flip p i)).card = 5) ∨
      ((B D p).Nonempty ∧ (B C (BalancedCriticalSpectrum.flip p i)).card = 5)))
  let A := univ.map e
  have hgeom := Q9MixedFibreDeficits.triangle_complement_mixed_fibre_deficits b e g
    hcover hsep hinside hj hk hjk hmissing hc hd hrC hrD hsize
  obtain ⟨hM9, hL1, _, hOppEdge, hnotMonoC, hMinority, hNoInterior⟩ :=
    hgeom.2.2.2 hseven
  change M.card = 9 at hM9
  change L.card ≤ 1 at hL1
  have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) :
      2 ≤ hammingDist x y := hammingDist_comm x y ▸ hsep y hy x hx
  have hinside' : ∀ T ∈ minimumDisplacements D C b 2, ¬ T ⊆ A := by
    simpa only [← minimumDisplacements_swap_two C D b] using hinside
  have hmissing' : ∀ i ∉ A,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 := by
    simpa only [← minimumDisplacements_swap_two C D b] using hmissing
  have hSwap : pureWords D C b g = P := by
    apply Finset.ext
    intro p
    change p ∈ pureWords D C b g ↔ p ∈ pureWords C D b g
    simp only [pureWords, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨hD,hC⟩ | ⟨hD,hC⟩)
      · exact Or.inr ⟨hC,hD⟩
      · exact Or.inl ⟨hC,hD⟩
    · rintro (⟨hC,hD⟩ | ⟨hC,hD⟩)
      · exact Or.inr ⟨hD,hC⟩
      · exact Or.inl ⟨hD,hC⟩
  have hseven' : (pureWords D C b g).card = 7 := (congrArg Finset.card hSwap).trans hseven
  have hgeom' := Q9MixedFibreDeficits.triangle_complement_mixed_fibre_deficits b e g
    hcover hsep' hinside' hj hk hjk hmissing' hd hc hrD hrC (by omega)
  obtain ⟨_, _, _, _, hnotMonoDswap, _, _⟩ := hgeom'.2.2.2 hseven'
  have hnotMonoD : ¬ ∀ p ∈ P, B C p = ∅ := by
    intro hall
    exact hnotMonoDswap (fun p hp => hall p (hSwap ▸ hp))

  have hPm (p : Q 4) : p ∈ P ↔
      ((B C p).Nonempty ∧ B D p = ∅) ∨ (B C p = ∅ ∧ (B D p).Nonempty) := by
    simp only [P, pureWords, mem_filter, mem_univ, true_and, B]
  have hMm (p : Q 4) : p ∈ M ↔ (B C p).Nonempty ∧ (B D p).Nonempty := by simp [M]
  have hpmDis : Disjoint P M := disjoint_left.mpr fun p hp hm => by
    obtain ⟨hCm, hDm⟩ := (hMm p).mp hm
    rcases (hPm p).mp hp with h | h
    · exact hDm.ne_empty h.2
    · exact hCm.ne_empty h.1
  have hspace : P ∪ M = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hpmDis, show P.card = 7 from hseven, hM9]
    decide
  have hpureMem (c : Bool) (p : Mask) : p ∈ pure c ↔
      (B (component C D c) (cubeMask p)).Nonempty ∧
        B (component C D (!c)) (cubeMask p) = ∅ := mem_pureMasks
  have hpureUnion (p : Mask) : p ∈ pure false ∪ pure true ↔ cubeMask p ∈ P :=
    pure_union_iff p
  have hmixedMem (p : Mask) : p ∈ mixed pure ↔ cubeMask p ∈ M := by
    have hu : cubeMask p ∈ P ∪ M := hspace ▸ mem_univ _
    simp only [mixed, mem_sdiff, mem_univ, true_and, hpureUnion]
    exact ⟨(mem_union.mp hu).resolve_left, fun hm hp => disjoint_left.mp hpmDis hp hm⟩
  have hpureMap : (pure false ∪ pure true).map cubeMask.toEmbedding = P := by
    ext q
    obtain ⟨p, rfl⟩ := cubeMask.surjective q
    exact ⟨fun h => by
      obtain ⟨r, hr, he⟩ := mem_map.mp h
      exact (hpureUnion p).mp (cubeMask.injective he ▸ hr),
      fun h => mem_map.mpr ⟨p, (hpureUnion p).mpr h, rfl⟩⟩
  have hcolorsDis : Disjoint (pure false) (pure true) := disjoint_left.mpr fun p hp hq =>
    ((hpureMem false p).mp hp).1.ne_empty ((hpureMem true p).mp hq).2
  have hcolorsCard : (pure false).card + (pure true).card = 7 := by
    rw [← card_union_of_disjoint hcolorsDis, ← card_map cubeMask.toEmbedding, hpureMap]
    exact hseven
  have hmixedCard : (mixed pure).card = 9 := by
    unfold mixed
    rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hcolorsDis, hcolorsCard]
    decide
  have hclasses (c : Bool) : (P.filter (fun p => (B (component C D c) p).Nonempty)) =
      (pure c).map cubeMask.toEmbedding := by
    ext q
    obtain ⟨p, rfl⟩ := cubeMask.surjective q
    have he : cubeMask p ∈ (pure c).map cubeMask.toEmbedding ↔ p ∈ pure c := by
      constructor
      · intro h
        obtain ⟨r, hr, he⟩ := mem_map.mp h
        exact cubeMask.injective he ▸ hr
      · intro h
        exact mem_map.mpr ⟨p, h, rfl⟩
    rw [he, mem_filter, hPm, hpureMem]
    cases c <;> simp only [component, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      if_true, if_false] <;>
      constructor <;> intro h
    · exact ⟨h.2, (h.1.resolve_right (fun ha => h.2.ne_empty ha.1)).2⟩
    · exact ⟨Or.inl h, h.1⟩
    · exact ⟨h.2, (h.1.resolve_left (fun ha => h.2.ne_empty ha.2)).1⟩
    · exact ⟨Or.inr ⟨h.2, h.1⟩, h.1⟩
  have hboth (c : Bool) : (pure c).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hz
    have he := hclasses c
    rw [hz, map_empty] at he
    have hall (p : Q 4) (hp : p ∈ P) : B (component C D c) p = ∅ := by
      by_contra hne
      have h : p ∈ P.filter (fun q => (B (component C D c) q).Nonempty) :=
        mem_filter.mpr ⟨hp, nonempty_iff_ne_empty.mpr hne⟩
      rw [he] at h
      exact notMem_empty _ h
    cases c
    · exact hnotMonoD hall
    · exact hnotMonoC hall
  have hedge (c : Bool) (p : Mask) (hp : p ∈ pure c) (i : Fin 4) :
      maskFlip p i ∉ pure (!c) := by
    intro hq
    have hp' := (hpureMem c p).mp hp
    have hq' := (hpureMem (!c) (maskFlip p i)).mp hq
    have hPp : cubeMask p ∈ P := (hpureUnion p).mp (by
      cases c
      · exact mem_union_left _ hp
      · exact mem_union_right _ hp)
    have hPq : BalancedCriticalSpectrum.flip (cubeMask p) i ∈ P := by
      rw [← decode_flip]
      exact (hpureUnion _).mp (by
        cases c
        · exact mem_union_right _ hq
        · exact mem_union_left _ hq)
    rw [decode_flip] at hq'
    cases c
    · exact hOppEdge (cubeMask p) i hPp hPq hp'.1 hq'.1
    · exact hOppEdge (BalancedCriticalSpectrum.flip (cubeMask p) i) i hPq
        (by rw [BalancedCriticalSpectrum.flip_flip]; exact hPp) hq'.1
        (by rw [BalancedCriticalSpectrum.flip_flip]; exact hp'.1)
  have hexposedWords (p : Mask) : exposed pure p ↔ ∃ i : Fin 4, BalancedCriticalSpectrum.flip (cubeMask p) i ∈ M := by
    simp only [exposed, hmixedMem, decode_flip]
  have hfully (c : Bool) (p : Mask) (hp : p ∈ pure c) : exposed pure p := by
    have hcp : ∃ p ∈ P, (B C p).Nonempty := by
      obtain ⟨q, hq⟩ := hboth false
      exact ⟨cubeMask q, (hpureUnion q).mp (mem_union_left _ hq), ((hpureMem false q).mp hq).1⟩
    have hdp : ∃ p ∈ P, (B D p).Nonempty := by
      obtain ⟨q, hq⟩ := hboth true
      exact ⟨cubeMask q, (hpureUnion q).mp (mem_union_right _ hq), ((hpureMem true q).mp hq).1⟩
    have hpP : cubeMask p ∈ P := (hpureUnion p).mp (by
      cases c
      · exact mem_union_left _ hp
      · exact mem_union_right _ hp)
    apply (hexposedWords p).mpr
    by_contra! hn
    apply hNoInterior hcp hdp (cubeMask p) hpP
    intro i
    have h := mem_union.mp (hspace ▸ mem_univ (BalancedCriticalSpectrum.flip (cubeMask p) i))
    exact h.resolve_right (hn i)
  have hminor (he : ∀ c, ∀ p ∈ pure c, exposed pure p) :
      (pure false).card = 1 ∨ (pure true).card = 1 := by
    have hw (q : Q 4) (hq : q ∈ P) : ∃ i : Fin 4, BalancedCriticalSpectrum.flip q i ∈ M := by
      obtain ⟨p, rfl⟩ := cubeMask.surjective q
      rcases mem_union.mp ((hpureUnion p).mpr hq) with h | h
      · exact (hexposedWords p).mp (he false p h)
      · exact (hexposedWords p).mp (he true p h)
    have hs := hMinority hw
    change (P.filter (fun p => (B (component C D false) p).Nonempty)).card ≤ 1 ∨
      (P.filter (fun p => (B (component C D true) p).Nonempty)).card ≤ 1 at hs
    rw [hclasses, hclasses, card_map, card_map] at hs
    have h0 := card_pos.mpr (hboth false)
    have h1 := card_pos.mpr (hboth true)
    rcases hs with hs | hs
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

  have hlargeMem (c : Bool) (p : Mask) (hp : K.largeExposure pure c p) : cubeMask p ∈ L := by
    obtain ⟨hp, i, hi, h5⟩ := hp
    have hPp : cubeMask p ∈ P := (hpureUnion p).mp (by
      cases c
      · exact mem_union_left _ hp
      · exact mem_union_right _ hp)
    have hm := (hmixedMem _).mp hi
    have hpos' := ((hpureMem c p).mp hp).1
    rw [decode_flip] at hm
    refine mem_filter.mpr ⟨hPp, i, hm, ?_⟩
    cases c
    · exact Or.inl ⟨hpos', by simpa only [K, counts, Bool.not_false, component, if_true,
        decode_flip, B] using h5⟩
    · exact Or.inr ⟨hpos', by simpa only [K, counts, Bool.not_true, component, Bool.false_eq_true,
        if_false, decode_flip, B] using h5⟩
  have hone (c d : Bool) (p q : Mask)
      (hp : K.largeExposure pure c p) (hq : K.largeExposure pure d q) : p = q := by
    apply cubeMask.injective
    by_contra hne
    have htwo := one_lt_card_iff.mpr ⟨_, _, hlargeMem c p hp, hlargeMem d q hq, hne⟩
    omega
  exact ⟨⟨hcolorsDis, hcolorsCard, hmixedCard, hboth, hedge, hfully, hminor hfully⟩,
    fun p hp => (hMm _).mp ((hmixedMem p).mp hp), hone⟩

set_option maxHeartbeats 6500000 in
open Classical in
private theorem of_geometry {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hc : BalancedCriticalSpectrum.IsBalanced C) (hd : BalancedCriticalSpectrum.IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : C.card + D.card = 258)
    (requireUniqueExposure : Bool)
    (hboth : ∀ c, (pureMasks C D b g c).Nonempty)
    (hmixed : ∀ p ∈ mixed (pureMasks C D b g),
      (bank C g b (cubeMask p)).Nonempty ∧ (bank D g b (cubeMask p)).Nonempty)
    (hedge : ∀ c, ∀ p ∈ pureMasks C D b g c, ∀ i,
      maskFlip p i ∉ pureMasks C D b g (!c))
    (hEightInterior : ∀ c, ∀ p ∈ pureMasks C D b g c,
      ¬ exposed (pureMasks C D b g) p → (pureWords C D b g).card = 8)
    (hone : if requireUniqueExposure then
      ∀ c d p q, (counts C D b e g).largeExposure (pureMasks C D b g) c p →
        (counts C D b e g).largeExposure (pureMasks C D b g) d q → p = q
      else True) :
    Admissible (counts C D b e g) (pureMasks C D b g) requireUniqueExposure ∧
      ProbeBounds (counts C D b e g) := by
  classical
  let K := counts C D b e g
  let pure := pureMasks C D b g
  let B (S : Finset (Q 9)) (p : Q 4) := bank S g b p
  let A := univ.map e
  let U := C ∪ D
  have hdegC (x : Q 9) (hx : x ∈ C) := regular_directions C hrC hx
  have hdegD (x : Q 9) (hx : x ∈ D) := regular_directions D hrD hx
  have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) :
      2 ≤ hammingDist x y := hammingDist_comm x y ▸ hsep y hy x hx
  have hinside' : ∀ T ∈ minimumDisplacements D C b 2, ¬ T ⊆ A := by
    simpa only [← minimumDisplacements_swap_two C D b] using hinside
  have hmissing' : ∀ i ∉ A,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 := by
    simpa only [← minimumDisplacements_swap_two C D b] using hmissing
  have hpureMem (c : Bool) (p : Mask) : p ∈ pure c ↔
      (B (component C D c) (cubeMask p)).Nonempty ∧
        B (component C D (!c)) (cubeMask p) = ∅ := mem_pureMasks
  have hpureUnion (p : Mask) :
      p ∈ pure false ∪ pure true ↔ cubeMask p ∈ pureWords C D b g :=
    pure_union_iff p
  have hmixed_of_not_pure (p : Mask) (hp : cubeMask p ∉ pureWords C D b g) :
      p ∈ mixed pure :=
    mem_sdiff.mpr ⟨mem_univ _, fun h => hp ((hpureUnion p).mp h)⟩
  have hsepFlip (x : Q 9) (i : Fin 9) (hx : x ∈ C) : BalancedCriticalSpectrum.flip x i ∉ D := by
    intro hy
    have h := hsep x hx _ hy
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hsepFlip' (x : Q 9) (i : Fin 9) (hx : x ∈ D) : BalancedCriticalSpectrum.flip x i ∉ C := by
    intro hy
    have h := hsep' x hx _ hy
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hCD : Disjoint C D := disjoint_left.mpr fun x hx hy => by
    have h := hsep x hx x hy
    simp at h
  have hbalU : BalancedCriticalSpectrum.IsBalanced U := balanced_union hCD (fun x hx y hy hadj => by
    change hammingDist x y = 1 at hadj
    have h := hsep x hx y hy
    omega) hc hd
  have hdegreeU (x : Q 9) (hx : x ∈ U) : (directions U x).card = 3 := by
    rcases mem_union.mp hx with hxC | hxD
    · have he : directions U x = directions C x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_left (hsepFlip x i hxC)
      rw [he, hdegC x hxC]
    · have he : directions U x = directions D x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_right (hsepFlip' x i hxD)
      rw [he, hdegD x hxD]
  have hdegU (x : Q 9) (hx : x ∈ U) : (directions U x).card ≤ 3 := (hdegreeU x hx).le
  have hbankU (p : Q 4) (t : Bool) :
      (bank U g t p).card = (bank C g t p).card + (bank D g t p).card := by
    have he : bank U g t p = bank C g t p ∪ bank D g t p := by
      ext x
      simp only [mem_union, mem_bank, U]
      constructor
      · rintro ⟨hx | hx, hb, hp⟩
        · exact Or.inl ⟨hx, hb, hp⟩
        · exact Or.inr ⟨hx, hb, hp⟩
      · rintro (⟨hx, hb, hp⟩ | ⟨hx, hb, hp⟩)
        · exact ⟨Or.inl hx, hb, hp⟩
        · exact ⟨Or.inr hx, hb, hp⟩
    rw [he, card_union_of_disjoint]
    exact disjoint_left.mpr fun x hx hy => disjoint_left.mp hCD
      (mem_bank.mp hx).1 (mem_bank.mp hy).1
  have hexists (p : Q 4) : ∃ z : Q 9, z ∘ g = p :=
    g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
  choose lift hlift using hexists
  have hrepr (S : Finset (Q 9)) (t : Bool) (p : Q 4) :
      bank S g t p = parityBank S A (lift p) t :=
    bank_eq_parityBank S g e hcover t p (hlift p)
  have hflipRepr (S : Finset (Q 9)) (t : Bool) (z : Q 9) (p : Q 4)
      (hz : z ∘ g = p) (i : Fin 4) :
      bank S g t (BalancedCriticalSpectrum.flip p i) = parityBank S A (BalancedCriticalSpectrum.flip z (g i)) t :=
    bank_eq_parityBank S g e hcover t _ ((projected_flip g z i).trans
      (congrArg (fun v : Q 4 => BalancedCriticalSpectrum.flip v i) hz))
  have hUChosen (p : Mask) : (bank U g b (cubeMask p)).card = K.totalChosen p :=
    hbankU (cubeMask p) b
  have hUOpp (p : Mask) : (bank U g (!b) (cubeMask p)).card = K.totalOpposite p :=
    hbankU (cubeMask p) (!b)
  have hsides (p : Mask) :
      (parityBank U A (lift (cubeMask p)) b).card = K.totalChosen p ∧
      (parityBank U A (lift (cubeMask p)) (!b)).card = K.totalOpposite p := by
    rw [← hrepr, ← hrepr]
    exact ⟨hUChosen p, hUOpp p⟩
  have h17 (p : Mask) : K.total p ≤ 17 := by
    have h := _root_.FiveCubeBalancedFibreCapacity.parity_banks_card_add_le_seventeen
      U A (by simp [A]) (lift (cubeMask p)) b hbalU hdegU
    rw [(hsides p).1, (hsides p).2] at h
    exact h
  have hfull (p : Mask) : (restrictToFibre U A (lift (cubeMask p))).card = K.total p := by
    have he : ((restrictToFibre U A (lift (cubeMask p))).filter (fun x => ¬ parity x = b)) =
        parityBank U A (lift (cubeMask p)) (!b) := by
      ext x
      simp only [parityBank, mem_filter]
      cases b <;> cases hx : parity x <;> simp [hx]
    have h := card_filter_add_card_filter_not
      (s := restrictToFibre U A (lift (cubeMask p))) (fun x => parity x = b)
    rw [he] at h
    change (parityBank U A (lift (cubeMask p)) b).card +
        (parityBank U A (lift (cubeMask p)) (!b)).card = _ at h
    rw [(hsides p).1, (hsides p).2] at h
    exact h.symm
  have hambient16 (t : Bool) (p : Q 4) : (bank univ g t p).card = 16 := by
    rw [hrepr]
    exact five_axis_parity_fibre_card e (lift p) t
  have hbank16 (t : Bool) (p : Q 4) : (bank U g t p).card ≤ 16 := by
    have hsub : bank U g t p ⊆ bank univ g t p := by
      intro x hx
      exact mem_bank.mpr ⟨mem_univ _, (mem_bank.mp hx).2⟩
    exact (card_le_card hsub).trans (hambient16 t p).le

  have hsizeAxes (c : Bool) (i : Fin 9) :
      6 * directionEdges (component C D c) i = (component C D c).card := by
    cases c
    · exact direction_edge_count (d := 3) C hrC hc i
    · exact direction_edge_count (d := 3) D hrD hd i
  have hU : U.card = 258 := by
    change (C ∪ D).card = 258
    rw [card_union_of_disjoint hCD, hsize]
  have hsubcubic (x : (U : Set (Q 9))) :
      ((hypercube 9).induce (U : Set (Q 9))).degree x ≤ 3 := by
    have h := hdegU x.val x.property
    rw [BalancedCubeComponentBoundary.directions_card] at h
    have he : U.filter (fun y => (hypercube 9).Adj x.val y) =
        (hypercube 9).neighborFinset x.val ∩ U := by
      ext y
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [he, SupportedEigenSaturation.selected_neighbor_card x.property] at h
    exact h
  have hclosed {S T : Finset (Q 9)} (hST : U = S ∪ T)
      (hn : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y) :
      ∀ x ∈ S, ∀ y ∈ U, (hypercube 9).Adj x y → y ∈ S := by
    intro x hx y hy hadj
    rw [hST] at hy
    apply (mem_union.mp hy).resolve_right
    intro hyT
    have hh := hn x hx y hyT
    change hammingDist x y = 1 at hadj
    omega
  have hne (c : Bool) : (component C D c).Nonempty := by
    obtain ⟨p, hp⟩ := hboth c
    obtain ⟨x, hx⟩ := ((hpureMem c p).mp hp).1
    exact ⟨x, (mem_bank.mp hx).1⟩
  have hC66 := companion_order_ge_sixty_six hU hsubcubic (hne false) hrC hc
    subset_union_left (hclosed rfl hsep)
  have hD66 := companion_order_ge_sixty_six hU hsubcubic (hne true) hrD hd
    subset_union_right (hclosed (union_comm C D) hsep')
  change 66 ≤ C.card at hC66
  change 66 ≤ D.card at hD66
  have hdlo (c : Bool) : 11 ≤ K.direction c := by
    have h := hsizeAxes c 0
    cases c
    · change 6 * directionEdges C 0 = C.card at h
      change 11 ≤ directionEdges C 0
      omega
    · change 6 * directionEdges D 0 = D.card at h
      change 11 ≤ directionEdges D 0
      omega
  have h43 : K.direction false + K.direction true = 43 := by
    change directionEdges C 0 + directionEdges D 0 = 43
    have hC := hsizeAxes false 0
    have hD := hsizeAxes true 0
    change 6 * directionEdges C 0 = C.card at hC
    change 6 * directionEdges D 0 = D.card at hD
    omega
  have hplain (t c : Bool) :
      (∑ p : Mask, (bank (component C D c) g t (cubeMask p)).card) = 3 * K.direction c := by
    cases c
    · exact sum_bank_eq_three_direction C g t hc hrC
    · exact sum_bank_eq_three_direction D g t hd hrD
  have haxes (c : Bool) (i : Fin 4) :
      (∑ p : Mask, K.transverse c p i) = K.direction c := by
    change (∑ p : Mask, transverseEdgeCount (component C D c) g b (cubeMask p) i) = _
    rw [Equiv.sum_comp cubeMask (fun p => transverseEdgeCount (component C D c) g b p i),
      sum_transverseEdgeCount_eq_directionEdges]
    change directionEdges (component C D c) (g i) = directionEdges (component C D c) 0
    have h0 := hsizeAxes c 0
    have hi := hsizeAxes c (g i)
    omega
  have hdegree (c : Bool) (x : Q 9) (hx : x ∈ component C D c) :
      (directions (component C D c) x).card = 3 := by
    cases c
    · exact hdegC x hx
    · exact hdegD x hx
  have hchosenDeg (c : Bool) (p : Mask) :
      K.free c p + (∑ i : Fin 4, K.transverse c p i) = 3 * K.chosen c p := by
    exact (Nat.add_comm _ _).trans (sum_transverseEdgeCount_add_freeEdges
      (component C D c) (hdegree c) g e hcover b (cubeMask p))
  have hoppDeg (c : Bool) (p : Mask) :
      K.free c p + (∑ i : Fin 4, K.transverse c (maskFlip p i) i) = 3 * K.opposite c p := by
    have h := cubic_bank_incidence_balance (component C D c) (hdegree c)
      g e hcover b (cubeMask p)
    simp_rw [← decode_flip] at h
    change (∑ i : Fin 4, K.transverse c p i) + 3 * K.opposite c p =
      (∑ i : Fin 4, K.transverse c (maskFlip p i) i) + 3 * K.chosen c p at h
    have h' := hchosenDeg c p
    omega
  have hsource (c : Bool) (p : Mask) (i : Fin 4) :
      K.transverse c p i ≤ K.chosen c p :=
    transverseEdgeCount_le_source (component C D c) g b (cubeMask p) i
  have htarget (c : Bool) (p : Mask) (i : Fin 4) :
      K.transverse c p i ≤ K.opposite c (maskFlip p i) := by
    simpa only [K, counts, decode_flip] using
      transverseEdgeCount_le_target (component C D c) g b (cubeMask p) i
  have hoverlap (c : Bool) (p : Mask) (i : Fin 4) :
      K.chosen c p + K.opposite c (maskFlip p i) ≤ 16 + K.transverse c p i := by
    let S := component C D c
    let q := cubeMask p
    let X := bank S g b q
    let Y := bank S g (!b) (BalancedCriticalSpectrum.flip q i)
    let f (x : Q 9) := BalancedCriticalSpectrum.flip x (g i)
    have hf : Function.Involutive f := fun x => BalancedCriticalSpectrum.flip_flip x (g i)
    have hX : X ⊆ bank univ g b q := fun _ hx =>
      mem_bank.mpr ⟨mem_univ _, (mem_bank.mp hx).2⟩
    have hY : Y.image f ⊆ bank univ g b q := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have hy' : y ∈ bank univ g (!b) (BalancedCriticalSpectrum.flip q i) :=
        mem_bank.mpr ⟨mem_univ _, (mem_bank.mp hy).2⟩
      simpa only [f, Bool.not_not, BalancedCriticalSpectrum.flip_flip] using
        (flip_mem_bank (i := i) hy' (mem_univ _))
    have hinter : (X ∩ Y.image f).card = transverseEdgeCount S g b q i := by
      rw [transverseEdgeCount_eq_card_filter]
      apply congrArg Finset.card
      ext x
      simp only [mem_inter, mem_filter]
      refine and_congr_right fun hx => ?_
      constructor
      · intro himage
        obtain ⟨y, hy, he⟩ := mem_image.mp himage
        rw [← he]
        change f (f y) ∈ S
        rw [hf y]
        exact (mem_bank.mp hy).1
      · intro hfx
        exact mem_image.mpr ⟨f x, flip_mem_bank (i := i) hx hfx, hf x⟩
    have hYcard : (Y.image f).card = Y.card := card_image_of_injective _ hf.injective
    have hunion : (X ∪ Y.image f).card ≤ 16 :=
      (card_le_card (union_subset hX hY)).trans (hambient16 b q).le
    change X.card + (bank S g (!b) (cubeMask (maskFlip p i))).card ≤
      16 + transverseEdgeCount S g b q i
    rw [decode_flip]
    change X.card + Y.card ≤ 16 + transverseEdgeCount S g b q i
    calc
      _ = (X ∪ Y.image f).card + (X ∩ Y.image f).card := by
        rw [card_union_add_card_inter, hYcard]
      _ ≤ _ := by simpa only [hinter] using Nat.add_le_add_right hunion (X ∩ Y.image f).card
  have hzero (c : Bool) (p : Mask) (hp : p ∈ pure c) : K.chosen (!c) p = 0 :=
    card_eq_zero.mpr ((hpureMem c p).mp hp).2
  have hpos (c : Bool) (p : Mask) (hp : p ∈ pure c) : 0 < K.chosen c p :=
    card_pos.mpr ((hpureMem c p).mp hp).1
  have hmPos (c : Bool) (p : Mask) (hp : p ∈ mixed pure) : 0 < K.chosen c p := by
    have h := hmixed p hp
    cases c
    · exact card_pos.mpr h.1
    · exact card_pos.mpr h.2
  have hpChosen (c : Bool) (p : Mask) (hp : p ∈ pure c) : K.totalChosen p = K.chosen c p := by
    cases c
    · have h : K.chosen true p = 0 := hzero false p hp
      simp only [Counts.totalChosen, h, Nat.add_zero]
    · have h : K.chosen false p = 0 := hzero true p hp
      simp only [Counts.totalChosen, h, Nat.zero_add]
  have hmCap (p : Mask) (hp : p ∈ mixed pure) :
      K.joint p ≤ 21 ∧ K.totalChosen p ≤ 6 ∧
      K.chosen false p ≤ 5 ∧ K.chosen true p ≤ 5 ∧
      (1 < K.chosen false p → K.chosen true p ≤ 2) ∧
      (1 < K.chosen true p → K.chosen false p ≤ 2) := by
    have hC : (parityBank C A (lift (cubeMask p)) b).Nonempty := by
      rw [← hrepr]
      exact (hmixed p hp).1
    have hD : (parityBank D A (lift (cubeMask p)) b).Nonempty := by
      rw [← hrepr]
      exact (hmixed p hp).2
    have hshape := mixed_five_axis_fibre_shape b (lift (cubeMask p)) e hsep hinside hC hD
    change (parityBank C A (lift (cubeMask p)) b).card ≤ 5 ∧
      (parityBank D A (lift (cubeMask p)) b).card ≤ 5 ∧
      ((parityBank C A (lift (cubeMask p)) b).card +
        (parityBank D A (lift (cubeMask p)) b).card ≤ 6) ∧
      (1 < (parityBank C A (lift (cubeMask p)) b).card →
        (parityBank D A (lift (cubeMask p)) b).card ≤ 2) ∧
      (1 < (parityBank D A (lift (cubeMask p)) b).card →
        (parityBank C A (lift (cubeMask p)) b).card ≤ 2) at hshape
    rw [← hrepr, ← hrepr] at hshape
    obtain ⟨ha, hb, hs, hab, hba⟩ := hshape
    have hs' : K.totalChosen p ≤ 6 := hs
    refine ⟨?_, hs', ha, hb, hab, hba⟩
    have ht := Q9MixedFibreOccupancy.mixed_five_axis_fibre_occupancy b
      (lift (cubeMask p)) e hsep hinside hc hd hdegC hdegD hC hD
    change ((parityBank C A (lift (cubeMask p)) b).card +
        (parityBank D A (lift (cubeMask p)) b).card = 6 →
      (restrictToFibre U A (lift (cubeMask p))).card ≤ 15) ∧
      ((parityBank C A (lift (cubeMask p)) b).card +
        (parityBank D A (lift (cubeMask p)) b).card = 5 →
      (restrictToFibre U A (lift (cubeMask p))).card ≤ 16) at ht
    rw [← hrepr, ← hrepr, hfull] at ht
    change (K.totalChosen p = 6 → K.total p ≤ 15) ∧
      (K.totalChosen p = 5 → K.total p ≤ 16) at ht
    have htop := h17 p
    change K.totalChosen p + K.total p ≤ 21
    by_cases h6 : K.totalChosen p = 6
    · have := ht.1 h6
      omega
    by_cases h5 : K.totalChosen p = 5
    · have := ht.2 h5
      omega
    omega

  have hfreeFiveBank {S T : Finset (Q 9)} (p : Mask)
      (hTS : ∀ x ∈ T, ∀ y ∈ S, 2 ≤ hammingDist x y)
      (hmask : ∀ W ∈ minimumDisplacements T S b 2, ¬ W ⊆ A)
      (hbal : BalancedCriticalSpectrum.IsBalanced S)
      (hdeg : ∀ y ∈ S, (directions S y).card ≤ 3)
      (ht : (B T (cubeMask p)).Nonempty) (h5 : (B S (cubeMask p)).card = 5) :
      (freeEdges S (B S (cubeMask p)) A).card ≤ 12 := by
    let z := lift (cubeMask p)
    have hTrepr : B T (cubeMask p) = parityBank T A z b := hrepr T b (cubeMask p)
    have hSrepr : B S (cubeMask p) = parityBank S A z b := hrepr S b (cubeMask p)
    obtain ⟨x, hx⟩ : (parityBank T A z b).Nonempty := hTrepr ▸ ht
    obtain ⟨hxT, hxF, hxb⟩ := mem_parityBank.mp hx
    rw [hSrepr] at h5 ⊢
    have hA : A.card = 5 := by simp [A]
    refine freeEdges_le_of_five_near_antipodes A hA x z hxF h5
      (fun _ hy => (mem_parityBank.mp hy).1) ?_ hdeg hbal
    intro y hy
    obtain ⟨hyS, hyF, hyb⟩ := mem_parityBank.mp hy
    exact ⟨hyF, five_axis_cross_distance b z A hA hTS hmask hxT hyS hxb hyb hxF hyF⟩
  have hmixedFiveFree (c : Bool) (p : Mask) (hp : p ∈ mixed pure)
      (h5 : K.chosen c p = 5) : K.free c p ≤ 12 := by
    have hm := hmixed p hp
    cases c
    · exact hfreeFiveBank p hsep' hinside' hc (fun y hy => (hdegC y hy).le) hm.2 h5
    · exact hfreeFiveBank p hsep hinside hd (fun y hy => (hdegD y hy).le) hm.1 h5

  have hboundaryBank {S T : Finset (Q 9)} (p : Mask) (i : Fin 4)
      (hST : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y)
      (hbal : BalancedCriticalSpectrum.IsBalanced T)
      (hdeg : ∀ x ∈ T, (directions T x).card ≤ 3)
      (hmj : ({g i, j} : Finset (Fin 9)) ∉ minimumDisplacements S T b 2)
      (hmk : ({g i, k} : Finset (Fin 9)) ∉ minimumDisplacements S T b 2)
      (hs : (B S (cubeMask (maskFlip p i))).Nonempty) :
      (freeEdges T (B T (cubeMask p)) A).card + 6 ≤
        5 * (16 - (B T (cubeMask p)).card) := by
    obtain ⟨x, hx⟩ := hs
    obtain ⟨hxS, hxb, hxp⟩ := mem_bank.mp hx
    have hproj : BalancedCriticalSpectrum.flip x (g i) ∘ g = cubeMask p := by
      rw [projected_flip, hxp, decode_flip, BalancedCriticalSpectrum.flip_flip]
    have h := adjacent_fibre_exposed_edge_capacity b hxS hxb hST e
      ((hcover _).mpr ⟨i, rfl⟩) hj hk hjk hmj hmk hbal hdeg
    have he := bank_eq_parityBank T g e hcover b (cubeMask p) hproj
    rcases h with ⟨hholes, hbound, _⟩
    rw [hholes] at hbound
    change (freeEdges T (parityBank T A (BalancedCriticalSpectrum.flip x (g i)) b) A).card + 6 ≤
      5 * (16 - (parityBank T A (BalancedCriticalSpectrum.flip x (g i)) b).card) at hbound
    rw [← he] at hbound
    exact hbound
  have hfreeUnion (p : Mask) (c : Bool) (hp : p ∈ pure c) :
      freeEdges U (bank U g b (cubeMask p)) A =
        freeEdges (component C D c) (B (component C D c) (cubeMask p)) A := by
    have hz := ((hpureMem c p).mp hp).2
    cases c
    · have hbank : bank U g b (cubeMask p) = B C (cubeMask p) := by
        ext x
        simp only [mem_bank, U, B, mem_union]
        constructor
        · rintro ⟨hx | hx, hb, hp⟩
          · exact ⟨hx, hb, hp⟩
          · have hm : x ∈ B D (cubeMask p) := mem_bank.mpr ⟨hx, hb, hp⟩
            change B D (cubeMask p) = ∅ at hz
            rw [hz] at hm
            exact (notMem_empty _ hm).elim
        · rintro ⟨hx, hb, hp⟩
          exact ⟨Or.inl hx, hb, hp⟩
      rw [hbank]
      ext v
      simp only [freeEdges, product_eq_sprod, mem_filter, mem_product, mem_union, U]
      exact and_congr_right fun hv => or_iff_left (hsepFlip v.1 v.2 (mem_bank.mp hv.1).1)
    · have hbank : bank U g b (cubeMask p) = B D (cubeMask p) := by
        ext x
        simp only [mem_bank, U, B, mem_union]
        constructor
        · rintro ⟨hx | hx, hb, hp⟩
          · have hm : x ∈ B C (cubeMask p) := mem_bank.mpr ⟨hx, hb, hp⟩
            change B C (cubeMask p) = ∅ at hz
            rw [hz] at hm
            exact (notMem_empty _ hm).elim
          · exact ⟨hx, hb, hp⟩
        · rintro ⟨hx, hb, hp⟩
          exact ⟨Or.inr hx, hb, hp⟩
      rw [hbank]
      ext v
      simp only [freeEdges, product_eq_sprod, mem_filter, mem_product, mem_union, U]
      exact and_congr_right fun hv => or_iff_right (hsepFlip' v.1 v.2 (mem_bank.mp hv.1).1)
  have hExposed (c : Bool) (p : Mask) (hp : p ∈ pure c) (he : exposed pure p) :
      K.joint p ≤ 29 ∧ K.chosen c p ≤ 14 := by
    obtain ⟨i, hi⟩ := he
    have hm := hmixed _ hi
    have hout : g i ∉ A := (hcover _).mpr ⟨i, rfl⟩
    have hbound : K.free c p + 6 ≤ 5 * (16 - K.chosen c p) := by
      cases c
      · exact hboundaryBank p i hsep' hc (fun x hx => (hdegC x hx).le)
          (hmissing' _ hout).1 (hmissing' _ hout).2 hm.2
      · exact hboundaryBank p i hsep hd (fun x hx => (hdegD x hx).le)
          (hmissing _ hout).1 (hmissing _ hout).2 hm.1
    have h14 : K.chosen c p ≤ 14 := by omega
    refine ⟨?_, h14⟩
    change K.totalChosen p + K.total p ≤ 29
    rw [hpChosen c p hp]
    have htop := h17 p
    have hfreeEq :
        (freeEdges U (parityBank U A (lift (cubeMask p)) b) A).card = K.free c p := by
      rw [← hrepr, hfreeUnion p c hp] <;> rfl
    by_cases hsat : K.total p = 17
    · have hsatBanks : (parityBank U A (lift (cubeMask p)) b).card +
          (parityBank U A (lift (cubeMask p)) (!b)).card = 17 := by
        rw [(hsides p).1, (hsides p).2]
        exact hsat
      have hs := Q9SaturatedPureFibre.chosen_card_le_of_total_seventeen
        U b (lift (cubeMask p)) e hdegU hsatBanks
      change _ ∧ ((freeEdges U (parityBank U A (lift (cubeMask p)) b) A).card + 6 ≤
        5 * (16 - (parityBank U A (lift (cubeMask p)) b).card) → _) at hs
      rw [hfreeEq, (hsides p).1, hpChosen c p hp] at hs
      have := hs.2 hbound
      omega
    by_cases h14' : K.chosen c p = 14
    · have hs := Q9SaturatedPureFibre.three_mul_opposite_card_le_of_chosen_fourteen
        U b (lift (cubeMask p)) e ((hsides p).1.trans ((hpChosen c p hp).trans h14'))
      change 3 * (parityBank U A (lift (cubeMask p)) (!b)).card ≤
        (freeEdges U (parityBank U A (lift (cubeMask p)) b) A).card at hs
      rw [hfreeEq, (hsides p).2] at hs
      have ht : K.total p = K.totalChosen p + K.totalOpposite p := rfl
      rw [hpChosen c p hp] at ht
      omega
    omega
  have hJointWord (p : Mask) :
      2 * (bank U g b (cubeMask p)).card + (bank U g (!b) (cubeMask p)).card = K.joint p := by
    rw [hUChosen, hUOpp, Counts.joint, Counts.total]
    omega
  have hSum (t : Bool) : (∑ q : Q 4, (bank U g t q).card) = 129 := by
    rw [← Equiv.sum_comp cubeMask (fun q : Q 4 => (bank U g t q).card)]
    simp only [hbankU, sum_add_distrib]
    have hC : (∑ p : Mask, (bank C g t (cubeMask p)).card) = 3 * K.direction false :=
      hplain t false
    have hD : (∑ p : Mask, (bank D g t (cubeMask p)).card) = 3 * K.direction true :=
      hplain t true
    rw [hC, hD]
    omega
  have hTotal : (∑ q : Q 4, (2 * (bank U g b q).card + (bank U g (!b) q).card)) = 387 := by
    simp only [sum_add_distrib, ← mul_sum, hSum]
    decide
  have hMixedJ (q : Q 4) (hq : q ∉ pureWords C D b g) :
      2 * (bank U g b q).card + (bank U g (!b) q).card ≤ 21 := by
    obtain ⟨p, rfl⟩ := cubeMask.surjective q
    rw [hJointWord]
    exact (hmCap p (hmixed_of_not_pure p hq)).1
  have hInteriorCap (c : Bool) (p : Mask) (hp : p ∈ pure c) (he : ¬ exposed pure p) :
      K.joint p ≤ 30 := by
    have hp' : cubeMask p ∈ pureWords C D b g := (hpureUnion p).mp (by
      cases c
      · exact mem_union_left _ hp
      · exact mem_union_right _ hp)
    have hI : cubeMask p ∈ Q9EightPureOppositeEdges.interiors (pureWords C D b g) := by
      refine mem_filter.mpr ⟨hp', fun i => ?_⟩
      rw [← decode_flip]
      by_contra hi
      exact he ⟨i, hmixed_of_not_pure _ hi⟩
    rw [← hJointWord p]
    exact joint_le_thirty_of_interior U g e b hcover hbalU hdegreeU (pureWords C D b g)
      (hEightInterior c p hp he) (cubeMask p) hI hTotal hMixedJ

  have hlargeBank {S T : Finset (Q 9)} (p : Mask) (i : Fin 4)
      (hST : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y)
      (hmask : ∀ W ∈ minimumDisplacements S T b 2, ¬ W ⊆ A)
      (hbal : BalancedCriticalSpectrum.IsBalanced T)
      (hdeg : ∀ x ∈ T, (directions T x).card ≤ 3)
      (hmj : ({g i, j} : Finset (Fin 9)) ∉ minimumDisplacements S T b 2)
      (hmk : ({g i, k} : Finset (Fin 9)) ∉ minimumDisplacements S T b 2)
      (hs : (B S (cubeMask (maskFlip p i))).card = 5)
      (ht : (B T (cubeMask (maskFlip p i))).Nonempty) :
      (B T (cubeMask p)).card ≤ 8 := by
    let q := cubeMask (maskFlip p i)
    have hq : BalancedCriticalSpectrum.flip q i = cubeMask p := by simp only [q, decode_flip, BalancedCriticalSpectrum.flip_flip]
    have h := adjacent_fibre_five_point_capacity b (lift q) e
      ((hcover _).mpr ⟨i, rfl⟩) hj hk hjk hmj hmk hST hmask hbal hdeg
    have he := hflipRepr T b (lift q) q (hlift q) i
    rw [hq] at he
    have hT : (parityBank T A (lift q) b).Nonempty := (hrepr T b q) ▸ ht
    have hS : (parityBank S A (lift q) b).card = 5 := (hrepr S b q) ▸ hs
    have hbound := (h hT hS).1
    change (parityBank T A (BalancedCriticalSpectrum.flip (lift q) (g i)) b).card ≤ 8 at hbound
    rwa [← he] at hbound
  have hlarge (c : Bool) (p : Mask) (hp : K.largeExposure pure c p) :
      K.chosen c p ≤ 8 := by
    obtain ⟨_, i, hi, h5⟩ := hp
    have hm := hmixed _ hi
    have hout : g i ∉ A := (hcover _).mpr ⟨i, rfl⟩
    cases c
    · exact hlargeBank p i hsep' hinside' hc (fun x hx => (hdegC x hx).le)
        (hmissing' _ hout).1 (hmissing' _ hout).2 h5 hm.1
    · exact hlargeBank p i hsep hinside hd (fun x hx => (hdegD x hx).le)
        (hmissing _ hout).1 (hmissing _ hout).2 h5 hm.2
  have habsent (c : Bool) (p : Mask) (hp : p ∈ pure c)
      (hR : ((univ : Finset (Fin 4)).filter (fun i => maskFlip p i ∈ mixed pure)).card ≤ 2) :
      K.opposite (!c) p = 0 := by
    let R := (univ : Finset (Fin 4)).filter (fun i => maskFlip p i ∈ mixed pure)
    apply absent_opposite_of_degree K (!c) p (hzero c p hp) (hchosenDeg (!c) p)
      (hoppDeg (!c) p) (hsource (!c)) (htarget (!c)) R hR
    intro i hi
    have hn : maskFlip p i ∉ mixed pure := fun hm => hi (mem_filter.mpr ⟨mem_univ _, hm⟩)
    have hq : maskFlip p i ∈ pure false ∪ pure true := by
      by_contra h
      exact hn (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    have hnot := hedge c p hp i
    cases c
    · exact hzero false _ ((mem_union.mp hq).resolve_right hnot)
    · exact hzero true _ ((mem_union.mp hq).resolve_left hnot)
  have hmid (p : Mask) (hp : p ∈ pure false) (q : Mask) (hq : q ∈ pure true)
      (r : Mask) (hr : r ∈ mixed pure)
      (hi : ∃ i : Fin 4, maskFlip r i = p) (hj' : ∃ i : Fin 4, maskFlip r i = q) :
      K.chosen false p + K.chosen true q + K.totalOpposite r ≤ 32 ∧
        K.joint p + K.joint r + K.joint q ≤ 76 := by
    obtain ⟨i, hi⟩ := hi
    obtain ⟨l, hl⟩ := hj'
    have h := opposite_midpoint_bank_capacity e b (lift (cubeMask r)) (g i) (g l) hsep
    change (parityBank C A (BalancedCriticalSpectrum.flip (lift (cubeMask r)) (g i)) b).card +
      (parityBank D A (BalancedCriticalSpectrum.flip (lift (cubeMask r)) (g l)) b).card +
        (parityBank U A (lift (cubeMask r)) (!b)).card ≤ 32 at h
    rw [← hflipRepr C b (lift (cubeMask r)) (cubeMask r) (hlift (cubeMask r)) i,
      ← hflipRepr D b (lift (cubeMask r)) (cubeMask r) (hlift (cubeMask r)) l,
      ← decode_flip, ← decode_flip, hi, hl, (hsides r).2] at h
    change K.chosen false p + K.chosen true q + K.totalOpposite r ≤ 32 at h
    exact ⟨h, midpoint_joint_of_rows hzero h17 hmCap hExposed hlarge hp hq hr hi hl h⟩

  have hsumChosen16 (c : Bool) (p : Mask) : K.chosen c p + K.chosen (!c) p ≤ 16 := by
    have h := hbank16 b (cubeMask p)
    rw [hUChosen] at h
    cases c
    · exact h
    · exact (Nat.add_comm _ _).trans_le h
  have hsumOpp16 (c : Bool) (p : Mask) : K.opposite c p + K.opposite (!c) p ≤ 16 := by
    have h := hbank16 (!b) (cubeMask p)
    rw [hUOpp] at h
    cases c
    · exact h
    · exact (Nat.add_comm _ _).trans_le h
  refine ⟨?_, ?_⟩
  · exact {
      direction_lower := hdlo
      direction_sum := h43
      chosen_sum := hplain b
      opposite_sum := hplain (!b)
      free_sum := fun c => sum_free_eq_five_direction K c (hplain b c) (haxes c) (hchosenDeg c)
      transverse_sum := haxes
      chosen_degree := hchosenDeg
      opposite_degree := hoppDeg
      edge_source := hsource
      edge_target := htarget
      edge_overlap := hoverlap
      pure_empty := hzero
      pure_positive := hpos
      mixed_positive := hmPos
      total_cap := h17
      mixed_cap := hmCap
      mixed_five_free := hmixedFiveFree
      exposed_pure := hExposed
      interior_pure := hInteriorCap
      large_pure := hlarge
      one_large := hone
      absent_opposite := habsent
      midpoint_cap := hmid }
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c p
      have hC := hsumChosen16 c p
      have hO := hsumOpp16 c p
      have hf := hchosenDeg c p
      have hc' : K.chosen c p ≤ 16 := by omega
      have ho' : K.opposite c p ≤ 16 := by omega
      exact ⟨hc', ho', by change K.free c p ≤ 48; omega⟩
    · intro c
      have h0 := hdlo false
      have h1 := hdlo true
      cases c
      · change K.direction false ≤ 32
        omega
      · change K.direction true ≤ 32
        omega
    · intro c p i
      have h := hsumChosen16 c p
      have h' := hsource c p i
      change K.transverse c p i ≤ 16
      omega
    · intro c p i
      exact (Nat.add_le_add_right (hsource c p i) _).trans (hsumChosen16 c p)
    · intro c p i
      exact (Nat.add_le_add_right (htarget c p i) _).trans (hsumOpp16 c (maskFlip p i))

open Classical in
/-- Instantiate the numerical profile directly from the seven-pure contact configuration. -/
theorem of_seven_pure {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hc : BalancedCriticalSpectrum.IsBalanced C) (hd : BalancedCriticalSpectrum.IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : C.card + D.card = 258) (hseven : (pureWords C D b g).card = 7) :
    Admissible (counts C D b e g) (pureMasks C D b g) ∧
      SevenPureLayout (pureMasks C D b g) ∧ ProbeBounds (counts C D b e g) := by
  obtain ⟨hL, hmixed, hone⟩ :=
    seven_pure_geometry b e g hcover hsep hinside hj hk hjk hmissing hc hd hrC hrD hsize hseven
  obtain ⟨h, hb⟩ :=
    of_geometry b e g hcover hsep hinside hj hk hjk hmissing hc hd hrC hrD hsize
      true hL.bichromatic hmixed hL.no_opposite_edge
      (fun c p hp he => (he (hL.fully_exposed c p hp)).elim) hone
  exact ⟨h, hL, hb⟩

open Classical in
/-- Instantiate the common numerical rows for a fully occupied disconnected eight-pure layout. -/
theorem of_disconnected_eight_pure {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hc : BalancedCriticalSpectrum.IsBalanced C) (hd : BalancedCriticalSpectrum.IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : C.card + D.card = 258)
    (height : (pureWords C D b g).card = 8)
    (hboth : ∀ c, (pureMasks C D b g c).Nonempty)
    (hmixed : ∀ p ∈ mixed (pureMasks C D b g),
      (bank C g b (cubeMask p)).Nonempty ∧ (bank D g b (cubeMask p)).Nonempty)
    (hedge : ∀ c, ∀ p ∈ pureMasks C D b g c, ∀ i,
      maskFlip p i ∉ pureMasks C D b g (!c)) :
    Admissible (counts C D b e g) (pureMasks C D b g) false ∧
      ProbeBounds (counts C D b e g) :=
  of_geometry b e g hcover hsep hinside hj hk hjk hmissing hc hd hrC hrD hsize
    false hboth hmixed hedge (fun _ _ _ _ => height) True.intro

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9GeometricNumericalBridge
