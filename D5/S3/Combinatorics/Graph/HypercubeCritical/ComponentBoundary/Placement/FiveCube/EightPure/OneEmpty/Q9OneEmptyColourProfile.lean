/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyColourProfile
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyUnionCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionProfile
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureRows

/-! Keep the two colours in the transverse profile and share the geometric bounds. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyColourProfile

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced directionEdges direction_edge_count)
open BalancedCubeComponentBoundary (directions regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9EmptyBankFlow (mixed)
open Q9OneEmptyUnionProfile (Profile profile)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9TransverseEdgeProfile
open Q9InactiveContactFibre (freeEdges)
open Q9UniqueEdgeSupplies (cubic_fibre_totals)
open Q9DisconnectedEightPureRows
open Q9GeometricNumericalBridge (counts pureMasks)
open private component from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9GeometricNumericalData
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private sum_bank mixed_opposite_budget from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightMonochromaticPure
open private parity_filter_card free_penalty_of_opposite_neighbour
  joint_le_twenty_nine_of_free_penalty from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private mixed_five_axis_fibre_shape from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre

open private mem_parityBank freeEdges_card_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

structure ColourProfile where
  side : Bool → Profile
  direction : Bool → ℕ

def ColourProfile.union (K : ColourProfile) : Profile where
  chosen p := (K.side false).chosen p + (K.side true).chosen p
  opposite p := (K.side false).opposite p + (K.side true).opposite p
  free p := (K.side false).free p + (K.side true).free p
  edge p i := (K.side false).edge p i + (K.side true).edge p i

def exposed (P : Bool → Finset Mask) (E : Finset Mask) (c : Bool) (p : Mask) : Prop :=
  p ∈ P c ∧ ∃ i, maskFlip p i ∈ mixed (P false ∪ P true) E ∨ maskFlip p i ∈ P (!c)

structure Admissible (K : ColourProfile) (P : Bool → Finset Mask) (E : Finset Mask) : Prop where
  union_profile : Q9OneEmptyUnionProfile.Admissible K.union (P false ∪ P true) E
  direction_lower : ∀ c, 11 ≤ K.direction c
  direction_sum : K.direction false + K.direction true = 43
  chosen_total : ∀ c, (∑ p, (K.side c).chosen p) = 3 * K.direction c
  opposite_total : ∀ c, (∑ p, (K.side c).opposite p) = 3 * K.direction c
  free_total : ∀ c, (∑ p, (K.side c).free p) = 5 * K.direction c
  direction_total : ∀ c i, (∑ p, (K.side c).edge p i) = K.direction c
  chosen_degree : ∀ c p, (K.side c).free p + (∑ i, (K.side c).edge p i) =
    3 * (K.side c).chosen p
  opposite_degree : ∀ c p, (K.side c).free p + (∑ i, (K.side c).edge (maskFlip p i) i) =
    3 * (K.side c).opposite p
  edge_source : ∀ c p i, (K.side c).edge p i ≤ (K.side c).chosen p
  edge_target : ∀ c p i, (K.side c).edge p i ≤ (K.side c).opposite (maskFlip p i)
  chosen_zero_pure : ∀ c p, p ∈ P (!c) → (K.side c).chosen p = 0
  chosen_zero_empty : ∀ c p, p ∈ E → (K.side c).chosen p = 0
  mixed_bounds : ∀ c p, p ∈ mixed (P false ∪ P true) E →
    1 ≤ (K.side c).chosen p ∧ (K.side c).chosen p ≤ 5
  mixed_foreign : ∀ c p, p ∈ mixed (P false ∪ P true) E →
    (K.side (!c)).opposite p ≤ 9
  mixed_budget : ∀ c p, p ∈ mixed (P false ∪ P true) E →
    2 * (K.side c).chosen p + (K.side (!c)).opposite p ≤ 13
  mixed_skew : ∀ c p, p ∈ mixed (P false ∪ P true) E →
    2 * (K.side c).chosen p + (K.side (!c)).chosen p ≤ 11
  mixed_free : ∀ p, p ∈ mixed (P false ∪ P true) E → K.union.free p ≤ 15
  exposed_free : ∀ c p, exposed P E c p → 5 * (K.side c).chosen p + (K.side c).free p ≤ 74
  exposed_foreign : ∀ c p, exposed P E c p →
    2 * (K.side c).chosen p + (K.side c).opposite p + 2 * (K.side (!c)).opposite p ≤ 29
  free_chosen : ∀ p, 5 * K.union.chosen p + K.union.free p ≤ 81
  free_opposite : ∀ p, 5 * K.union.opposite p + K.union.free p ≤ 81
  cross_chosen : ∀ c p i, (K.side c).chosen p + (K.side (!c)).chosen (maskFlip p i) ≤ 16
  cross_opposite : ∀ c p i, (K.side c).chosen p + (K.side (!c)).opposite (maskFlip p i) ≤ 16

def ColourProfile.reindex (K : ColourProfile) (π : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4)) :
    ColourProfile where
  side c := (K.side c).reindex π σ
  direction := K.direction

def ColourProfile.swap (K : ColourProfile) : ColourProfile where
  side c := K.side (!c)
  direction c := K.direction (!c)

theorem Admissible.reindex {K : ColourProfile} {P : Bool → Finset Mask} {E : Finset Mask}
    (h : Admissible K P E) (π : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4))
    (hπ : ∀ p i, π (maskFlip p i) = maskFlip (π p) (σ i)) :
    Admissible (K.reindex π σ) (fun c => (P c).map π.toEmbedding) (E.map π.toEmbedding) := by
  let P' := fun c => (P c).map π.toEmbedding
  let E' := E.map π.toEmbedding
  have hflip (p : Mask) (i : Fin 4) :
      π.symm (maskFlip p i) = maskFlip (π.symm p) (σ.symm i) := by
    apply π.injective
    rw [π.apply_symm_apply, hπ, π.apply_symm_apply, σ.apply_symm_apply]
  have hmix (p : Mask) :
      p ∈ mixed (P' false ∪ P' true) E' ↔ π.symm p ∈ mixed (P false ∪ P true) E := by
    simp only [P', E', mixed, mem_sdiff, mem_univ, true_and, mem_union, mem_map_equiv]
  have hex (c : Bool) (p : Mask) (hx : exposed P' E' c p) :
      exposed P E c (π.symm p) := by
    obtain ⟨hp,i,hi | hi⟩ := hx
    · exact ⟨mem_map_equiv.mp hp, σ.symm i, Or.inl (hflip p i ▸ (hmix _).mp hi)⟩
    · exact ⟨mem_map_equiv.mp hp, σ.symm i, Or.inr (hflip p i ▸ mem_map_equiv.mp hi)⟩
  have words (f : Mask → ℕ) : (∑ p, f (π.symm p)) = ∑ p, f p := Equiv.sum_comp π.symm f
  have dirs (f : Fin 4 → ℕ) : (∑ i, f (σ.symm i)) = ∑ i, f i := Equiv.sum_comp σ.symm f
  refine {
    union_profile := ?_
    direction_lower := h.direction_lower
    direction_sum := h.direction_sum
    chosen_total := fun c => (words (K.side c).chosen).trans (h.chosen_total c)
    opposite_total := fun c => (words (K.side c).opposite).trans (h.opposite_total c)
    free_total := fun c => (words (K.side c).free).trans (h.free_total c)
    direction_total := fun c i =>
      (words (fun p => (K.side c).edge p (σ.symm i))).trans (h.direction_total c (σ.symm i))
    chosen_degree := ?_
    opposite_degree := ?_
    edge_source := fun c p i => h.edge_source c (π.symm p) (σ.symm i)
    edge_target := ?_
    chosen_zero_pure := fun c p hp => h.chosen_zero_pure c _ (mem_map_equiv.mp hp)
    chosen_zero_empty := fun c p hp => h.chosen_zero_empty c _ (mem_map_equiv.mp hp)
    mixed_bounds := fun c p hp => h.mixed_bounds c _ ((hmix p).mp hp)
    mixed_foreign := fun c p hp => h.mixed_foreign c _ ((hmix p).mp hp)
    mixed_budget := fun c p hp => h.mixed_budget c _ ((hmix p).mp hp)
    mixed_skew := fun c p hp => h.mixed_skew c _ ((hmix p).mp hp)
    mixed_free := fun p hp => h.mixed_free _ ((hmix p).mp hp)
    exposed_free := fun c p hp => h.exposed_free c _ (hex c p hp)
    exposed_foreign := fun c p hp => h.exposed_foreign c _ (hex c p hp)
    free_chosen := fun p => h.free_chosen (π.symm p)
    free_opposite := fun p => h.free_opposite (π.symm p)
    cross_chosen := ?_
    cross_opposite := ?_ }
  · change Q9OneEmptyUnionProfile.Admissible (K.union.reindex π σ) (P' false ∪ P' true) E'
    simpa only [P', E', map_union] using h.union_profile.reindex π σ hπ
  · intro c p
    change (K.side c).free (π.symm p) + (∑ i, (K.side c).edge (π.symm p) (σ.symm i)) =
      3 * (K.side c).chosen (π.symm p)
    rw [dirs]
    exact h.chosen_degree c (π.symm p)
  · intro c p
    simp only [ColourProfile.reindex, Profile.reindex, Q9EmptyBankFlow.Flow.reindex, hflip]
    rw [dirs (fun i => (K.side c).edge (maskFlip (π.symm p) i) i)]
    exact h.opposite_degree c (π.symm p)
  · intro c p i
    simpa only [ColourProfile.reindex, Profile.reindex, Q9EmptyBankFlow.Flow.reindex, hflip]
      using h.edge_target c (π.symm p) (σ.symm i)
  · intro c p i
    simpa only [ColourProfile.reindex, Profile.reindex, Q9EmptyBankFlow.Flow.reindex, hflip]
      using h.cross_chosen c (π.symm p) (σ.symm i)
  · intro c p i
    simpa only [ColourProfile.reindex, Profile.reindex, Q9EmptyBankFlow.Flow.reindex, hflip]
      using h.cross_opposite c (π.symm p) (σ.symm i)

private theorem profile_ext {R T : Profile} (hn : R.chosen = T.chosen)
    (ho : R.opposite = T.opposite) (he : R.edge = T.edge) (hf : R.free = T.free) : R = T := by
  rcases R with ⟨⟨rn,ro,re⟩,rf⟩
  rcases T with ⟨⟨tn,to',te⟩,tf⟩
  simp only at hn ho he hf
  subst tn to' te tf
  rfl

private theorem swap_union (K : ColourProfile) : K.swap.union = K.union := by
  apply profile_ext <;> funext <;> exact Nat.add_comm _ _

theorem Admissible.swap {K : ColourProfile} {P : Bool → Finset Mask} {E : Finset Mask}
    (h : Admissible K P E) : Admissible K.swap (fun c => P (!c)) E := by
  have hm : mixed (P (!false) ∪ P (!true)) E = mixed (P false ∪ P true) E := by
    simp only [Bool.not_false, Bool.not_true, union_comm]
  have hex (c : Bool) (p : Mask) : exposed (fun c => P (!c)) E c p ↔ exposed P E (!c) p := by
    simp only [exposed, hm]
  refine {
    union_profile := ?_
    direction_lower := fun c => h.direction_lower (!c)
    direction_sum := (Nat.add_comm _ _).trans h.direction_sum
    chosen_total := fun c => h.chosen_total (!c)
    opposite_total := fun c => h.opposite_total (!c)
    free_total := fun c => h.free_total (!c)
    direction_total := fun c => h.direction_total (!c)
    chosen_degree := fun c => h.chosen_degree (!c)
    opposite_degree := fun c => h.opposite_degree (!c)
    edge_source := fun c => h.edge_source (!c)
    edge_target := fun c => h.edge_target (!c)
    chosen_zero_pure := fun c p hp => h.chosen_zero_pure (!c) p hp
    chosen_zero_empty := fun c => h.chosen_zero_empty (!c)
    mixed_bounds := fun c p hp => h.mixed_bounds (!c) p (hm ▸ hp)
    mixed_foreign := fun c p hp => h.mixed_foreign (!c) p (hm ▸ hp)
    mixed_budget := fun c p hp => h.mixed_budget (!c) p (hm ▸ hp)
    mixed_skew := fun c p hp => h.mixed_skew (!c) p (hm ▸ hp)
    mixed_free := ?_
    exposed_free := fun c p hp => h.exposed_free (!c) p ((hex c p).mp hp)
    exposed_foreign := fun c p hp => h.exposed_foreign (!c) p ((hex c p).mp hp)
    free_chosen := ?_
    free_opposite := ?_
    cross_chosen := fun c => h.cross_chosen (!c)
    cross_opposite := fun c => h.cross_opposite (!c) }
  · rw [swap_union]
    simpa only [Bool.not_false, Bool.not_true, union_comm] using h.union_profile
  · intro p hp
    rw [swap_union]
    exact h.mixed_free p (hm ▸ hp)
  · rw [swap_union]
    exact h.free_chosen
  · rw [swap_union]
    exact h.free_opposite

noncomputable def ofComponents (C D : Finset (Q 9)) (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9) : ColourProfile where
  side c := profile (component C D c) b e g
  direction c := directionEdges (component C D c) 0

private theorem separated_symm {C D : Finset (Q 9)}
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y) :
    ∀ x ∈ D, ∀ y ∈ C, 2 ≤ hammingDist x y :=
  fun x hx y hy => hammingDist_comm y x ▸ hsep y hy x hx

private theorem separated_disjoint {C D : Finset (Q 9)}
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y) : Disjoint C D :=
  disjoint_left.mpr fun x hx hy => by
    have h := hsep x hx x hy
    simp at h

private theorem no_foreign_flip {C D : Finset (Q 9)}
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    {x : Q 9} (hx : x ∈ C) (i : Fin 9) : BalancedCriticalSpectrum.flip x i ∉ D := by
  intro hy
  have h := hsep x hx _ hy
  rw [BalancedCriticalSpectrum.flip_adj] at h
  omega

private theorem union_bank (C D : Finset (Q 9)) (g : Fin 4 ↪ Fin 9) (b : Bool) (p : Q 4) :
    bank (C ∪ D) g b p = bank C g b p ∪ bank D g b p := by
  ext x
  simp only [mem_bank, mem_union]
  tauto

open Classical in
private theorem profile_union {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y) :
    (ofComponents C D b e g).union = profile (C ∪ D) b e g := by
  let U := C ∪ D
  have hCD := separated_disjoint hsep
  have hDis (t : Bool) (p : Q 4) : Disjoint (bank C g t p) (bank D g t p) :=
    disjoint_left.mpr fun x hx hy => disjoint_left.mp hCD (mem_bank.mp hx).1 (mem_bank.mp hy).1
  have hb (t : Bool) (p : Q 4) :
      (bank U g t p).card = (bank C g t p).card + (bank D g t p).card := by
    rw [show U = C ∪ D from rfl, union_bank, card_union_of_disjoint (hDis t p)]
  have he (p : Q 4) (i : Fin 4) :
      transverseEdgeCount U g b p i =
        transverseEdgeCount C g b p i + transverseEdgeCount D g b p i := by
    simp only [transverseEdgeCount_eq_card_filter]
    have hcolon : (bank U g b p).filter (fun x => BalancedCriticalSpectrum.flip x (g i) ∈ U) =
        ((bank C g b p).filter (fun x => BalancedCriticalSpectrum.flip x (g i) ∈ C)) ∪
        ((bank D g b p).filter (fun x => BalancedCriticalSpectrum.flip x (g i) ∈ D)) := by
      ext x
      rw [show U = C ∪ D from rfl, union_bank]
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hx | hx, hy | hy⟩
        · exact Or.inl ⟨hx, hy⟩
        · exact (no_foreign_flip hsep (mem_bank.mp hx).1 (g i) hy).elim
        · exact (no_foreign_flip (separated_symm hsep) (mem_bank.mp hx).1 (g i) hy).elim
        · exact Or.inr ⟨hx, hy⟩
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact ⟨Or.inl hx, Or.inl hy⟩
        · exact ⟨Or.inr hx, Or.inr hy⟩
    rw [hcolon, card_union_of_disjoint]
    exact (hDis b p).mono (filter_subset _ _) (filter_subset _ _)
  have hf (p : Q 4) :
      (freeEdges U (bank U g b p) (univ.map e)).card =
        (freeEdges C (bank C g b p) (univ.map e)).card +
        (freeEdges D (bank D g b p) (univ.map e)).card := by
    have hfree : freeEdges U (bank U g b p) (univ.map e) =
        freeEdges C (bank C g b p) (univ.map e) ∪
        freeEdges D (bank D g b p) (univ.map e) := by
      rw [show U = C ∪ D from rfl, union_bank]
      ext v
      simp only [freeEdges, product_eq_sprod, mem_filter, mem_product, mem_union]
      constructor
      · rintro ⟨⟨hx | hx, hj⟩, hy | hy⟩
        · exact Or.inl ⟨⟨hx, hj⟩, hy⟩
        · exact (no_foreign_flip hsep (mem_bank.mp hx).1 _ hy).elim
        · exact (no_foreign_flip (separated_symm hsep) (mem_bank.mp hx).1 _ hy).elim
        · exact Or.inr ⟨⟨hx, hj⟩, hy⟩
      · rintro (⟨⟨hx, hj⟩, hy⟩ | ⟨⟨hx, hj⟩, hy⟩)
        · exact ⟨⟨Or.inl hx, hj⟩, Or.inl hy⟩
        · exact ⟨⟨Or.inr hx, hj⟩, Or.inr hy⟩
    rw [hfree, card_union_of_disjoint]
    exact disjoint_left.mpr fun v hx hy => disjoint_left.mp (hDis b p)
      (mem_product.mp (mem_filter.mp hx).1).1 (mem_product.mp (mem_filter.mp hy).1).1
  have extProfile (R T : Profile) (hn : R.chosen = T.chosen)
      (ho : R.opposite = T.opposite) (he : R.edge = T.edge) (hf : R.free = T.free) : R = T := by
    rcases R with ⟨⟨rn,ro,re⟩,rf⟩
    rcases T with ⟨⟨tn,to',te⟩,tf⟩
    simp only at hn ho he hf
    subst tn to' te tf
    rfl
  apply extProfile
  · funext p; exact (hb b (cubeMask p)).symm
  · funext p; exact (hb (!b) (cubeMask p)).symm
  · funext p i; exact (he (cubeMask p) i).symm
  · funext p; exact (hf (cubeMask p)).symm

open Classical in
private theorem component_counts (S : Finset (Q 9)) (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hbal : IsBalanced S)
    (hr : ((hypercube 9).induce (S : Set (Q 9))).IsRegularOfDegree 3) :
    let T := profile S b e g
    let q := directionEdges S 0
    (∑ p, T.chosen p) = 3 * q ∧ (∑ p, T.opposite p) = 3 * q ∧
    (∑ p, T.free p) = 5 * q ∧ (∀ i, (∑ p, T.edge p i) = q) ∧
    (∀ p, T.free p + (∑ i, T.edge p i) = 3 * T.chosen p) ∧
    (∀ p, T.free p + (∑ i, T.edge (maskFlip p i) i) = 3 * T.opposite p) := by
  intro T q
  have hdeg := fun x hx => regular_directions S hr (x := x) hx
  have ht := cubic_fibre_totals S b g e hcover hbal hdeg hr (parity_filter_card S b hr)
  have ho := cubic_fibre_totals S (!b) g e hcover hbal hdeg hr (parity_filter_card S (!b) hr)
  have hd (p : Mask) : T.free p + (∑ i, T.edge p i) = 3 * T.chosen p :=
    (Nat.add_comm _ _).trans
      (sum_transverseEdgeCount_add_freeEdges S hdeg g e hcover b (cubeMask p))
  refine ⟨?_, ?_, ?_, ?_, hd, ?_⟩
  · exact (Equiv.sum_comp cubeMask (fun p => (bank S g b p).card)).trans ht.1
  · exact (Equiv.sum_comp cubeMask (fun p => (bank S g (!b) p).card)).trans ho.1
  · exact (Equiv.sum_comp cubeMask (fun p =>
      (freeEdges S (bank S g b p) (univ.map e)).card)).trans ht.2
  · intro i
    change (∑ p : Mask, transverseEdgeCount S g b (cubeMask p) i) = q
    rw [Equiv.sum_comp cubeMask (fun p => transverseEdgeCount S g b p i),
      sum_transverseEdgeCount_eq_directionEdges]
    have hi := direction_edge_count (d := 3) S hr hbal (g i)
    have h0 := direction_edge_count (d := 3) S hr hbal 0
    dsimp [q]
    omega
  · intro p
    have h := hd p
    have hb := cubic_bank_incidence_balance S hdeg g e hcover b (cubeMask p)
    simp only [← decode_flip] at hb
    change (∑ i, T.edge p i) + 3 * T.opposite p =
      (∑ i, T.edge (maskFlip p i) i) + 3 * T.chosen p at hb
    omega

open Classical in
/-- Geometry supplies the colour profile used by the one-empty certificates. -/
theorem of_geometry {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hCne : C.Nonempty) (hDne : D.Nonempty)
    (hbal : IsBalanced (C ∪ D))
    (hreg : ((hypercube 9).induce ((C ∪ D : Finset (Q 9)) : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : (C ∪ D).card = 258)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (E : Finset Mask)
    (hE : ∀ p ∈ E, bank (C ∪ D) g b (cubeMask p) = ∅)
    (hM : ∀ p ∈ mixed (pureMasks C D b g false ∪ pureMasks C D b g true) E,
      (bank C g b (cubeMask p)).Nonempty ∧ (bank D g b (cubeMask p)).Nonempty) :
    Admissible (ofComponents C D b e g) (pureMasks C D b g) E := by
  let P := pureMasks C D b g
  let K := ofComponents C D b e g
  let U := C ∪ D
  change Admissible K P E
  have hdeg := fun x hx => regular_directions U hreg (x := x) hx
  have hC := fun x hx => regular_directions C hrC (x := x) hx
  have hD := fun x hx => regular_directions D hrD (x := x) hx
  let M := mixed (P false ∪ P true) E
  have hsep' := separated_symm hsep
  have hins' : ∀ T ∈ minimumDisplacements D C b 2, ¬T ⊆ univ.map e := by
    rw [minimumDisplacements_swap_two D C b]
    exact hinside
  have hmiss' : ∀ i ∉ univ.map e,
      ({i,j} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 ∧
      ({i,k} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 := by
    rw [minimumDisplacements_swap_two D C b]
    exact hmissing
  have hP (c : Bool) (p : Mask) :
      p ∈ P c ↔ (bank (component C D c) g b (cubeMask p)).Nonempty ∧
        bank (component C D (!c)) g b (cubeMask p) = ∅ := by
    simp only [P, pureMasks, mem_filter, mem_univ, true_and]
  have hp (p : Mask) (hp : p ∈ P false ∪ P true) :
      (bank C g b (cubeMask p)).Nonempty ∧ bank D g b (cubeMask p) = ∅ ∨
      bank C g b (cubeMask p) = ∅ ∧ (bank D g b (cubeMask p)).Nonempty := by
    rcases mem_union.mp hp with hp | hp
    · exact Or.inl ((hP false p).mp hp)
    · exact Or.inr ((hP true p).mp hp).symm
  have hU : K.union = profile U b e g := profile_union b e g hsep
  have hbase : Q9OneEmptyUnionProfile.Admissible K.union (P false ∪ P true) E := by
    rw [hU]
    exact Q9OneEmptyUnionProfile.of_geometry b e g hcover hsep hinside hc hd hrC hrD
      hbal hreg hsize hj hk hjk hmissing _ E hp hE hM
  have hparts (c : Bool) :
      (∑ p, (K.side c).chosen p) = 3 * K.direction c ∧
      (∑ p, (K.side c).opposite p) = 3 * K.direction c ∧
      (∑ p, (K.side c).free p) = 5 * K.direction c ∧
      (∀ i, (∑ p, (K.side c).edge p i) = K.direction c) ∧
      (∀ p, (K.side c).free p + (∑ i, (K.side c).edge p i) = 3 * (K.side c).chosen p) ∧
      (∀ p, (K.side c).free p + (∑ i, (K.side c).edge (maskFlip p i) i) =
        3 * (K.side c).opposite p) := by
    cases c
    · exact component_counts C b e g hcover hc hrC
    · exact component_counts D b e g hcover hd hrD
  have h43 : K.direction false + K.direction true = 43 := by
    have h1 := direction_edge_count (d := 3) C hrC hc 0
    have h2 := direction_edge_count (d := 3) D hrD hd 0
    rw [card_union_of_disjoint (separated_disjoint hsep)] at hsize
    change directionEdges C 0 + directionEdges D 0 = 43
    omega
  have hMix (p : Mask) (hm : p ∈ M) :
      (K.side false).chosen p ≤ 5 ∧ (K.side true).chosen p ≤ 5 ∧
      (K.side false).chosen p + (K.side true).chosen p ≤ 6 := by
    obtain ⟨z,hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) (cubeMask p)
    obtain ⟨hCp,hDp⟩ := hM p hm
    rw [bank_eq_parityBank C g e hcover b _ hz] at hCp
    rw [bank_eq_parityBank D g e hcover b _ hz] at hDp
    have h := mixed_five_axis_fibre_shape b z e hsep hinside hCp hDp
    change (bank C g b (cubeMask p)).card ≤ 5 ∧ (bank D g b (cubeMask p)).card ≤ 5 ∧
      (bank C g b (cubeMask p)).card + (bank D g b (cubeMask p)).card ≤ 6
    rw [bank_eq_parityBank C g e hcover b _ hz, bank_eq_parityBank D g e hcover b _ hz]
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hEx (c : Bool) (p : Mask) (he : exposed P E c p) :
      ∃ i, (bank (component C D (!c)) g b (cubeMask (maskFlip p i))).Nonempty := by
    obtain ⟨_,i,hi | hi⟩ := he
    · obtain ⟨hl,hr⟩ := hM (maskFlip p i) hi
      exact ⟨i, by cases c <;> assumption⟩
    · exact ⟨i, ((hP (!c) _).mp hi).1⟩
  have hExBound (c : Bool) (p : Mask) (he : exposed P E c p) :
      5 * (K.side c).chosen p + (K.side c).free p ≤ 74 ∧
      2 * (K.side c).chosen p + (K.side c).opposite p + 2 * (K.side (!c)).opposite p ≤ 29 := by
    obtain ⟨i,hi⟩ := hEx c p he
    have hpen : (K.side c).free p + 6 ≤ 5 * (16 - (K.side c).chosen p) := by
      cases c
      · rw [decode_flip] at hi
        exact free_penalty_of_opposite_neighbour b g e hcover hsep' hc
          (fun x hx => (hC x hx).le) hj hk hjk hmiss' (cubeMask p) i hi
      · rw [decode_flip] at hi
        exact free_penalty_of_opposite_neighbour b g e hcover hsep hd
          (fun x hx => (hD x hx).le) hj hk hjk hmissing (cubeMask p) i hi
    have hz : (K.side (!c)).chosen p = 0 := card_eq_zero.mpr ((hP c p).mp he.1).2
    have hS : K.union.chosen p = (K.side c).chosen p := by
      cases c <;> simp [ColourProfile.union, Bool.not_false, Bool.not_true] at hz ⊢ <;> simp [hz]
    have hF : K.union.free p = (K.side c).free p := by
      have hEq := (hparts (!c)).2.2.2.2.1 p
      have hzF : (K.side (!c)).free p = 0 := by omega
      cases c <;> simp [ColourProfile.union, Bool.not_false, Bool.not_true] at hzF ⊢ <;> simp [hzF]
    have hUcap : 2 * K.union.chosen p + K.union.opposite p ≤ 29 := by
      obtain ⟨z,hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) (cubeMask p)
      have hp : K.union.free p + 6 ≤ 5 * (16 - K.union.chosen p) := by
        rw [hF,hS]
        exact hpen
      rw [hU] at hp ⊢
      change (freeEdges U (bank U g b (cubeMask p)) (univ.map e)).card + 6 ≤
        5 * (16 - (bank U g b (cubeMask p)).card) at hp
      change 2 * (bank U g b (cubeMask p)).card + (bank U g (!b) (cubeMask p)).card ≤ 29
      rw [bank_eq_parityBank U g e hcover b _ hz] at hp
      rw [bank_eq_parityBank U g e hcover b _ hz, bank_eq_parityBank U g e hcover (!b) _ hz]
      exact joint_le_twenty_nine_of_free_penalty U e z b hbal (fun x hx => (hdeg x hx).le) hp
    have hcap := hbase.chosen_cap p
    rw [hS] at hcap
    have h17 := hbase.occupancy p
    change K.union.chosen p + K.union.opposite p ≤ 17 at h17
    have hCaps := exposed_free_and_foreign_caps hcover hsep hC hD hc hd hj hk hjk
      hmissing c p (show p ∈ pureMasks C D b g c from he.1) i hi
      (show (counts C D b e g).total p ≤ 17 from h17)
      (show (counts C D b e g).joint p ≤ 29 by
        change (K.union.chosen p + (K.union.chosen p + K.union.opposite p)) ≤ 29
        omega)
    exact ⟨by omega, hCaps.2⟩
  have hfree (t : Bool) (p : Mask) :
      let n := (bank U g t (cubeMask p)).card
      n ≤ 16 → (freeEdges U (bank U g t (cubeMask p)) (univ.map e)).card + 5 * n ≤ 81 := by
    intro n hn
    obtain ⟨z,hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) (cubeMask p)
    let T := Q9FibreTransverseDegree.parityBank univ (univ.map e) z t
    let L := Q9FibreTransverseDegree.parityBank U (univ.map e) z t
    have hL : L ⊆ T := by
      intro x hx
      exact mem_parityBank.mpr
        ⟨mem_univ x, (mem_parityBank.mp hx).2⟩
    have hT : T.card = 16 :=
      five_axis_parity_fibre_card e z t
    have hH : ((Q9InactiveContactFibre.restrictToFibre univ (univ.map e) z).filter
      (fun x => Q9IsotropicHuang.parity x = t ∧ x ∉ U)) = T \ L := by
      ext x
      simp only [mem_filter, mem_sdiff, T, L, mem_parityBank,
        mem_univ, true_and, Q9InactiveContactFibre.restrictToFibre]
      tauto
    have h := (Q9PureFibreEdgeCapacity.five_axis_hole_linear_bound U e
      ((hcover _).mpr ⟨0,rfl⟩) z t hbal (fun x hx => (hdeg x hx).le)).1
    change (freeEdges U L (univ.map e)).card ≤ 5 * _ + 1 at h
    rw [hH, card_sdiff_of_subset hL, hT] at h
    have hh := bank_eq_parityBank U g e hcover t _ hz
    change (freeEdges U (bank U g t (cubeMask p)) (univ.map e)).card + 5 * n ≤ 81
    rw [hh]
    have hnL : n = L.card := congrArg card hh
    change (freeEdges U L (univ.map e)).card + 5 * n ≤ 81
    omega
  refine {
    union_profile := hbase
    direction_lower := ?_
    direction_sum := h43
    chosen_total := fun c => (hparts c).1
    opposite_total := fun c => (hparts c).2.1
    free_total := fun c => (hparts c).2.2.1
    direction_total := fun c => (hparts c).2.2.2.1
    chosen_degree := fun c => (hparts c).2.2.2.2.1
    opposite_degree := fun c => (hparts c).2.2.2.2.2
    edge_source := fun c p i => transverseEdgeCount_le_source (component C D c) g b (cubeMask p) i
    edge_target := ?_
    chosen_zero_pure := ?_
    chosen_zero_empty := ?_
    mixed_bounds := ?_
    mixed_foreign := ?_
    mixed_budget := ?_
    mixed_skew := ?_
    mixed_free := ?_
    exposed_free := fun c p hp => (hExBound c p hp).1
    exposed_foreign := fun c p hp => (hExBound c p hp).2
    free_chosen := ?_
    free_opposite := ?_
    cross_chosen := fun c p i =>
      (transverse_cross_colour_caps hcover hsep hj hk hmissing c p i).1
    cross_opposite := fun c p i =>
      (transverse_cross_colour_caps hcover hsep hj hk hmissing c p i).2 }
  · intro c
    cases c
    · exact Q9UniqueEdgeSupplies.direction_ge_eleven hsep hCne hc hrC hsize
        (fun x hx => (hdeg x hx).le)
    · exact Q9UniqueEdgeSupplies.direction_ge_eleven (C := D) (D := C) hsep' hDne hd hrD
        (by simpa only [union_comm D C] using hsize) (fun x hx => by
          have hxU : x ∈ U := by
            change x ∈ C ∪ D
            simpa only [union_comm D C] using hx
          simpa only [union_comm D C] using (hdeg x hxU).le)
  · intro c p i
    simpa only [K, ofComponents, profile, decode_flip] using
      transverseEdgeCount_le_target (component C D c) g b (cubeMask p) i
  · intro c p hp
    have hz := ((hP (!c) p).mp hp).2
    rw [Bool.not_not] at hz
    exact card_eq_zero.mpr hz
  · intro c p hp
    have hz := hE p hp
    rw [union_bank, union_eq_empty] at hz
    cases c
    · exact card_eq_zero.mpr hz.1
    · exact card_eq_zero.mpr hz.2
  · intro c p hp
    have ha := hMix p hp
    obtain ⟨hl,hr⟩ := hM p hp
    cases c
    · exact ⟨card_pos.mpr hl,ha.1⟩
    · exact ⟨card_pos.mpr hr,ha.2.1⟩
  · intro c p hp
    obtain ⟨hl,hr⟩ := hM p hp
    exact (mixed_receiver_caps hcover hsep hinside hC hD c p hl hr).1
  · intro c p hp
    obtain ⟨hl,hr⟩ := hM p hp
    cases c
    · have h := mixed_opposite_budget b g e hcover hsep hinside hC hD _ hl hr
      change 2 * (bank C g b _).card + (bank D g (!b) _).card ≤ 13
      omega
    · have h := mixed_opposite_budget b g e hcover hsep' hins' hD hC _ hr hl
      change 2 * (bank D g b _).card + (bank C g (!b) _).card ≤ 13
      omega
  · intro c p hp
    obtain ⟨hl,hr,hall⟩ := hMix p hp
    cases c <;> simp only [Bool.not_false, Bool.not_true] <;> omega
  · intro p hp
    obtain ⟨hl,hr⟩ := hM p hp
    obtain ⟨z,hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) (cubeMask p)
    have hl' := (bank_eq_parityBank C g e hcover b _ hz) ▸ hl
    have hr' := (bank_eq_parityBank D g e hcover b _ hz) ▸ hr
    have h := Q9InactiveContactFibre.mixed_five_axis_fibre_edge_capacity b z e hsep hinside
      hc hd (fun x hx => (hC x hx).le) (fun x hx => (hD x hx).le) hl' hr'
    change (freeEdges C (Q9FibreTransverseDegree.parityBank C (univ.map e) z b) (univ.map e)).card +
      (freeEdges D (Q9FibreTransverseDegree.parityBank D (univ.map e) z b) (univ.map e)).card ≤ 15 at h
    rw [← bank_eq_parityBank C g e hcover b _ hz, ← bank_eq_parityBank D g e hcover b _ hz] at h
    exact h
  · intro p
    have hcap := hbase.chosen_cap p
    rw [hU] at hcap ⊢
    have h := hfree b p hcap
    change 5 * (bank U g b (cubeMask p)).card +
      (freeEdges U (bank U g b (cubeMask p)) (univ.map e)).card ≤ 81
    exact (Nat.add_comm _ _).le.trans h
  · intro p
    have hcap := hbase.opposite_cap p
    rw [hU] at hcap ⊢
    have h := hfree (!b) p hcap
    change (freeEdges U (bank U g (!b) (cubeMask p)) (univ.map e)).card + _ ≤ 81 at h
    have hf : (freeEdges U (bank U g b (cubeMask p)) (univ.map e)).card =
        (freeEdges U (bank U g (!b) (cubeMask p)) (univ.map e)).card := by
      obtain ⟨z,hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) (cubeMask p)
      rw [bank_eq_parityBank U g e hcover b _ hz, bank_eq_parityBank U g e hcover (!b) _ hz]
      exact freeEdges_card_flip U U (univ.map e) z b
    change 5 * (bank U g (!b) _).card + (freeEdges U (bank U g b _) (univ.map e)).card ≤ 81
    rw [hf]
    omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyColourProfile
