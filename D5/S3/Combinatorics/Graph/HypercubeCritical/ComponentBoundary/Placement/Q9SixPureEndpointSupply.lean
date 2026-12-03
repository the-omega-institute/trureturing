/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9SixPureEndpointSupply
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: Reverse coordinate flips to bound cubic pure-bank demand with actual empty-fibre supply. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.FiveCubeBalancedFibreCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBankLift
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureBankIncidences
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixPureSupplyArithmetic
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FullMixedMinority
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram

/-! Count actual opposite endpoints supplying the chosen pure banks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SixPureEndpointSupply

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip_adj)
open BalancedCubeComponentBoundary (directions mem_directions)
open CubicContactDistance (hamming_flip_of_ne)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (sameFibre freeEdges)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9FibreTransverseDegree (parityBank transverseDegree transverseDegree_add_freeEdges)
open Q9PureBankIncidences (incoming)
open private mem_parityBank freeEdges_card_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private flip_same_fibre five_axis_cross_distance mixed_five_axis_fibre_shape
  freeEdges_le_of_five_near_antipodes from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private sum_card_filter_comm from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreStarIncidence
open private even_diff_of_parity_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.HuangUnitSupportGap

open private balanced_union from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram

private theorem full_minority_card_le_three {S T : Finset (Q 9)} (b : Bool) (z : Q 9)
    (e : Fin 5 ↪ Fin 9) {x : Q 9} (hx : x ∈ parityBank T (univ.map e) z b)
    (hfive : (parityBank S (univ.map e) z b).card = 5)
    (hcross : ∀ y ∈ parityBank S (univ.map e) z b, hammingDist x y = 4)
    (hsep : ∀ r ∈ T, ∀ y ∈ S, 2 ≤ hammingDist r y)
    (hreg : ∀ r ∈ T, (directions T r).card = 3) :
    (parityBank T (univ.map e) z (!b)).card ≤ 3 := by
  classical
  let A := univ.map e
  let B := parityBank S A z b
  let R := parityBank T A z (!b)
  let project (u : Q 9) : Q 5 := u ∘ e
  obtain ⟨hxT, hxF, hxb⟩ := mem_parityBank.mp hx
  have hdist {u v : Q 9} (hu : sameFibre A z u) (hv : sameFibre A z v) :
      hammingDist (project u) (project v) = hammingDist u v := by
    unfold hammingDist
    apply card_bij (fun i _ => e i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · intro i _ j _ hij
      exact e.injective hij
    · intro j hj
      have hd := (mem_filter.mp hj).2
      have hjA : j ∈ A := by
        by_contra hnA
        exact hd ((hu j hnA).trans (hv j hnA).symm)
      obtain ⟨i, _, rfl⟩ := mem_map.mp hjA
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hd⟩, rfl⟩
  have hcard (V : Finset (Q 9)) (hV : ∀ u ∈ V, sameFibre A z u) :
      (V.image project).card = V.card := by
    apply card_image_of_injOn
    intro u hu v hv h
    apply hammingDist_eq_zero.mp
    rw [← hdist (hV u hu) (hV v hv), h, hammingDist_self]
  have hBcard : (B.image project).card = 5 :=
    (hcard B (fun _ hy => (mem_parityBank.mp hy).2.1)).trans hfive
  have hBdist : ∀ y ∈ B.image project, hammingDist (project x) y = 4 := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    exact (hdist hxF (mem_parityBank.mp hu).2.1).trans (hcross u hu)
  have hodd : ∀ r ∈ R.image project, Odd (hammingDist (project x) r) := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
    obtain ⟨_, huF, hub⟩ := mem_parityBank.mp hu
    rw [hdist hxF huF, hammingDist_comm x u]
    have hne : u ≠ x := by
      intro he
      rw [he, hxb] at hub
      cases b <;> contradiction
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have heven : Even (hammingDist (BalancedCriticalSpectrum.flip u j) x) := by
      apply even_diff_of_parity_eq
      change parity (BalancedCriticalSpectrum.flip u j) = parity x
      rw [parity_flip, hub, Bool.not_not, hxb]
    rw [← hamming_flip_of_ne hj]
    exact heven.add_odd odd_one
  have hsepImage : ∀ r ∈ R.image project, ∀ y ∈ B.image project, 2 ≤ hammingDist r y := by
    intro r hr y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    obtain ⟨huT, huF, _⟩ := mem_parityBank.mp hu
    obtain ⟨hvS, hvF, _⟩ := mem_parityBank.mp hv
    exact (hsep u huT v hvS).trans_eq (hdist huF hvF).symm
  have hdeg : Q9MixedOppositeBank.neighborCount (R.image project) (project x) ≤ 3 := by
    let N := R.filter (fun u => hammingDist x u = 1)
    have himage : (R.image project).filter (fun r => hammingDist (project x) r = 1) =
        N.image project := by
      ext r
      constructor
      · intro hr
        obtain ⟨hrR, hr1⟩ := mem_filter.mp hr
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hrR
        exact mem_image.mpr ⟨u, mem_filter.mpr
          ⟨hu, (hdist hxF (mem_parityBank.mp hu).2.1).symm.trans hr1⟩, rfl⟩
      · intro hr
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hr
        obtain ⟨huR, hu1⟩ := mem_filter.mp hu
        exact mem_filter.mpr
          ⟨mem_image_of_mem _ huR, (hdist hxF (mem_parityBank.mp huR).2.1).trans hu1⟩
    have hsub : N ⊆ (directions T x).image (BalancedCriticalSpectrum.flip x) := by
      intro u hu
      obtain ⟨huR, hu1⟩ := mem_filter.mp hu
      have hne : x ≠ u := hammingDist_pos.mp (by rw [hu1]; decide)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hflip := hamming_flip_of_ne hj
      have he : BalancedCriticalSpectrum.flip x j = u := hammingDist_eq_zero.mp (by omega)
      exact mem_image.mpr ⟨j, (mem_directions T x j).mpr
        (he.symm ▸ (mem_parityBank.mp huR).1), he⟩
    rw [Q9MixedOppositeBank.neighborCount, himage]
    exact card_image_le.trans ((card_le_card hsub).trans
      (card_image_le.trans_eq (hreg x hxT)))
  have h := (_root_.Q9FullMixedMinority.full_mixed_minority (project x)
    (B.image project) (R.image project) hBcard hBdist hodd hsepImage hdeg).2
  rw [hcard R (fun _ hr => (mem_parityBank.mp hr).2.1)] at h
  exact h

set_option maxHeartbeats 4000000 in
open Classical in
/-- Reverse cubic incidences into the chosen pure banks. The five-axis capacity
bounds the pure supply. The mixed and empty estimates count the
same opposite endpoints used by the edge-budget bound for six pure fibres. -/
theorem incoming_bounds {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (lift : Q 4 → Q 9) (hproj : ∀ p, (fun i => lift p (g i)) = p)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ V ∈ minimumDisplacements C D b 2, ¬ V ⊆ univ.map e)
    (hc : BalancedCriticalSpectrum.IsBalanced C) (hd : BalancedCriticalSpectrum.IsBalanced D)
    (hregC : ∀ x ∈ C, (directions C x).card = 3)
    (hregD : ∀ x ∈ D, (directions D x).card = 3)
    (deficit : ℕ) :
    let project (x : Q 9) : Q 4 := fun i => x (g i)
    let bank (S : Finset (Q 9)) (p : Q 4) :=
      (S.filter (fun x => parity x = b)).filter (fun x => project x = p)
    let M := univ.filter (fun p => (bank C p).Nonempty ∧ (bank D p).Nonempty)
    let P := univ.filter (fun p => ((bank C p).Nonempty ∧ bank D p = ∅) ∨
      (bank C p = ∅ ∧ (bank D p).Nonempty))
    let largeExposure := P.filter (fun p => ∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M ∧
      (((bank C p).Nonempty ∧ (bank D (BalancedCriticalSpectrum.flip p i)).card = 5) ∨
        ((bank D p).Nonempty ∧ (bank C (BalancedCriticalSpectrum.flip p i)).card = 5)))
    let A := univ.map e
    let occ (p : Q 4) := (bank C p).card + (bank D p).card
    let edges (p : Q 4) := (freeEdges C (bank C p) A).card + (freeEdges D (bank D p) A).card
    let holes (p : Q 4) := 16 - occ p
    let U := C ∪ D
    let Z := univ \ (P ∪ M)
    let interior := P.filter (fun p => ¬ ∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M)
    let L := (U.filter (fun x => parity x = b)).filter (fun x => project x ∈ P)
    let supply (p : Q 4) := ∑ y ∈ parityBank U A (lift p) (!b), incoming L y
    Disjoint P M →
    (∑ p ∈ M, (6 - occ p)) = deficit →
    (∀ p ∈ M, occ p ≤ 6) →
    (∀ z : Q 9, (parityBank C A z b).Nonempty → (parityBank D A z b).Nonempty →
      (parityBank U A z b).card ≤ 5 →
      transverseDegree U (parityBank U A z (!b)) g ≤
        6 + 12 * (6 - (parityBank U A z b).card)) →
    (3 * (∑ p ∈ P, occ p) = ∑ p : Q 4, supply p) ∧
    (∀ p ∈ P, supply p ≤ 3 * (holes p + 1)) ∧
    ((∑ p ∈ M, supply p) ≤ 6 * M.card + 12 * deficit + 12 * largeExposure.card) ∧
    (∀ p ∈ Z, supply p ≤ 48 ∧
      (2 ≤ (univ.filter fun i : Fin 4 => BalancedCriticalSpectrum.flip p i ∈ M).card →
        supply p ≤ 32)) ∧
    (∀ (I : Finset (Q 4)), I ⊆ interior →
      (∀ p ∈ I, edges p ≤ 5 * holes p + 1) →
      (∀ p ∈ P, p ∉ I → edges p + 6 ≤ 5 * holes p) →
      (∀ p ∈ largeExposure, edges p + 27 ≤ 5 * holes p) →
      3 * (∑ p ∈ P, occ p) + 6 * (P.card - I.card) ≤
        6 * (∑ p ∈ P, holes p) + 6 * M.card + 12 * deficit + (∑ p ∈ Z, supply p)) ∧
    (P ∪ M = univ → C.card + D.card ≤ 17 * P.card + 15 * M.card + 2 * deficit) := by
  intro project bank M P largeExposure A occ edges holes U Z interior L supply
  intro hdis hdeficit hoccCap hsmall
  let R (S : Finset (Q 9)) (p : Q 4) := parityBank S A (lift p) (!b)
  let count (S : Finset (Q 9)) (p : Q 4) := ∑ y ∈ R S p, incoming L y
  let axisCount (S : Finset (Q 9)) (p : Q 4) (i : Fin 4) :=
    ((R S p).filter (fun y => BalancedCriticalSpectrum.flip y (g i) ∈ L)).card
  let mixedBase (p : Q 4) :=
    if occ p = 6 then
      if (bank C p).card = 5 then count C p else count D p
    else count U p
  let minority (p : Q 4) (i : Fin 4) :=
    if (bank C p).card = 5 then axisCount D p i else axisCount C p i
  have hA : A.card = 5 := by simp [A]
  have hout (i : Fin 4) : g i ∉ A := (hcover _).mpr ⟨i, rfl⟩
  have hmemL {x : Q 9} : x ∈ L ↔ x ∈ U ∧ parity x = b ∧ project x ∈ P := by
    simp only [L, mem_filter, and_assoc]
  have hmemBank {S : Finset (Q 9)} {x : Q 9} {p : Q 4} :
      x ∈ bank S p ↔ x ∈ S ∧ parity x = b ∧ project x = p := by
    simp only [bank, mem_filter, and_assoc]
  have hmemLift {S : Finset (Q 9)} {y : Q 9} {p : Q 4} {c : Bool} :
      y ∈ parityBank S A (lift p) c ↔ y ∈ S ∧ parity y = c ∧ project y = p := by
    have hF : sameFibre A (lift p) y ↔ project y = p := by
      constructor
      · intro h
        have he : project y = project (lift p) := funext fun i => h (g i) (hout i)
        exact he.trans (hproj p)
      · intro h a ha
        obtain ⟨i, rfl⟩ := (hcover a).mp ha
        exact congrFun (h.trans (hproj p).symm) i
    simp only [mem_parityBank, hF]
    tauto
  have hrepr (S : Finset (Q 9)) (p : Q 4) : parityBank S A (lift p) b = bank S p := by
    ext y
    exact hmemLift.trans hmemBank.symm
  have hmemR {S : Finset (Q 9)} {y : Q 9} {p : Q 4} :
      y ∈ R S p ↔ y ∈ S ∧ parity y = !b ∧ project y = p := hmemLift
  have hfreeProj (y : Q 9) {a : Fin 9} (ha : a ∈ A) : project (BalancedCriticalSpectrum.flip y a) = project y :=
    funext fun i => flip_same_fibre (z := y) ha (g i) (hout i)
  have htransProj (y : Q 9) (i : Fin 4) : project (BalancedCriticalSpectrum.flip y (g i)) = BalancedCriticalSpectrum.flip (project y) i := by
    funext l
    by_cases hl : l = i
    · subst l
      simp [project]
    · simp [project, BalancedCriticalSpectrum.flip, hl, g.injective.ne hl]

  have hCD : Disjoint C D := disjoint_left.mpr (fun x hx hy => by
    have h := hsep x hx x hy
    simp at h)
  have hstayC (y : Q 9) (hy : y ∈ C) (a : Fin 9) (hx : BalancedCriticalSpectrum.flip y a ∈ U) : BalancedCriticalSpectrum.flip y a ∈ C := by
    refine (mem_union.mp hx).resolve_right ?_
    intro hz
    have h := hsep y hy _ hz
    rw [flip_adj] at h
    omega
  have hsepDC (y : Q 9) (hy : y ∈ D) (x : Q 9) (hx : x ∈ C) : 2 ≤ hammingDist y x := by
    rw [hammingDist_comm]
    exact hsep x hx y hy
  have hstayD (y : Q 9) (hy : y ∈ D) (a : Fin 9) (hx : BalancedCriticalSpectrum.flip y a ∈ U) : BalancedCriticalSpectrum.flip y a ∈ D := by
    refine (mem_union.mp hx).resolve_left ?_
    intro hz
    have h := hsepDC y hy _ hz
    rw [flip_adj] at h
    omega
  have hdir (x : Q 9) (hx : x ∈ U) : (directions U x).card = 3 := by
    rcases mem_union.mp hx with hx | hx
    · have h : directions U x = directions C x := by
        ext a
        simp only [mem_directions]
        exact ⟨hstayC x hx a, mem_union_left _⟩
      rw [h, hregC x hx]
    · have h : directions U x = directions D x := by
        ext a
        simp only [mem_directions]
        exact ⟨hstayD x hx a, mem_union_right _⟩
      rw [h, hregD x hx]
  have hsubBank (S : Finset (Q 9)) (p : Q 4) : bank S p ⊆ S :=
    fun _ hx => (hmemBank.mp hx).1
  have hbankUnion (p : Q 4) : bank U p = bank C p ∪ bank D p := by
    ext y
    simp only [hmemBank, U, mem_union]
    tauto
  have hsumOcc (p : Q 4) : (bank U p).card = occ p := by
    rw [hbankUnion, card_union_of_disjoint]
    exact disjoint_left.mpr fun y hy hz => disjoint_left.mp hCD
      (hsubBank C p hy) (hsubBank D p hz)
  have hfreeUnion (p : Q 4) : (freeEdges U (bank U p) A).card = edges p := by
    have hunion : freeEdges U (bank U p) A =
        freeEdges C (bank C p) A ∪ freeEdges D (bank D p) A := by
      rw [hbankUnion]
      ext v
      simp only [freeEdges, mem_filter, product_eq_sprod, mem_product, mem_union, U]
      constructor
      · rintro ⟨⟨hx | hx, ha⟩, hy⟩
        · exact Or.inl ⟨⟨hx, ha⟩, hstayC v.1 (hsubBank C p hx) v.2 (mem_union.mpr hy)⟩
        · exact Or.inr ⟨⟨hx, ha⟩, hstayD v.1 (hsubBank D p hx) v.2 (mem_union.mpr hy)⟩
      · rintro (⟨⟨hx, ha⟩, hy⟩ | ⟨⟨hx, ha⟩, hy⟩)
        · exact ⟨⟨Or.inl hx, ha⟩, Or.inl hy⟩
        · exact ⟨⟨Or.inr hx, ha⟩, Or.inr hy⟩
    rw [hunion, card_union_of_disjoint]
    exact disjoint_left.mpr fun v hvC hvD => disjoint_left.mp hCD
      (hsubBank C p (mem_product.mp (mem_filter.mp hvC).1).1)
      (hsubBank D p (mem_product.mp (mem_filter.mp hvD).1).1)
  have hRUnion (p : Q 4) : R U p = R C p ∪ R D p := by
    ext y
    simp only [hmemR, U, mem_union]
    tauto
  have hRDisjoint (p : Q 4) : Disjoint (R C p) (R D p) :=
    disjoint_left.mpr fun y hy hz => disjoint_left.mp hCD (hmemR.mp hy).1 (hmemR.mp hz).1
  have hcountUnion (p : Q 4) : count U p = count C p + count D p := by
    simp only [count, hRUnion, sum_union (hRDisjoint p)]

  -- Both components contribute to the same opposite bank of a pure fibre.
  have hpureParity (p : Q 4) : 5 * (R U p).card ≤ edges p + 5 * holes p := by
    have hh : ((parityBank univ A (lift p) b).filter (fun x => x ∉ U)).card = holes p := by
      have hoccupied : (parityBank univ A (lift p) b).filter (fun x => x ∈ U) = bank U p := by
        ext y
        simp only [mem_filter, hmemLift, hmemBank, mem_univ, true_and]
        tauto
      have h := card_filter_add_card_filter_not (s := parityBank univ A (lift p) b)
        (fun x => x ∈ U)
      have hfibre : (parityBank univ A (lift p) b).card = 16 :=
        five_axis_parity_fibre_card e (lift p) b
      rw [hoccupied, hsumOcc, hfibre] at h
      dsimp only [holes]
      omega
    have h := Q9FibreTransverseDegree.five_mul_opposite_card_le U A hA (lift p) b
    change 5 * (R U p).card ≤ (freeEdges U (parityBank U A (lift p) b) A).card +
      5 * ((parityBank univ A (lift p) b).filter (fun x => x ∉ U)).card at h
    rwa [hrepr, hfreeUnion, hh] at h
  have hincoming (y : Q 9) (hy : y ∈ U) : incoming L y ≤ 3 := by
    have hsub : directions L y ⊆ directions U y := fun a ha =>
      (mem_directions U y a).mpr (hmemL.mp ((mem_directions L y a).mp ha)).1
    exact (card_le_card hsub).trans_eq (hdir y hy)
  have hcountBySlots (p : Q 4) (k : ℕ) (hk : ∀ y ∈ R U p, incoming L y ≤ k) :
      count U p ≤ k * (R U p).card := by
    calc
      _ ≤ ∑ _y ∈ R U p, k := sum_le_sum hk
      _ = _ := by simp [Nat.mul_comm]
  have hpureDegree (p : Q 4) : count U p ≤ 3 * (R U p).card :=
    hcountBySlots p 3 fun y hy => hincoming y (hmemR.mp hy).1

  -- Every edge from an opposite endpoint of a mixed fibre to L is transverse.
  have haxis (S : Finset (Q 9)) (p : Q 4) (hp : p ∈ M) :
      count S p = ∑ i : Fin 4, axisCount S p i := by
    calc
      _ = ∑ y ∈ R S p, ((univ : Finset (Fin 4)).filter (fun i => BalancedCriticalSpectrum.flip y (g i) ∈ L)).card := by
        apply sum_congr rfl
        intro y hy
        have hmap : ((univ : Finset (Fin 4)).filter (fun i => BalancedCriticalSpectrum.flip y (g i) ∈ L)).map g =
            directions L y := by
          ext a
          constructor
          · intro ha
            obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
            exact (mem_directions L y (g i)).mpr (mem_filter.mp hi).2
          · intro ha
            have hx := hmemL.mp ((mem_directions L y a).mp ha)
            have hnot : a ∉ A := by
              intro haA
              have he := (hfreeProj y haA).trans (hmemR.mp hy).2.2
              exact disjoint_left.mp hdis (he ▸ hx.2.2) hp
            obtain ⟨i, rfl⟩ := (hcover a).mp hnot
            exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_directions L y _).mp ha⟩, rfl⟩
        simpa only [card_map, incoming] using (congrArg Finset.card hmap).symm
      _ = _ := sum_card_filter_comm (R S p) univ (fun y i => BalancedCriticalSpectrum.flip y (g i) ∈ L)
  have htransBound (S : Finset (Q 9)) (p : Q 4) (hp : p ∈ M)
      (hstay : ∀ y ∈ S, ∀ a : Fin 9, BalancedCriticalSpectrum.flip y a ∈ U → BalancedCriticalSpectrum.flip y a ∈ S) :
      count S p ≤ transverseDegree S (R S p) g := by
    rw [haxis S p hp, transverseDegree]
    apply sum_le_sum
    intro i _
    apply card_le_card
    intro y hy
    obtain ⟨hyR, hyL⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hyR, hstay y (hmemR.mp hyR).1 (g i) (hmemL.mp hyL).1⟩

  have hfullBounds (S T : Finset (Q 9)) (p : Q 4) (hp : p ∈ M)
      (hsep' : ∀ y ∈ T, ∀ x ∈ S, 2 ≤ hammingDist y x)
      (hmask : ∀ V ∈ minimumDisplacements T S b 2, ¬ V ⊆ A)
      (hbal : BalancedCriticalSpectrum.IsBalanced S)
      (hregS : ∀ x ∈ S, (directions S x).card = 3)
      (hregT : ∀ x ∈ T, (directions T x).card = 3)
      (hstay : ∀ y ∈ S, ∀ a : Fin 9, BalancedCriticalSpectrum.flip y a ∈ U → BalancedCriticalSpectrum.flip y a ∈ S)
      (hf : (bank S p).card = 5) (hT : (bank T p).Nonempty) :
      count S p ≤ 6 ∧ ((R T p).card ≤ 3 ∧ (R S p).card ≤ 6) := by
    obtain ⟨x, hx⟩ := hT
    have hx' : x ∈ parityBank T A (lift p) b := by rwa [hrepr]
    have hf' : (parityBank S A (lift p) b).card = 5 := by rwa [hrepr]
    have hxF := (mem_parityBank.mp hx').2.1
    have hcross (y : Q 9) (hy : y ∈ parityBank S A (lift p) b) : hammingDist x y = 4 := by
      obtain ⟨hyS, hyF, hyb⟩ := mem_parityBank.mp hy
      exact five_axis_cross_distance b (lift p) A hA hsep' hmask
        (mem_parityBank.mp hx').1 hyS (mem_parityBank.mp hx').2.2 hyb hxF hyF
    have hsigned := freeEdges_le_of_five_near_antipodes A hA x (lift p) hxF hf'
      (fun y hy => (mem_parityBank.mp hy).1)
      (fun y hy => ⟨(mem_parityBank.mp hy).2.1, hcross y hy⟩)
      (fun y hy => (hregS y hy).le) hbal
    have hshell := Q9MixedOppositeBankLift.mixed_opposite_bank_lift b (lift p) e
      hx' hsep' (fun y hy => (hregS y hy).le) (by rw [hf']; decide) hcross
    have he : (freeEdges S (parityBank S A (lift p) b) A).card = 2 * (R S p).card :=
      (hshell.2.2.2 hf').1
    have hd' : transverseDegree S (R S p) g + (freeEdges S (R S p) A).card =
        3 * (R S p).card :=
      transverseDegree_add_freeEdges S hregS e g hcover (lift p) (!b)
    rw [← freeEdges_card_flip S S A (lift p) b, he] at hd'
    have hcount := htransBound S p hp hstay
    exact ⟨by omega, full_minority_card_le_three b (lift p) e hx' hf' hcross hsep' hregT,
      by omega⟩
  have hshape (p : Q 4) (hp : p ∈ M) (hf : occ p = 6) :
      (bank C p).card = 5 ∨ (bank D p).card = 5 := by
    obtain ⟨hpC, hpD⟩ := (mem_filter.mp hp).2
    have hpC' : (parityBank C A (lift p) b).Nonempty := by rwa [hrepr]
    have hpD' : (parityBank D A (lift p) b).Nonempty := by rwa [hrepr]
    have hs := mixed_five_axis_fibre_shape b (lift p) e hsep hinside hpC' hpD'
    change (parityBank C A (lift p) b).card ≤ 5 ∧
      (parityBank D A (lift p) b).card ≤ 5 ∧
      (parityBank C A (lift p) b).card + (parityBank D A (lift p) b).card ≤ 6 ∧
      (1 < (parityBank C A (lift p) b).card → (parityBank D A (lift p) b).card ≤ 2) ∧
      (1 < (parityBank D A (lift p) b).card → (parityBank C A (lift p) b).card ≤ 2) at hs
    rw [hrepr C p, hrepr D p] at hs
    obtain ⟨hC, hD, _, hCD', hDC'⟩ := hs
    have hCpos := card_pos.mpr hpC
    have hDpos := card_pos.mpr hpD
    change (bank C p).card + (bank D p).card = 6 at hf
    by_cases hCfive : (bank C p).card = 5
    · exact Or.inl hCfive
    · right
      by_contra hDfive
      have hCsmall := hDC' (by omega)
      have hDsmall := hCD' (by omega)
      omega
  have hmaskDC (V : Finset (Fin 9)) (hV : V ∈ minimumDisplacements D C b 2) : ¬ V ⊆ A :=
    hinside V (by simpa only [minimumDisplacements_swap_two D C b] using hV)
  have hfull (p : Q 4) (hp : p ∈ M) (hf : occ p = 6) :
      mixedBase p ≤ 6 ∧
      (if (bank C p).card = 5 then (R D p).card else (R C p).card) ≤ 3 ∧
      (if (bank C p).card = 5 then (R C p).card else (R D p).card) ≤ 6 := by
    obtain ⟨hpC, hpD⟩ := (mem_filter.mp hp).2
    by_cases hCfive : (bank C p).card = 5
    · simpa only [mixedBase, if_pos hf, if_pos hCfive] using
        hfullBounds C D p hp hsepDC hmaskDC hc hregC hregD hstayC hCfive hpD
    · have hDfive := (hshape p hp hf).resolve_left hCfive
      simpa only [mixedBase, if_pos hf, if_neg hCfive] using
        hfullBounds D C p hp hsep hinside hd hregD hregC hstayD hDfive hpC
  have hbase (p : Q 4) (hp : p ∈ M) : mixedBase p ≤ 6 + 12 * (6 - occ p) := by
    by_cases hf : occ p = 6
    · simpa only [hf, Nat.sub_self, Nat.mul_zero, Nat.add_zero] using (hfull p hp hf).1
    · obtain ⟨hpC, hpD⟩ := (mem_filter.mp hp).2
      have hn : (parityBank U A (lift p) b).card = occ p := by rw [hrepr, hsumOcc]
      have hcap := hoccCap p hp
      have hbound := hsmall (lift p) (by rwa [hrepr]) (by rwa [hrepr])
        (by rw [hn]; omega)
      rw [hn] at hbound
      simpa only [mixedBase, if_neg hf] using
        (htransBound U p hp (fun _ _ _ h => h)).trans hbound

  have hchargeSide (T : Finset (Q 9)) (p : Q 4) (i : Fin 4)
      (hstay : ∀ y ∈ T, ∀ a : Fin 9, BalancedCriticalSpectrum.flip y a ∈ U → BalancedCriticalSpectrum.flip y a ∈ T)
      (hminor : (R T p).card ≤ 3) (hpos : 0 < axisCount T p i) :
      (bank T (BalancedCriticalSpectrum.flip p i)).Nonempty ∧ BalancedCriticalSpectrum.flip p i ∈ P ∧ axisCount T p i ≤ 3 := by
    change 0 < ((R T p).filter (fun y => BalancedCriticalSpectrum.flip y (g i) ∈ L)).card at hpos
    obtain ⟨y, hy⟩ := card_pos.mp hpos
    obtain ⟨hyR, hyL⟩ := mem_filter.mp hy
    have hx := hmemL.mp hyL
    have he := (htransProj y i).trans (congrArg (fun q : Q 4 => BalancedCriticalSpectrum.flip q i) (hmemR.mp hyR).2.2)
    exact ⟨⟨BalancedCriticalSpectrum.flip y (g i), hmemBank.mpr ⟨hstay y (hmemR.mp hyR).1 _ hx.1, hx.2.1, he⟩⟩,
      he ▸ hx.2.2, (card_le_card (filter_subset _ _)).trans hminor⟩
  have hcharge (p : Q 4) (hp : p ∈ M) (hf : occ p = 6) (i : Fin 4)
      (hpos : 0 < minority p i) : BalancedCriticalSpectrum.flip p i ∈ largeExposure ∧ minority p i ≤ 3 := by
    have hminor := (hfull p hp hf).2.1
    by_cases hCfive : (bank C p).card = 5
    · simp only [minority, if_pos hCfive] at hpos ⊢
      rw [if_pos hCfive] at hminor
      obtain ⟨hDbank, hP', hcap⟩ := hchargeSide D p i hstayD hminor hpos
      refine ⟨mem_filter.mpr ⟨hP', i, ?_⟩, hcap⟩
      rw [BalancedCriticalSpectrum.flip_flip]
      exact ⟨hp, Or.inr ⟨hDbank, hCfive⟩⟩
    · simp only [minority, if_neg hCfive] at hpos ⊢
      rw [if_neg hCfive] at hminor
      obtain ⟨hCbank, hP', hcap⟩ := hchargeSide C p i hstayC hminor hpos
      refine ⟨mem_filter.mpr ⟨hP', i, ?_⟩, hcap⟩
      rw [BalancedCriticalSpectrum.flip_flip]
      exact ⟨hp, Or.inl ⟨hCbank, (hshape p hp hf).resolve_left hCfive⟩⟩

  have hLcard : L.card = ∑ p ∈ P, occ p := by
    rw [card_eq_sum_card_fiberwise (f := project) (t := P) (fun x hx => (hmemL.mp hx).2.2)]
    apply sum_congr rfl
    intro p hp
    have hfibre : L.filter (fun x => project x = p) = bank U p := by
      ext y
      simp only [mem_filter, hmemL, hmemBank]
      exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩,
        fun h => ⟨⟨h.1, h.2.1, h.2.2.symm ▸ hp⟩, h.2.2⟩⟩
    rw [hfibre, hsumOcc]
  have hcount : 3 * L.card = ∑ p : Q 4, count U p := by
    rw [Q9PureBankIncidences.three_mul_card_eq_sum_incoming_by_project U L b
      (fun _ hx => (hmemL.mp hx).1) (fun _ hx => (hmemL.mp hx).2.1) hdir project]
    apply sum_congr rfl
    intro p _
    have hR : U.filter (fun y => parity y = !b ∧ project y = p) = R U p := by
      ext y
      simp only [mem_filter, hmemR]
    rw [hR]
  have hsplit (p : Q 4) (hp : p ∈ M) : count U p =
      mixedBase p + (if occ p = 6 then ∑ i : Fin 4, minority p i else 0) := by
    by_cases hf : occ p = 6
    · by_cases hCfive : (bank C p).card = 5
      · simp only [mixedBase, minority, if_pos hf, if_pos hCfive]
        rw [← haxis D p hp, hcountUnion]
      · simp only [mixedBase, minority, if_pos hf, if_neg hCfive]
        rw [← haxis C p hp, hcountUnion, Nat.add_comm]
    · simp only [mixedBase, if_neg hf, Nat.add_zero]
  have hmixedSum : (∑ p ∈ M, count U p) =
      ∑ p ∈ M, (mixedBase p + (if occ p = 6 then ∑ i : Fin 4, minority p i else 0)) :=
    sum_congr rfl hsplit
  have hreceive (i : Fin 4) : Function.Injective (fun p : Q 4 =>
      BalancedCriticalSpectrum.flip p i) :=
    (show Function.Involutive (fun p : Q 4 => BalancedCriticalSpectrum.flip p i)
      from fun p => BalancedCriticalSpectrum.flip_flip p i).injective
  have hdemand : 3 * (∑ p ∈ P, occ p) = ∑ p : Q 4, supply p := by
    rw [← hLcard]
    exact hcount
  have hcapacity (p : Q 4) : occ p + (R U p).card ≤ 17 := by
    have hbal : BalancedCriticalSpectrum.IsBalanced U := by
      refine balanced_union hCD (fun x hx y hy hadj => ?_) hc hd
      change hammingDist x y = 1 at hadj
      have h := hsep x hx y hy
      omega
    have hocc := _root_.FiveCubeBalancedFibreCapacity.parity_banks_card_add_le_seventeen
      U A hA (lift p) b hbal (fun y hy => (hdir y hy).le)
    rw [hrepr, hsumOcc] at hocc
    exact hocc
  have hpure (p : Q 4) (_hp : p ∈ P) : supply p ≤ 3 * (holes p + 1) := by
    have hocc := hcapacity p
    have hslots : (R U p).card ≤ holes p + 1 := by
      dsimp only [holes]
      omega
    exact (hpureDegree p).trans (Nat.mul_le_mul_left 3 hslots)
  have hmixed : (∑ p ∈ M, supply p) ≤ 6 * M.card + 12 * deficit + 12 * largeExposure.card := by
    change (∑ p ∈ M, count U p) ≤ _
    rw [hmixedSum]
    exact _root_.Q9SixPureSupplyArithmetic.sum_mixed_supply_le M largeExposure occ mixedBase
      minority BalancedCriticalSpectrum.flip deficit hdeficit hbase hreceive hcharge
  have hempty (p : Q 4) (hp : p ∈ Z) : supply p ≤ 48 ∧
      (2 ≤ (univ.filter fun i : Fin 4 => BalancedCriticalSpectrum.flip p i ∈ M).card →
        supply p ≤ 32) := by
    have hpP : p ∉ P := fun h => (mem_sdiff.mp hp).2 (mem_union_left M h)
    have hslots : (R U p).card ≤ 16 := by
      have hsub : R U p ⊆ parityBank univ A (lift p) (!b) := by
        intro y hy
        obtain ⟨_, hyF, hyb⟩ := mem_parityBank.mp hy
        exact mem_parityBank.mpr ⟨mem_univ _, hyF, hyb⟩
      exact (card_le_card hsub).trans_eq (five_axis_parity_fibre_card e (lift p) (!b))
    refine ⟨(hpureDegree p).trans (Nat.mul_le_mul_left 3 hslots), ?_⟩
    intro htwo
    let outside := (univ : Finset (Fin 4)).filter
      (fun i => BalancedCriticalSpectrum.flip p i ∉ M)
    have houtside : outside.card ≤ 2 := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4)))
        (fun i => BalancedCriticalSpectrum.flip p i ∈ M)
      rw [card_univ, Fintype.card_fin] at h
      change (univ.filter fun i : Fin 4 => BalancedCriticalSpectrum.flip p i ∈ M).card +
        outside.card = 4 at h
      omega
    have hpoint (y : Q 9) (hy : y ∈ R U p) : incoming L y ≤ 2 := by
      have hsub : directions L y ⊆ outside.map g := by
        intro a ha
        have hx := hmemL.mp ((mem_directions L y a).mp ha)
        have hyProj := (hmemR.mp hy).2.2
        have haFree : a ∉ A := by
          intro haA
          exact hpP ((hfreeProj y haA).trans hyProj ▸ hx.2.2)
        obtain ⟨i, rfl⟩ := (hcover a).mp haFree
        have hprojFlip := (htransProj y i).trans
          (congrArg (fun q : Q 4 => BalancedCriticalSpectrum.flip q i) hyProj)
        have hn : BalancedCriticalSpectrum.flip p i ∉ M :=
          fun hm => disjoint_left.mp hdis (hprojFlip ▸ hx.2.2) hm
        exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hn⟩, rfl⟩
      change (directions L y).card ≤ 2
      exact (card_le_card hsub).trans (by rwa [card_map])
    exact (hcountBySlots p 2 hpoint).trans (Nat.mul_le_mul_left 2 hslots)
  have hfullCapacity (p : Q 4) (hp : p ∈ M) (hf : occ p = 6) :
      occ p + (R U p).card ≤ 15 := by
    rw [hRUnion, card_union_of_disjoint (hRDisjoint p)]
    have h := (hfull p hp hf).2
    by_cases hC : (bank C p).card = 5
    · simp only [if_pos hC] at h
      omega
    · simp only [if_neg hC] at h
      omega
  have htotalCapacity (hspace : P ∪ M = univ) :
      C.card + D.card ≤ 17 * P.card + 15 * M.card + 2 * deficit := by
    have htotal : U.card = ∑ p : Q 4, (occ p + (R U p).card) := by
      rw [card_eq_sum_card_fiberwise (f := project) (fun _ _ => mem_univ _)]
      apply sum_congr rfl
      intro p _
      have hchosen : ((U.filter (fun x => project x = p)).filter
          (fun x => parity x = b)).card = occ p := by
        rw [← hsumOcc p]
        congr 1
        ext x
        simp only [bank, mem_filter]
        tauto
      have hopposite : ((U.filter (fun x => project x = p)).filter
          (fun x => ¬ parity x = b)) = R U p := by
        ext x
        simp only [mem_filter, hmemR]
        have he : (¬ parity x = b) ↔ parity x = !b := by
          cases b <;> cases parity x <;> decide
        rw [he]
        tauto
      rw [← hchosen, ← hopposite]
      exact (card_filter_add_card_filter_not (fun x => parity x = b)).symm
    have hpureCap : (∑ p ∈ P, (occ p + (R U p).card)) ≤ 17 * P.card := by
      calc
        _ ≤ ∑ _p ∈ P, (17 : ℕ) := sum_le_sum (fun p _ => hcapacity p)
        _ = _ := by simp [Nat.mul_comm]
    have hmixedCap : (∑ p ∈ M, (occ p + (R U p).card)) ≤ 15 * M.card + 2 * deficit := by
      calc
        _ ≤ ∑ p ∈ M, (15 + 2 * (6 - occ p)) := by
          apply sum_le_sum
          intro p hp
          by_cases hf : occ p = 6
          · simpa [hf] using hfullCapacity p hp hf
          · have ha := hoccCap p hp
            have hb := hcapacity p
            omega
        _ = _ := by
          simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← mul_sum, hdeficit]
          rw [Nat.mul_comm M.card 15]
    rw [← hspace, sum_union hdis] at htotal
    have hcard : U.card = C.card + D.card := card_union_of_disjoint hCD
    omega
  refine ⟨hdemand, hpure, hmixed, hempty, ?_, htotalCapacity⟩
  intro I hInterior hline hexposed hexceptional
  have hI : I ⊆ P := hInterior.trans (filter_subset _ _)
  have hAexposed : largeExposure ⊆ P \ I := by
    intro p hp
    obtain ⟨hpP, ⟨i, hi, _⟩⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨hpP, fun hpI => (mem_filter.mp (hInterior hpI)).2 ⟨i, hi⟩⟩
  have hZdisjoint : Disjoint (P ∪ M) Z := disjoint_sdiff
  have hspace : (P ∪ M) ∪ Z = univ := union_sdiff_of_subset (subset_univ _)
  have hpartition : 3 * L.card =
      (∑ p ∈ P, count U p) +
        (∑ p ∈ M, (mixedBase p + (if occ p = 6 then ∑ i : Fin 4, minority p i else 0))) +
        (∑ p ∈ Z, count U p) := by
    rw [hcount, ← hspace, sum_union hZdisjoint, sum_union hdis, hmixedSum]
  have hcap := _root_.Q9SixPureSupplyArithmetic.sum_supply_add_exposure_le
    P M I largeExposure hI hAexposed holes edges (fun p => (R U p).card) occ (count U)
    mixedBase minority BalancedCriticalSpectrum.flip deficit hdeficit
    (fun p _ => hpureDegree p) (fun p _ => hpureParity p)
    hline hexposed hexceptional hbase
    hreceive hcharge
  change 3 * (∑ p ∈ P, occ p) + 6 * (P.card - I.card) ≤
    6 * (∑ p ∈ P, holes p) + 6 * M.card + 12 * deficit + (∑ p ∈ Z, count U p)
  rw [← hLcard, hpartition]
  omega

open Classical in
/-- The six pure fibres and ten mixed fibres cannot supply the actual pure-bank demand. -/
theorem no_six_pure {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k)
    (lift : Q 4 → Q 9) (hproj : ∀ p, (fun i => lift p (g i)) = p)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ V ∈ minimumDisplacements C D b 2, ¬ V ⊆ univ.map e)
    (hc : BalancedCriticalSpectrum.IsBalanced C) (hd : BalancedCriticalSpectrum.IsBalanced D)
    (hregC : ∀ x ∈ C, (directions C x).card = 3)
    (hregD : ∀ x ∈ D, (directions D x).card = 3)
    (deficit loss : ℕ) :
    let project (x : Q 9) : Q 4 := fun i => x (g i)
    let bank (S : Finset (Q 9)) (p : Q 4) :=
      (S.filter (fun x => parity x = b)).filter (fun x => project x = p)
    let M := univ.filter (fun p => (bank C p).Nonempty ∧ (bank D p).Nonempty)
    let P := univ.filter (fun p => ((bank C p).Nonempty ∧ bank D p = ∅) ∨
      (bank C p = ∅ ∧ (bank D p).Nonempty))
    let largeExposure := P.filter (fun p => ∃ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ M ∧
      (((bank C p).Nonempty ∧ (bank D (BalancedCriticalSpectrum.flip p i)).card = 5) ∨
        ((bank D p).Nonempty ∧ (bank C (BalancedCriticalSpectrum.flip p i)).card = 5)))
    let A := univ.map e
    let occ (p : Q 4) := (bank C p).card + (bank D p).card
    let edges (p : Q 4) := (freeEdges C (bank C p) A).card + (freeEdges D (bank D p) A).card
    let holes (p : Q 4) := 16 - occ p
    let U := C ∪ D
    Disjoint P M → P ∪ M = univ → P.card = 6 → M.card = 10 →
    (∑ p ∈ P, holes p) = 27 - deficit →
    (∑ p ∈ P, occ p) = 69 + deficit →
    (∑ p ∈ M, (6 - occ p)) = deficit →
    5 * deficit + loss + 21 * largeExposure.card ≤ 34 →
    (∀ p ∈ P, edges p + 6 ≤ 5 * holes p) →
    (∀ p ∈ largeExposure, edges p + 27 ≤ 5 * holes p) →
    (∀ p ∈ M, occ p ≤ 6) →
    (∀ z : Q 9, (parityBank C A z b).Nonempty → (parityBank D A z b).Nonempty →
      (parityBank U A z b).card ≤ 5 →
      transverseDegree U (parityBank U A z (!b)) g ≤
        6 + 12 * (6 - (parityBank U A z b).card)) →
    False := by
  intro project bank M P largeExposure A occ edges holes U
  intro hdis hspace hP hM hholes hoccPure hdeficit hweighted hexposed hexceptional hoccCap hsmall
  obtain ⟨_, _, _, _, hcap, _⟩ :=
    incoming_bounds b e g hcover lift hproj hsep hinside hc hd hregC hregD deficit
      hdis hdeficit hoccCap hsmall
  have h := hcap ∅ (empty_subset _)
    (fun p hp => (notMem_empty p hp).elim) (fun p hp _ => hexposed p hp) hexceptional
  have hZ : univ \ (P ∪ M) = (∅ : Finset (Q 4)) := by rw [hspace, Finset.sdiff_self]
  rw [hZ, sum_empty, add_zero, card_empty, Nat.sub_zero, hP, hM, hholes, hoccPure] at h
  omega

end Q9SixPureEndpointSupply
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
