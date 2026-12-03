/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9SmallMixedSupply
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: Underfilled mixed fibres supply at most six transverse incidences plus twelve per deficit. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourMixedSlack
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneFourMixedSlack
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OppositeFibreSlots
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBankLift

/-! The opposite-parity transverse supply of an underfilled mixed Q9 fibre. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SmallMixedSupply

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q flip flip_adj)
open BalancedCubeComponentBoundary (directions mem_directions flip_injective)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (sameFibre freeEdges)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9FibreTransverseDegree (parityBank transverseDegree transverseDegree_add_freeEdges)
open Q9MixedOppositeBank (Q5 neighborCount)
open CubicContactDistance (hamming_flip_of_ne)
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private flip_same_fibre five_axis_cross_distance mixed_five_axis_fibre_shape from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private even_diff_of_parity_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.HuangUnitSupportGap

/-- A mixed five-axis fibre with no realized internal distance-two contact
has opposite-parity transverse supply at most `6 + 12 * (6 - n)` when its
chosen occupancy `n` is at most five. The two nonempty chosen banks give
`2 ≤ n`. -/
theorem small_mixed_transverseDegree_le {C D : Finset (Q 9)}
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j) (z : Q 9) (b : Bool)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hregC : ∀ x ∈ C, (directions C x).card = 3)
    (hregD : ∀ x ∈ D, (directions D x).card = 3) :
    let A := univ.map e
    let U := C ∪ D
    let n := (parityBank U A z b).card
    (parityBank C A z b).Nonempty → (parityBank D A z b).Nonempty → n ≤ 5 →
    transverseDegree U (parityBank U A z (!b)) g ≤ 6 + 12 * (6 - n) := by
  classical
  intro A U n hC hD hn
  have hstayC {x : Q 9} (hx : x ∈ C) (i : Fin 9) :
      flip x i ∈ U ↔ flip x i ∈ C := by
    refine ⟨fun h => (mem_union.mp h).resolve_right ?_, mem_union_left D⟩
    intro hy
    have h := hsep x hx (flip x i) hy
    rw [flip_adj] at h
    omega
  have hstayD {x : Q 9} (hx : x ∈ D) (i : Fin 9) :
      flip x i ∈ U ↔ flip x i ∈ D := by
    refine ⟨fun h => (mem_union.mp h).resolve_left ?_, mem_union_right C⟩
    intro hy
    have h := hsep (flip x i) hy x hx
    rw [hammingDist_comm, flip_adj] at h
    omega
  have hbankUnion (c : Bool) :
      parityBank U A z c = parityBank C A z c ∪ parityBank D A z c := by
    ext x
    simp only [U, mem_parityBank, mem_union]
    tauto
  have hbankDisjoint (c : Bool) :
      Disjoint (parityBank C A z c) (parityBank D A z c) := by
    apply disjoint_left.mpr
    intro x hx hy
    have h := hsep x (mem_parityBank.mp hx).1 x (mem_parityBank.mp hy).1
    simp at h
  have hocc : n = (parityBank C A z b).card + (parityBank D A z b).card := by
    dsimp only [n]
    rw [hbankUnion, card_union_of_disjoint (hbankDisjoint b)]

  -- For the two small occupancies, apply the slot bound to the whole cubic union.
  by_cases hsmall : n ≤ 3
  · have hregU : ∀ x ∈ U, (directions U x).card = 3 := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · have he : directions U x = directions C x := by
          ext i
          simpa only [mem_directions] using hstayC hx i
        rw [he, hregC x hx]
      · have he : directions U x = directions D x := by
          ext i
          simpa only [mem_directions] using hstayD hx i
        rw [he, hregD x hx]
    have hchosen : (parityBank U A z b).Nonempty := by
      obtain ⟨x, hx⟩ := hC
      rw [hbankUnion]
      exact ⟨x, mem_union_left _ hx⟩
    have hslots := Q9OppositeFibreSlots.opposite_bank_card_le_fourteen U e z b
      (fun x hx => (hregU x hx).le) hchosen
    have hdegree := transverseDegree_add_freeEdges U hregU e g hcover z (!b)
    change (parityBank U A z (!b)).card ≤ 14 at hslots
    change transverseDegree U (parityBank U A z (!b)) g +
      (freeEdges U (parityBank U A z (!b)) A).card = 3 * (parityBank U A z (!b)).card at hdegree
    omega

  have htransverse :
      transverseDegree U (parityBank U A z (!b)) g =
        transverseDegree C (parityBank C A z (!b)) g +
        transverseDegree D (parityBank D A z (!b)) g := by
    rw [transverseDegree, transverseDegree, transverseDegree, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hbankUnion, filter_union, card_union_of_disjoint
      (disjoint_filter_filter (hbankDisjoint (!b)))]
    rw [filter_congr (fun x hx => hstayC (mem_parityBank.mp hx).1 (g i)),
      filter_congr (fun x hx => hstayD (mem_parityBank.mp hx).1 (g i))]

  -- Project onto the free coordinates as in Q9MixedOppositeBankLift.
  let project (u : Q 9) : Q5 := u ∘ e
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
  have hproject : Set.InjOn project {u | sameFibre A z u} := by
    intro u hu v hv he
    exact hammingDist_eq_zero.mp ((hdist hu hv).symm.trans (he ▸ hammingDist_self _))
  let P (S : Finset (Q 9)) (c : Bool) := (parityBank S A z c).image project
  have hbankInj (S : Finset (Q 9)) (c : Bool) : Set.InjOn project (parityBank S A z c) :=
    fun _ hu _ hv => hproject (mem_parityBank.mp hu).2.1 (mem_parityBank.mp hv).2.1
  have hcard (S : Finset (Q 9)) (c : Bool) : (P S c).card = (parityBank S A z c).card :=
    card_image_of_injOn (hbankInj S c)
  let freeDegree (S : Finset (Q 9)) (u : Q 9) := (A.filter fun j => flip u j ∈ S).card
  have hneighbors (S : Finset (Q 9)) (c : Bool) {u : Q 9} (hu : u ∈ parityBank S A z c) :
      freeDegree S u = neighborCount (P S (!c)) (project u) := by
    obtain ⟨_, huF, huc⟩ := mem_parityBank.mp hu
    have hflipF {j : Fin 9} (hj : j ∈ A) : sameFibre A z (flip u j) :=
      fun i hi => (flip_same_fibre hj i hi).trans (huF i hi)
    unfold freeDegree neighborCount
    apply card_bij (fun j _ => project (flip u j))
    · intro j hj
      obtain ⟨hjA, hjS⟩ := mem_filter.mp hj
      have hbank : flip u j ∈ parityBank S A z (!c) :=
        mem_parityBank.mpr ⟨hjS, hflipF hjA, by rw [parity_flip, huc]⟩
      exact mem_filter.mpr
        ⟨mem_image_of_mem _ hbank, (hdist huF (hflipF hjA)).trans (flip_adj u j)⟩
    · intro j hj k hk he
      exact flip_injective u
        (hproject (hflipF (mem_filter.mp hj).1) (hflipF (mem_filter.mp hk).1) he)
    · intro v hv
      obtain ⟨hvP, hvadj⟩ := mem_filter.mp hv
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hvP
      obtain ⟨hyS, hyF, _⟩ := mem_parityBank.mp hy
      have hadj := (hdist huF hyF).symm.trans hvadj
      have hne : u ≠ y := hammingDist_ne_zero.mp (by rw [hadj]; decide)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hjA : j ∈ A := by
        by_contra hnA
        exact hj ((huF j hnA).trans (hyF j hnA).symm)
      have hflip := hamming_flip_of_ne hj
      have hyflip : flip u j = y := hammingDist_eq_zero.mp (by omega)
      exact ⟨j, mem_filter.mpr ⟨hjA, hyflip.symm ▸ hyS⟩, congrArg project hyflip⟩
  have hfree_le (S : Finset (Q 9)) (hreg : ∀ x ∈ S, (directions S x).card = 3)
      {u : Q 9} (hu : u ∈ S) : freeDegree S u ≤ 3 := by
    rw [← hreg u hu]
    exact card_le_card fun j hj => (mem_directions S u j).mpr (mem_filter.mp hj).2
  have hdegree (S : Finset (Q 9)) (hreg : ∀ x ∈ S, (directions S x).card = 3)
      (c : Bool) : ∀ v ∈ P S c, neighborCount (P S (!c)) v ≤ 3 := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    rw [← hneighbors S c hu]
    exact hfree_le S hreg (mem_parityBank.mp hu).1
  have hslack (S : Finset (Q 9)) (hreg : ∀ x ∈ S, (directions S x).card = 3) :
      transverseDegree S (parityBank S A z (!b)) g =
        ∑ r ∈ P S (!b), (3 - neighborCount (P S b) r) := by
    have htotal := transverseDegree_add_freeEdges S hreg e g hcover z (!b)
    let R := parityBank S A z (!b)
    have hfree : (freeEdges S R A).card = ∑ u ∈ R, freeDegree S u := by
      simp only [freeEdges, freeDegree, card_filter, product_eq_sprod, sum_product]
    change transverseDegree S R g + (freeEdges S R A).card = 3 * R.card at htotal
    rw [hfree] at htotal
    change _ = ∑ r ∈ R.image project, (3 - neighborCount (P S b) r)
    rw [sum_image (hbankInj S (!b))]
    change transverseDegree S R g = _
    have hsum : (∑ u ∈ R, (3 - neighborCount (P S b) (project u))) +
        (∑ u ∈ R, freeDegree S u) = 3 * R.card := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _u ∈ R, (3 : ℕ) := by
          apply sum_congr rfl
          intro u hu
          rw [← Bool.not_not b, ← hneighbors S (!b) hu]
          exact Nat.sub_add_cancel (hfree_le S hreg (mem_parityBank.mp hu).1)
        _ = _ := by simp [Nat.mul_comm]
    exact Nat.add_right_cancel (htotal.trans hsum.symm)

  have hcross : ∀ u ∈ P C b, ∀ v ∈ P D b, hammingDist u v = 4 := by
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    obtain ⟨hxC, hxF, hxb⟩ := mem_parityBank.mp hx
    obtain ⟨hyD, hyF, hyb⟩ := mem_parityBank.mp hy
    rw [hdist hxF hyF]
    exact five_axis_cross_distance b z A (by simp [A]) hsep hmask hxC hyD hxb hyb hxF hyF
  have hodd : ∀ u ∈ P C b ∪ P D b, ∀ r ∈ P C (!b) ∪ P D (!b),
      Odd (hammingDist u r) := by
    intro u hu r hr
    rw [← image_union] at hu hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hr
    rw [← hbankUnion] at hx hy
    obtain ⟨_, hxF, hxb⟩ := mem_parityBank.mp hx
    obtain ⟨_, hyF, hyb⟩ := mem_parityBank.mp hy
    rw [hdist hxF hyF, hammingDist_comm x y]
    have hne : y ≠ x := by
      intro he
      rw [he, hxb] at hyb
      cases b <;> contradiction
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have heven : Even (hammingDist (flip y j) x) := by
      apply even_diff_of_parity_eq
      change parity (flip y j) = parity x
      rw [parity_flip, hyb, Bool.not_not, hxb]
    rw [← hamming_flip_of_ne hj]
    exact heven.add_odd odd_one
  have hsepP : ∀ u ∈ P C b ∪ P C (!b), ∀ v ∈ P D b ∪ P D (!b),
      2 ≤ hammingDist u v := by
    intro u hu v hv
    rw [← image_union] at hu hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    have hx' : x ∈ C ∧ sameFibre A z x :=
      (mem_union.mp hx).elim (fun h => ⟨(mem_parityBank.mp h).1, (mem_parityBank.mp h).2.1⟩)
        (fun h => ⟨(mem_parityBank.mp h).1, (mem_parityBank.mp h).2.1⟩)
    have hy' : y ∈ D ∧ sameFibre A z y :=
      (mem_union.mp hy).elim (fun h => ⟨(mem_parityBank.mp h).1, (mem_parityBank.mp h).2.1⟩)
        (fun h => ⟨(mem_parityBank.mp h).1, (mem_parityBank.mp h).2.1⟩)
    rw [hdist hx'.2 hy'.2]
    exact hsep x hx'.1 y hy'.1
  have hoccP : (P C b).card + (P D b).card = n := by rw [hcard, hcard, hocc]
  have hdegreeC := hdegree C hregC b
  have hdegreeD := hdegree D hregD b
  rw [htransverse, hslack C hregC, hslack D hregD]
  by_cases hfour : n = 4
  · have h := Q9FourMixedSlack.four_mixed_slack_le_thirty
      (P C b) (P D b) (P C (!b)) (P D (!b)) (hC.image _) (hD.image _)
      (hoccP.trans hfour) hcross hodd hsepP hdegreeC hdegreeD
    omega
  · have hfive : n = 5 := by omega
    have hshape := mixed_five_axis_fibre_shape b z e hsep hmask hC hD
    have hsmallPair : 1 < (P C b).card → (P D b).card ≤ 2 := by
      rw [hcard, hcard]
      exact hshape.2.2.2.1
    have hsmallPair' : 1 < (P D b).card → (P C b).card ≤ 2 := by
      rw [hcard, hcard]
      exact hshape.2.2.2.2
    have hCpos := card_pos.mpr (hC.image project)
    have hDpos := card_pos.mpr (hD.image project)
    change 0 < (P C b).card at hCpos
    change 0 < (P D b).card at hDpos
    rw [hfive]
    change _ ≤ 18
    by_cases hC1 : (P C b).card = 1
    · have hD4 : (P D b).card = 4 := by omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hC1
      have hxC : x ∈ P C b := by rw [hx]; exact mem_singleton_self x
      rw [hx]
      exact Q9OneFourMixedSlack.one_four_mixed_slack_le_eighteen x (P D b)
        (P C (!b)) (P D (!b)) hD4 (hcross x hxC) (hodd x (mem_union_left _ hxC))
        (by simpa only [hx, singleton_union] using hsepP)
        (hdegreeC x hxC) hdegreeD (by simpa only [Bool.not_not] using hdegree D hregD (!b))
    · have hCmore : 1 < (P C b).card := by omega
      have hDle : (P D b).card ≤ 2 := hsmallPair hCmore
      have hD1 : (P D b).card = 1 := by
        by_contra hDne
        have hDmore : 1 < (P D b).card := by omega
        have hCle : (P C b).card ≤ 2 := hsmallPair' hDmore
        omega
      have hC4 : (P C b).card = 4 := by omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hD1
      have hxD : x ∈ P D b := by rw [hx]; exact mem_singleton_self x
      rw [hx, Nat.add_comm]
      exact Q9OneFourMixedSlack.one_four_mixed_slack_le_eighteen x (P C b)
        (P D (!b)) (P C (!b)) hC4 (fun y hy => (hammingDist_comm x y).trans (hcross y hy x hxD))
        (fun r hr => hodd x (mem_union_right _ hxD) r (by rwa [union_comm]))
        (by
          intro u hu v hv
          rw [hammingDist_comm]
          exact hsepP v hv u (by simpa only [hx, singleton_union] using hu))
        (hdegreeD x hxD) hdegreeC (by simpa only [Bool.not_not] using hdegree C hregC (!b))

end Q9SmallMixedSupply
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
