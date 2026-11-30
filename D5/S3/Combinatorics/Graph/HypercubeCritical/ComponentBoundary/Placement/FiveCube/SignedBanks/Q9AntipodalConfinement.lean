/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9AntipodalConfinement
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three incoming directions confine the opposite colour to the antipodal transverse bank. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenSquareOrbitCapacity

/-! Antipodal confinement in standard five-free plus four-transverse coordinates,
from the first theorem in the GPT Pro residual structural analysis. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9AntipodalConfinement

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions)
open Q9IsotropicHuang (parity)
open Q9ChosenBankTransport (lift transverse maskWord chosenSupport mem_chosenSupport_iff)
open Q9ChosenSquareOrbitCapacity (Mask maskFlip maskWord_flip maskParity chosenAt NoChosenContact
  sliceParity maskParity_eq_sliceParity sliceParity_flip sum_le_sixteen_mul_of_pair_bound)
open private flip_lift_free flip_lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

/-- Complement all four transverse bits. -/
def maskAntipode (p : Mask) : Mask := Fin.ofNat 16 (p.val ^^^ 15)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem three_neighbourhoods_of_omitted_axis :
    ∀ (p r : Mask) (k : Fin 4),
      (∃ i : Fin 4, i ≠ k ∧ ∃ j : Fin 4, maskFlip (maskFlip p i) j = r) ↔
        maskParity r = maskParity p ∧ r ≠ maskAntipode p := by
  decide

/-- The union of the open neighbourhoods of any three transverse neighbours of
`p` consists of its transverse parity class with its antipode removed. -/
theorem three_neighbourhoods_iff (p r : Mask) {S : Finset (Fin 4)} (hS : S.card = 3) :
    (∃ i ∈ S, ∃ j : Fin 4, maskFlip (maskFlip p i) j = r) ↔
      maskParity r = maskParity p ∧ r ≠ maskAntipode p := by
  have hc : ((univ : Finset (Fin 4)) \ S).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ S), hS]
    decide
  obtain ⟨k, hk⟩ := card_eq_one.mp hc
  have hmem (i : Fin 4) : i ∈ S ↔ i ≠ k := by
    have hn : i ∉ S ↔ i = k := by
      simpa only [mem_sdiff, mem_univ, true_and, mem_singleton] using
        (show i ∈ (univ : Finset (Fin 4)) \ S ↔ i ∈ ({k} : Finset (Fin 4)) from hk ▸ Iff.rfl)
    simpa only [not_not, ne_eq] using not_congr hn
  simpa only [hmem] using three_neighbourhoods_of_omitted_axis p r k

open Classical in
/-- Every red edge at an opposite-parity point of an unoccupied chosen bank
uses a transverse direction. Cubicity therefore gives exactly three such axes. -/
theorem transverse_directions_card {R : Finset (Q 9)} {b : Bool} {u : Q 5} {p : Mask}
    (hregular : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hx : lift u (maskWord p) ∈ R)
    (hopposite : parity (lift u (maskWord p)) ≠ b)
    (hbank : maskWord p ∉ chosenSupport R b) :
    (univ.filter fun i : Fin 4 => maskFlip p i ∈ chosenAt R b u).card = 3 := by
  let S := univ.filter fun i : Fin 4 => maskFlip p i ∈ chosenAt R b u
  have hchosen (i : Fin 9) : parity (flip (lift u (maskWord p)) i) = b := by
    rw [parity_flip, Bool.eq_not_of_ne hopposite, Bool.not_not]
  have hd : directions R (lift u (maskWord p)) = S.map transverse := by
    ext k
    refine Fin.addCases (m := 5) (n := 4) (motive := fun k => _ ↔ _)
      (fun i => ?_) (fun i => ?_) k
    · have hfree : flip (lift u (maskWord p)) (i.castAdd 4) ∉ R := by
        intro hi
        apply hbank
        refine mem_chosenSupport_iff.mpr ⟨flip u i, ?_, ?_⟩
        · simpa only [flip_lift_free] using hi
        · simpa only [flip_lift_free] using hchosen (i.castAdd 4)
      have hnot : i.castAdd 4 ∉ S.map transverse := by
        intro hi
        obtain ⟨j, _, he⟩ := mem_map.mp hi
        have hv := congrArg Fin.val he
        change 5 + j.val = i.val at hv
        omega
      simp only [mem_directions, hfree, hnot]
    · change transverse i ∈ directions R (lift u (maskWord p)) ↔ transverse i ∈ S.map transverse
      have hpar : parity (lift u (flip (maskWord p) i)) = b := by
        rw [← flip_lift_transverse]
        exact hchosen (transverse i)
      simp [S, mem_directions, chosenAt, hpar, maskWord_flip, flip_lift_transverse]
  simpa only [hd, card_map] using regular_directions R hregular hx

open Classical in
/-- At the matching free slot, any chosen blue mask of the same transverse
parity as an opposite red vertex outside its chosen support is its antipode. -/
theorem eq_antipode_of_chosenAt {R B : Finset (Q 9)} {b : Bool} {u : Q 5} {p r : Mask}
    (hregular : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hcontact : NoChosenContact R B b)
    (hx : lift u (maskWord p) ∈ R)
    (hopposite : parity (lift u (maskWord p)) ≠ b)
    (hbank : maskWord p ∉ chosenSupport R b)
    (hparity : maskParity r = maskParity p)
    (hblue : r ∈ chosenAt B b (flip u 0)) :
    r = maskAntipode p := by
  by_contra hne
  obtain ⟨i, hi, j, rfl⟩ := (three_neighbourhoods_iff p r
    (transverse_directions_card hregular hx hopposite hbank)).mpr ⟨hparity, hne⟩
  exact hcontact u (maskFlip p i) j (mem_filter.mp hi).2 hblue

/-- Free words occupied in the specified ambient-parity half of a bank. -/
def bankSlots (C : Finset (Q 9)) (b : Bool) (p : Mask) : Finset (Q 5) :=
  univ.filter fun u => p ∈ chosenAt C b u

private theorem mem_bankSlots {C : Finset (Q 9)} {b : Bool} {p : Mask} {u : Q 5} :
    u ∈ bankSlots C b p ↔ lift u (maskWord p) ∈ C ∧ parity (lift u (maskWord p)) = b := by
  simp [bankSlots, chosenAt]

private theorem parity_lift_first_free_flip (u : Q 5) (p : Mask) :
    parity (lift (flip u 0) (maskWord p)) = !parity (lift u (maskWord p)) := by
  rw [← flip_lift_free u (maskWord p) 0, parity_flip]

private theorem bankSlots_card_le_sixteen (b : Bool) (p : Mask) :
    (bankSlots univ b p).card ≤ 16 := by
  let f : Q 5 → ℕ := fun u => if parity (lift u (maskWord p)) = b then 1 else 0
  have hpair (u : Q 5) : f u + f (flip u 0) ≤ 1 := by
    dsimp [f]
    rw [parity_lift_first_free_flip]
    cases b <;> cases parity (lift u (maskWord p)) <;> decide
  change (univ.filter fun u => p ∈ chosenAt univ b u).card ≤ 16
  rw [card_filter]
  have hf (u : Q 5) : (if p ∈ chosenAt univ b u then 1 else 0 : ℕ) = f u := by
    simp only [f, chosenAt, mem_filter, mem_univ, true_and]
  simp only [hf]
  simpa only [Nat.mul_one] using sum_le_sixteen_mul_of_pair_bound f 1 hpair

private def firstFreeFlip : Q 5 ≃ Q 5 :=
  ⟨fun u => flip u 0, fun u => flip u 0,
    fun u => BalancedCriticalSpectrum.flip_flip u 0,
    fun u => BalancedCriticalSpectrum.flip_flip u 0⟩

open Classical in
/-- Opposite red slots and chosen blue slots from a non-antipodal bank of the same
transverse parity inject together into one parity half of a bank. -/
theorem bank_card_add_le_sixteen {R B : Finset (Q 9)} {b : Bool} {p r : Mask}
    (hregular : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hcontact : NoChosenContact R B b)
    (hbank : maskWord p ∉ chosenSupport R b)
    (hparity : maskParity r = maskParity p)
    (hne : r ≠ maskAntipode p) :
    (bankSlots R (!b) p).card + (bankSlots B b r).card ≤ 16 := by
  let red := bankSlots R (!b) p
  let blue := (bankSlots B b r).map firstFreeFlip.toEmbedding
  have hblue {u : Q 5} (hu : u ∈ blue) : flip u 0 ∈ bankSlots B b r := by
    obtain ⟨v, hv, hvu⟩ := mem_map.mp hu
    change flip v 0 = u at hvu
    simpa only [← hvu, BalancedCriticalSpectrum.flip_flip] using hv
  have hdisjoint : Disjoint red blue := by
    rw [disjoint_left]
    intro u hu hv
    obtain ⟨huR, hupar⟩ := mem_bankSlots.mp hu
    have hopposite : parity (lift u (maskWord p)) ≠ b := by simp [hupar]
    exact hne (eq_antipode_of_chosenAt hregular hcontact huR hopposite hbank hparity
      (mem_filter.mp (hblue hv)).2)
  have hsub : red ∪ blue ⊆ bankSlots univ (!b) p := by
    intro u hu
    apply mem_bankSlots.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hu with hred | hblue'
    · exact (mem_bankSlots.mp hred).2
    · have hr := (mem_bankSlots.mp (hblue hblue')).2
      rw [parity_lift_first_free_flip] at hr
      have hr' : parity (lift u (maskWord r)) = !b := by
        simpa only [Bool.not_not] using congrArg Bool.not hr
      apply (maskParity_eq_sliceParity (!b) u p).mpr
      rw [← hparity]
      exact (maskParity_eq_sliceParity (!b) u r).mp hr'
  have hcard := (card_le_card hsub).trans (bankSlots_card_le_sixteen (!b) p)
  rwa [card_union_of_disjoint hdisjoint, show red = bankSlots R (!b) p from rfl,
    show blue = (bankSlots B b r).map firstFreeFlip.toEmbedding from rfl, card_map] at hcard

private theorem maskAntipode_injective : Function.Injective maskAntipode := by
  have h : ∀ p : Mask, maskAntipode (maskAntipode p) = p := by decide
  exact Function.Involutive.injective h

set_option maxHeartbeats 1000000 in
private theorem sum_slice_card (C : Finset (Q 9)) (b : Bool) (S : Finset Mask) (e : Q 5 ≃ Q 5) :
    (∑ u : Q 5, (S.filter fun p => p ∈ chosenAt C b (e u)).card) =
      ∑ p ∈ S, (bankSlots C b p).card := by
  calc
    (∑ u : Q 5, (S.filter fun p => p ∈ chosenAt C b (e u)).card) =
        ∑ u : Q 5, ∑ p ∈ S, (if p ∈ chosenAt C b (e u) then 1 else 0) :=
      sum_congr rfl fun u _ => card_filter _ _
    _ = ∑ p ∈ S, ∑ u : Q 5, (if p ∈ chosenAt C b (e u) then 1 else 0) :=
      sum_comm (s := univ) (t := S)
        (f := fun (u : Q 5) p => if p ∈ chosenAt C b (e u) then 1 else 0)
    _ = ∑ p ∈ S, (bankSlots C b p).card := by
      refine sum_congr rfl fun p _ => ?_
      calc
        (∑ u : Q 5, if p ∈ chosenAt C b (e u) then 1 else 0) =
          ∑ u : Q 5, if p ∈ chosenAt C b u then 1 else 0 :=
            Equiv.sum_comp e (fun u => if p ∈ chosenAt C b u then (1 : ℕ) else 0)
        _ = (bankSlots C b p).card :=
          (card_filter (fun u : Q 5 => p ∈ chosenAt C b u) univ).symm

open Classical in
/-- The weighted capacity of two collections of at least two banks each, all
of one transverse parity. At a slot shared by the colours, the entries are
a single antipodal pair. -/
theorem weighted_bank_card_le {R B : Finset (Q 9)} {b t : Bool} {E D : Finset Mask}
    (hregular : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hcontact : NoChosenContact R B b)
    (hbank : ∀ p ∈ E, maskWord p ∉ chosenSupport R b)
    (hEpar : ∀ p ∈ E, maskParity p = t)
    (hDpar : ∀ r ∈ D, maskParity r = t)
    (hE : 2 ≤ E.card) (hD : 2 ≤ D.card) :
    D.card * (∑ p ∈ E, (bankSlots R (!b) p).card) +
      E.card * (∑ r ∈ D, (bankSlots B b r).card) ≤ 16 * (D.card * E.card) := by
  let redAt (u : Q 5) := E.filter fun p => p ∈ chosenAt R (!b) u
  let blueAt (u : Q 5) := D.filter fun r => r ∈ chosenAt B b (flip u 0)
  let f (u : Q 5) := D.card * (redAt u).card + E.card * (blueAt u).card
  have hcross {u : Q 5} {p r : Mask} (hp : p ∈ redAt u) (hr : r ∈ blueAt u) :
      r = maskAntipode p := by
    obtain ⟨hpE, hpR⟩ := mem_filter.mp hp
    obtain ⟨hrD, hrB⟩ := mem_filter.mp hr
    obtain ⟨hx, hpar⟩ := mem_bankSlots.mp (mem_filter.mpr ⟨mem_univ u, hpR⟩)
    exact eq_antipode_of_chosenAt hregular hcontact hx (by simp [hpar]) (hbank p hpE)
      ((hDpar r hrD).trans (hEpar p hpE).symm) hrB
  have hcap (u : Q 5) : f u ≤ D.card * E.card := by
    by_cases hr : (redAt u).Nonempty
    · by_cases hb : (blueAt u).Nonempty
      · obtain ⟨p, hp⟩ := hr
        obtain ⟨r, hr⟩ := hb
        have hred : (redAt u).card ≤ 1 := card_le_one.mpr fun x hx y hy =>
          maskAntipode_injective ((hcross hx hr).symm.trans (hcross hy hr))
        have hblue : (blueAt u).card ≤ 1 := card_le_one.mpr fun x hx y hy =>
          (hcross hp hx).trans (hcross hp hy).symm
        calc
          f u ≤ D.card * 1 + E.card * 1 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hred) (Nat.mul_le_mul_left _ hblue)
          _ ≤ D.card * E.card := by
            obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hE
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hD
            rw [he, hd]
            nlinarith [Nat.zero_le (d * e)]
      · simp only [f, not_nonempty_iff_eq_empty.mp hb, card_empty, Nat.mul_zero, Nat.add_zero]
        exact Nat.mul_le_mul_left _ (card_filter_le _ _)
    · simp only [f, not_nonempty_iff_eq_empty.mp hr, card_empty, Nat.mul_zero, Nat.zero_add]
      rw [Nat.mul_comm D.card E.card]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  have hzero (u : Q 5) (hu : sliceParity b (flip u 0) ≠ t) : f u = 0 := by
    have hred : redAt u = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨hpE, hpR⟩ := mem_filter.mp hp
      have hpar := (mem_bankSlots.mp (mem_filter.mpr ⟨mem_univ u, hpR⟩)).2
      have hflip : parity (lift (flip u 0) (maskWord p)) = b := by
        rw [parity_lift_first_free_flip, hpar, Bool.not_not]
      exact hu (((maskParity_eq_sliceParity b (flip u 0) p).mp hflip).symm.trans (hEpar p hpE))
    have hblue : blueAt u = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr => by
      obtain ⟨hrD, hrB⟩ := mem_filter.mp hr
      have hpar := (mem_bankSlots.mp (mem_filter.mpr ⟨mem_univ (flip u 0), hrB⟩)).2
      exact hu (((maskParity_eq_sliceParity b (flip u 0) r).mp hpar).symm.trans (hDpar r hrD))
    simp [f, hred, hblue]
  have hpair (u : Q 5) : f u + f (flip u 0) ≤ D.card * E.card := by
    by_cases hu : sliceParity b (flip u 0) = t
    · have hu' : sliceParity b (flip (flip u 0) 0) ≠ t := by
        rw [sliceParity_flip, hu]
        simp
      rw [hzero _ hu', Nat.add_zero]
      exact hcap u
    · rw [hzero _ hu, Nat.zero_add]
      exact hcap (flip u 0)
  have hsum := sum_le_sixteen_mul_of_pair_bound f (D.card * E.card) hpair
  change (∑ u : Q 5, (D.card * (redAt u).card + E.card * (blueAt u).card)) ≤ _ at hsum
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  change _ * (∑ u : Q 5, (E.filter fun p => p ∈ chosenAt R (!b) ((Equiv.refl _) u)).card) +
    _ * (∑ u : Q 5, (D.filter fun r => r ∈ chosenAt B b (firstFreeFlip u)).card) ≤ _ at hsum
  rwa [sum_slice_card, sum_slice_card] at hsum

#print axioms three_neighbourhoods_iff
#print axioms transverse_directions_card
#print axioms eq_antipode_of_chosenAt
#print axioms bank_card_add_le_sixteen
#print axioms weighted_bank_card_le

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9AntipodalConfinement
