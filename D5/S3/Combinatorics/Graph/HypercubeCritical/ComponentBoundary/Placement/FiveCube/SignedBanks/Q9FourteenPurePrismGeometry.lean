/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPurePrismGeometry
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mixed prism source banks force the three local receiver bounds. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPurePrismIncidence
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCandidate
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9Case14ReceiverCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCase14Mixed

/-! Apply the prism incidence obstruction to the geometric case. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPurePrismGeometry

open Finset
open BalancedCriticalSpectrum (Q)
open Q9FourteenPureCandidate (Candidate)
open Q9FourteenPurePrismIncidence (pureColours)
open Q9FourteenPureIncidenceRows (support)
open Q9ChosenBankTransport (chosenSupport transverse maskWord)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9TransverseEdgeProfile (bank bank_eq_parityBank mem_bank)
open Q9Case14ReceiverCapacity (normalizedBank case14_receiver_banks_le_fifteen)
open private freeAxis freeAxis_cover from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AnyTransverseStar
open private mixed_five_axis_fibre_shape from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private leaves_sync red blue n from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPurePrismIncidence

private theorem maskWord_eq : ∀ p : Mask, maskWord p = cubeMask p := by decide

private theorem bank_nonempty {S : Finset (Q 9)} {P : Finset Mask}
    (hS : chosenSupport S false = P.map cubeMask.toEmbedding) {p : Mask} (hp : p ∈ P) :
    (bank S transverse false (cubeMask p)).Nonempty := by
  have hm : cubeMask p ∈ chosenSupport S false := by simp [hS, hp]
  classical
  simpa only [chosenSupport, mem_filter, mem_univ, true_and] using hm

open Classical in
private theorem bank_population (S : Finset (Q 9)) (p : Mask) :
    (normalizedBank S p).card =
      (bank S transverse false (cubeMask p)).card + (bank S transverse true (cubeMask p)).card := by
  have he : normalizedBank S p =
      bank S transverse false (cubeMask p) ∪ bank S transverse true (cubeMask p) := by
    ext x
    rw [normalizedBank, maskWord_eq]
    simp only [mem_filter, mem_union, mem_bank]
    cases Q9IsotropicHuang.parity x <;> simp <;> tauto
  rw [he, card_union_of_disjoint]
  exact disjoint_left.mpr (fun x hx hy => by
    have he := (mem_bank.mp hx).2.1.symm.trans (mem_bank.mp hy).2.1
    cases he)

open Classical in
private theorem mixed_shape {R B : Finset (Q 9)} (h : Candidate R B) (p : Mask)
    (hR : (bank R transverse false (cubeMask p)).Nonempty)
    (hB : (bank B transverse false (cubeMask p)).Nonempty) :
    (1 < (bank R transverse false (cubeMask p)).card →
      (bank B transverse false (cubeMask p)).card ≤ 2) ∧
    (1 < (bank B transverse false (cubeMask p)).card →
      (bank R transverse false (cubeMask p)).card ≤ 2) := by
  obtain ⟨z, hz⟩ := hR
  have hproj := (mem_bank.mp hz).2.2
  have hfree : (univ.map freeAxis : Finset (Fin 9)) = {0, 1, 2, 3, 4} := by decide
  have hc S := bank_eq_parityBank S transverse freeAxis freeAxis_cover false (cubeMask p) hproj
  have hshape := mixed_five_axis_fibre_shape false z freeAxis h.sep
    (by simpa only [hfree] using h.inside)
  change (Q9FibreTransverseDegree.parityBank R (univ.map freeAxis) z false).Nonempty →
    (Q9FibreTransverseDegree.parityBank B (univ.map freeAxis) z false).Nonempty → _ at hshape
  let L := Q9FibreTransverseDegree.parityBank R (univ.map freeAxis) z false
  let U := Q9FibreTransverseDegree.parityBank B (univ.map freeAxis) z false
  have hL : L.Nonempty := by
    rw [show L = _ from (hc R).symm]
    exact ⟨z, hz⟩
  have hU : U.Nonempty := by
    rw [show U = _ from (hc B).symm]
    exact hB
  have bound : (1 < L.card → U.card ≤ 2) ∧ (1 < U.card → L.card ≤ 2) :=
    (hshape hL hU).2.2.2
  simpa only [L, U, ← hc R, ← hc B] using bound

open Classical in
/-- Four mixed-bank cardinality bounds complete the prism contradiction.
The sharper bounds on adjacent receivers follow from the projected cube geometry. -/
private theorem excludes_of_mixed_bounds {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false = (support pureColours ∅ false).map cubeMask.toEmbedding)
    (hB : chosenSupport B false = (support pureColours ∅ true).map cubeMask.toEmbedding)
    (hr₀ : (normalizedBank R 0).card ≤ 12) (hr₃ : (normalizedBank R 3).card ≤ 12)
    (hb₀ : (normalizedBank B 0).card ≤ 12) (hb₃ : (normalizedBank B 3).card ≤ 12) : False := by
  have hpure : ∀ c p, p ∈ pureColours c ↔
      p ∈ support pureColours ∅ c ∧ p ∉ support pureColours ∅ (!c) := by decide +kernel
  have hempty : ∀ p, p ∈ (∅ : Finset Mask) ↔
      p ∉ support pureColours ∅ false ∧ p ∉ support pureColours ∅ true := by decide +kernel
  obtain ⟨ha, he⟩ := h.profile hpure hempty hR hB
  have hshape := mixed_shape h 0 (bank_nonempty hR (by decide +kernel))
    (bank_nonempty hB (by decide +kernel))
  simp only [bank_population] at hr₀ hr₃ hb₀ hb₃
  refine Q9FourteenPurePrismIncidence.excludes ha he hr₀ hr₃ hb₀ hb₃ hshape.1 hshape.2 ?_
  intro hFull₀ _
  have hFull₃ := (leaves_sync he).1.symm.trans hFull₀
  change (bank R transverse false (cubeMask 0)).card = 5 at hFull₀
  change (bank R transverse false (cubeMask 3)).card = 5 at hFull₃
  obtain ⟨z₀, hz₀⟩ := bank_nonempty hB (p := 0) (by decide +kernel)
  obtain ⟨z₃, hz₃⟩ := bank_nonempty hB (p := 3) (by decide +kernel)
  have hReceiver := case14_receiver_banks_le_fifteen false z₀ z₃
    (by simpa only [maskWord_eq] using hz₀) (by simpa only [maskWord_eq] using hz₃)
    (by simpa only [maskWord_eq] using hFull₀) (by simpa only [maskWord_eq] using hFull₃)
    h.sep h.inside (fun i _ => h.missing i) h.regularB
  simp only [bank_population] at hReceiver
  exact hReceiver

/-- The red chosen support is a prism over a three-leaf star. Its central
degree budget and the opposite colour's local receiver capacities are incompatible. -/
theorem excludes {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false =
      ({0, 1, 3, 4, 5, 7, 9, 13} : Finset Mask).map cubeMask.toEmbedding)
    (hB : chosenSupport B false =
      ({0, 2, 3, 6, 8, 10, 11, 12, 14, 15} : Finset Mask).map cubeMask.toEmbedding) : False := by
  obtain ⟨hr₀, hb₀⟩ := Q9FourteenPureCase14Mixed.case14_mixed_banks_le_twelve h hR hB 0 (Or.inl rfl)
  obtain ⟨hr₃, hb₃⟩ := Q9FourteenPureCase14Mixed.case14_mixed_banks_le_twelve h hR hB 3 (Or.inr rfl)
  have hR' : chosenSupport R false = (support pureColours ∅ false).map cubeMask.toEmbedding :=
    (by decide +kernel : ({0, 1, 3, 4, 5, 7, 9, 13} : Finset Mask) = support pureColours ∅ false) ▸ hR
  have hB' : chosenSupport B false = (support pureColours ∅ true).map cubeMask.toEmbedding :=
    (by decide +kernel : ({0, 2, 3, 6, 8, 10, 11, 12, 14, 15} : Finset Mask) =
      support pureColours ∅ true) ▸ hB
  exact excludes_of_mixed_bounds h hR' hB' hr₀ hr₃ hb₀ hb₃

#print axioms excludes

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPurePrismGeometry
