/- GID: D5/S3/Combinatorics/SetFamilies/ThreeWiseDegree
   generality: G
   mirror-B: default
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/SetFamilies/ThreeWiseDensity, D5/S3/Combinatorics/SetFamilies/SetFamilyFourier]
   utility: none
   digest: A three-wise union family on a nonempty ground set has a point of degree at most 63/736 times the cube size. -/

import D5.S3.Combinatorics.SetFamilies.ThreeWiseDensity
import D5.S3.Combinatorics.SetFamilies.SetFamilyFourier

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace D5.S3.Combinatorics.SetFamilies.ThreeWiseDegree

open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit (Family covering degree unionDeficitAtLeast)
open _root_.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct

private theorem dimension_of_covering {n : ℕ} (hn : 1 ≤ n) {F : Family n}
    (hCover : covering F) (hUnion : unionDeficitAtLeast F 3 1) : 4 ≤ n := by
  classical
  by_contra! hsmall
  have h3 : n ≤ 3 := by omega
  choose A hA using hCover
  let zero : Fin n := ⟨0,by omega⟩
  let B (j : Fin 3) :=
    if hj : j.val < n then A ⟨j.val,hj⟩ else A zero
  have hB (j : Fin 3) : B j∈F := by
    by_cases hj : j.val<n
    · exact (by simpa [B,hj] using (hA ⟨j.val,hj⟩).1)
    · exact (by simpa [B,hj] using (hA zero).1)
  have hFull : univ.biUnion B=univ := by
    apply eq_univ_of_forall
    intro j
    let idx : Fin 3 := ⟨j.val,j.isLt.trans_le h3⟩
    have hidx : idx.val<n := j.isLt
    refine mem_biUnion.mpr ⟨idx,mem_univ _,?_⟩
    simpa [B,hidx,idx] using (hA j).2
  have hDeficit := hUnion B hB
  rw [hFull,card_univ,Fintype.card_fin] at hDeficit
  omega

private theorem degree_bound_of_four_point_hole {n : ℕ} (hn : 4 ≤ n) {F : Family n}
    (h : HasFourPointHole F) : ∃ x : Fin n, 736*degree F x ≤ 63*2^n := by
  obtain ⟨Z,hZ,hF⟩ := h
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < Z.card)
  have hs : (F.filter fun A => x∈A).image (fun A => A.erase x) ⊆ Zᶜ.powerset := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    obtain ⟨haF,hxa⟩ := mem_filter.mp hA
    apply mem_powerset.mpr
    intro b hb
    apply mem_compl.mpr
    intro hbz
    have ⟨hnx,hba⟩ := mem_erase.mp hb
    exact hnx ((card_le_one_iff.mp (hF A haF))
      (mem_inter.mpr ⟨hba,hbz⟩) (mem_inter.mpr ⟨hxa,hx⟩))
  have hinj : Set.InjOn (fun A : Finset (Fin n) => A.erase x) ↑(F.filter fun A => x∈A) := by
    intro A hA B hB he
    change A.erase x = B.erase x at he
    rw [← insert_erase (mem_filter.mp hA).2,← insert_erase (mem_filter.mp hB).2,he]
  have hcard := card_le_card hs
  rw [card_image_of_injOn hinj,card_powerset,card_compl,Fintype.card_fin,hZ] at hcard
  change degree F x ≤ 2^(n-4) at hcard
  have hp : 2^n = (2:ℕ)^(n-4)*16 := by
    conv_lhs => rw [show n=(n-4)+4 by omega,pow_add]
    norm_num
  exact ⟨x,by rw [hp]; omega⟩


theorem three_wise_minimum_degree {n : ℕ} (hn : 1 ≤ n) (F : Family n)
    (hUnion : unionDeficitAtLeast F 3 1) : ∃ x : Fin n, 736*degree F x ≤ 63*2^n := by
  classical
  by_cases hC : covering F
  · let G := subsetClosure F
    have hs : F ⊆ G := subset_subsetClosure F
    have hCover : covering G := by
      intro j
      obtain ⟨A,hA,hj⟩ := hC j
      exact ⟨A,hs hA,hj⟩
    have hD : SubsetClosed G := subsetClosure_closed F
    have hG : CrossOmit 1 (fun _ => G) :=
      subsetClosure_cross (show CrossOmit 1 (fun _ => F) from hUnion)
    have h4 := dimension_of_covering hn hC hUnion
    have hBound : ∃ x : Fin n, 736*degree G x ≤ 63*2^n := by
      rcases density_or_four_point_hole h4 hD hCover hG with hHole | hSize
      · exact degree_bound_of_four_point_hole h4 hHole
      · exact SetFamilyFourier.degree_bound_of_density hn G hD (cross_to_threeWise hG) hSize
    obtain ⟨x,hx⟩ := hBound
    have hMono : degree F x ≤ degree G x :=
      card_le_card (filter_subset_filter (fun A => x ∈ A) hs)
    exact ⟨x,(Nat.mul_le_mul_left 736 hMono).trans hx⟩
  · unfold covering at hC
    push Not at hC
    obtain ⟨x,hx⟩ := hC
    have he : F.filter (fun A => x ∈ A) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      exact hx A (mem_filter.mp hA).1 (mem_filter.mp hA).2
    exact ⟨x,by simp [degree,he]⟩

end D5.S3.Combinatorics.SetFamilies.ThreeWiseDegree
