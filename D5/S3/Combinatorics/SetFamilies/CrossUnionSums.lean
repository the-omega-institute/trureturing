/- GID: D5/S3/Combinatorics/SetFamilies/CrossUnionSums
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complement counting and coordinate sections bound cross-union density sums. -/

import D5.S3.Combinatorics.SetFamilies.CrossUnionDensity

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct

attribute [local simp] zero_mem_insertBit succ_mem_insertBit


theorem crossOne_pair_density {n : ℕ} {G : Fin 3 → CubeFamily n}
    (hG : CrossOmit 1 G) (hn : ∀ j, (G j).Nonempty) {i j : Fin 3} (hij : i≠j) :
    density (G i)+density (G j) ≤ 1 := by
  classical
  choose T hT using hn
  let c : Finset (Fin n) ↪ Finset (Fin n) := ⟨compl,compl_injective⟩
  have hDis : Disjoint (G i) ((G j).map c) := by
    apply disjoint_left.mpr
    intro A hA hM
    obtain ⟨B,hB,he⟩ := mem_map.mp hM
    change Bᶜ=A at he
    subst A
    let F (k : Fin 3) := if k=i then Bᶜ else if k=j then B else T k
    have hF (k : Fin 3) : F k∈G k := by
      by_cases hi : k=i
      · subst k
        simpa [F] using hA
      · by_cases hj : k=j
        · subst k
          simpa [F,hi] using hB
        · simpa [F,hi,hj] using hT k
    have hcover : univ.biUnion F = univ := by
      apply eq_univ_of_forall
      intro z
      by_cases hBz : z∈B
      · exact mem_biUnion.mpr ⟨j,mem_univ _,by simpa [F,hij.symm] using hBz⟩
      · exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [F,hBz]⟩
    have hbad := hG F hF
    simp [hcover] at hbad
  have h := card_le_univ (G i ∪ (G j).map c)
  rw [card_union_of_disjoint hDis,card_map,Fintype.card_finset,Fintype.card_fin] at h
  unfold density
  rw [←add_div, div_le_iff₀ (by positivity),one_mul,←Nat.cast_add]
  exact_mod_cast h

noncomputable def sumDensity {n : ℕ} (G : Fin 3 → CubeFamily n) : ℝ :=
  ∑ j, density (G j)

private theorem crossOne_sum_density {n : ℕ} {G : Fin 3 → CubeFamily n}
    (hG : CrossOmit 1 G) (hn : ∀ j, (G j).Nonempty) : sumDensity G ≤ 3/2 := by
  unfold sumDensity
  rw [Fin.sum_univ_three]
  linarith [crossOne_pair_density hG hn (i := 0) (j := 1) (by decide),
    crossOne_pair_density hG hn (i := 0) (j := 2) (by decide),
    crossOne_pair_density hG hn (i := 1) (j := 2) (by decide)]

def activeIndices {n : ℕ} (G : Fin 3 → CubeFamily (n+1)) : Finset (Fin 3) :=
  deficientIndices 1 G

private theorem active_mem_zero {n : ℕ} {G : Fin 3 → CubeFamily (n+1)} (hR : ∀ j, RightClosed (G j))
    {j : Fin 3} : j∈activeIndices G ↔ 0∈support (G j) :=
  mem_deficientIndices.trans (zero_mem_support_iff (hR j)).symm

theorem slices_nonempty {n : ℕ} {G : Fin 3 → CubeFamily (n+1)}
    (hD : ∀ j, SubsetClosed (G j)) (hR : ∀ j, RightClosed (G j))
    (hn : ∀ j, (G j).Nonempty) {M : Finset (Fin 3)} (hM : M⊆activeIndices G) :
    ∀ j, (sliceFamilies M G j).Nonempty := by
  intro j
  by_cases h : j∈M
  · obtain ⟨A,hA,hAz⟩ := member_of_support ((active_mem_zero hR).mp (hM h))
    have hs : insertBit true (∅ : Finset (Fin n)) ⊆ A := by simp [insertBit,liftSet,hAz]
    exact ⟨∅,by simpa [sliceFamilies,h] using mem_slice.mpr (hD j A hA _ hs)⟩
  · obtain ⟨A,hA⟩ := hn j
    have he := hD j A hA ∅ (empty_subset _)
    have h0 : insertBit false (∅ : Finset (Fin n)) = ∅ := by simp [insertBit,liftSet]
    have hs : (∅ : Finset (Fin n)) ∈ slice false (G j) := mem_slice.mpr (h0.symm ▸ he)
    exact ⟨∅,by simpa [sliceFamilies,h] using hs⟩

private theorem inactive_slice_zero {n : ℕ} {G : Fin 3 → CubeFamily (n+1)} (hR : ∀ j, RightClosed (G j))
    {j : Fin 3} (hj : j∉activeIndices G) :
    density (slice true (G j)) = 0 := by
  have hz : 0∉support (G j) := fun he => hj ((active_mem_zero hR).mpr he)
  simp [density,contains_slice_empty hz]

private theorem slice_false_covering {n : ℕ} {G : Fin 3 → CubeFamily (n+1)}
    (hD : ∀ j, SubsetClosed (G j)) (hR : ∀ j, RightClosed (G j)) {j : Fin 3}
    (hj : j∈activeIndices G) :
    missingSupport (slice false (G j)) < 1 := by
  rw [omit_preserves_full_support (hD j) (hR j) (mem_deficientIndices.mp hj)]
  decide

private theorem two_mul_sumDensity {n : ℕ} (G : Fin 3 → CubeFamily (n+1)) :
    2*sumDensity G = ∑ j, (density (slice false (G j))+density (slice true (G j))) := by
  unfold sumDensity
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [density_slice_add]
  ring

private theorem sumDensity_slices_ge {n : ℕ} {G : Fin 3 → CubeFamily (n+1)}
    (hR : ∀ j, RightClosed (G j)) {M N : Finset (Fin 3)}
    (hDis : Disjoint M N) (hUnion : M∪N=activeIndices G) :
    2*sumDensity G ≤ sumDensity (sliceFamilies M G)+sumDensity (sliceFamilies N G) := by
  rw [two_mul_sumDensity, sumDensity, sumDensity,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hM : j∈M
  · have hN : j∉N := fun hn => (disjoint_left.mp hDis) hM hn
    simp [sliceFamilies,hM,hN,add_comm]
  · by_cases hN : j∈N
    · simp [sliceFamilies,hM,hN]
    · have ha : j∉activeIndices G := by rw [←hUnion]; simp [hM,hN]
      simp [sliceFamilies,hM,hN,inactive_slice_zero hR ha,density_nonneg]

theorem cross_deficit_mono {n t u : ℕ} {G : Fin 3 → CubeFamily n}
    (hle : t≤u) (hG : CrossOmit u G) : CrossOmit t G := by
  intro A hA
  exact (Nat.add_le_add_left hle _).trans (hG A hA)

private theorem sumDensity_partition {n : ℕ} {G : Fin 3 → CubeFamily (n+1)}
    (hR : ∀ j, RightClosed (G j)) {M N : Finset (Fin 3)}
    (hDis : Disjoint M N) (hUnion : M∪N=activeIndices G) :
    sumDensity (sliceFamilies M G)+sumDensity (sliceFamilies N G) =
      2*sumDensity G + ∑ j, if j∈activeIndices G then 0 else density (slice false (G j)) := by
  rw [two_mul_sumDensity, sumDensity, sumDensity,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hM : j∈M
  · have hN : j∉N := fun hn => (disjoint_left.mp hDis) hM hn
    have hA : j∈activeIndices G := hUnion ▸ mem_union_left _ hM
    simp [sliceFamilies,hM,hN,hA,add_comm]
  · by_cases hN : j∈N
    · have hA : j∈activeIndices G := hUnion ▸ mem_union_right _ hN
      simp [sliceFamilies,hM,hN,hA]
    · have hA : j∉activeIndices G := by rw [←hUnion]; simp [hM,hN]
      simp [sliceFamilies,hM,hN,hA,inactive_slice_zero hR hA]

private theorem sumDensity_one_active {n : ℕ} {G : Fin 3 → CubeFamily (n+1)}
    (hR : ∀ j, RightClosed (G j)) {r : Fin 3} (hA : activeIndices G={r}) :
    2*sumDensity G = sumDensity (sliceFamilies {r} G)+density (slice false (G r)) := by
  have hs : (∑ j : Fin 3, if j=r then density (slice false (G j)) else 0) =
      density (slice false (G r)) := by simp
  rw [two_mul_sumDensity,sumDensity,← hs,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j=r
  · subst j
    simp [sliceFamilies,add_comm]
  · have hI : j∉activeIndices G := by simp [hA,h]
    simp [sliceFamilies,h,inactive_slice_zero hR hI]

private theorem sumDensity_no_active {n : ℕ} {G : Fin 3 → CubeFamily (n+1)}
    (hR : ∀ j, RightClosed (G j)) (hA : activeIndices G=∅) :
    2*sumDensity G = sumDensity (sliceFamilies ∅ G) := by
  rw [two_mul_sumDensity,sumDensity]
  apply sum_congr rfl
  intro j _
  have hI : j∉activeIndices G := by simp [hA]
  simp [sliceFamilies,inactive_slice_zero hR hI]

private theorem crossTwo_sum_density {n : ℕ} {G : Fin 3 → CubeFamily n}
    (hD : ∀ j, SubsetClosed (G j)) (hR : ∀ j, RightClosed (G j))
    (hG : CrossOmit 2 G) (hn : ∀ j, (G j).Nonempty) : sumDensity G ≤ 1 := by
  classical
  induction n with
  | zero =>
    choose B hB using hn
    have hc := hG B hB
    omega
  | succ n ih =>
    let A := activeIndices G
    have hslice (M : Finset (Fin 3)) (hM : M⊆A) (hne : M.Nonempty) :
        sumDensity (sliceFamilies M G) ≤ 1 := by
      have hc := card_pos.mpr hne
      exact ih (fun j => slice_out_closed (hD j) _)
        (fun j => slice_rightClosed (hR j) _)
        (cross_deficit_mono (by omega) (slices_cross (by decide) hR hG M))
        (slices_nonempty hD hR hn hM)
    by_cases hA : A.Nonempty
    · obtain ⟨r,hr⟩ := hA
      let N := A.erase r
      have hRsub : ({r} : Finset (Fin 3))⊆A := singleton_subset_iff.mpr hr
      have hRne : ({r} : Finset (Fin 3)).Nonempty := singleton_nonempty _
      have hm := hslice {r} hRsub hRne
      by_cases hN : N.Nonempty
      · have hD' : Disjoint ({r} : Finset (Fin 3)) N := by
          simp [N]
        have he : ({r} : Finset (Fin 3))∪N=A := by
          simpa [N] using insert_erase hr
        have hu := sumDensity_slices_ge hR hD' he
        have hNb := hslice N (erase_subset _ _) hN
        linarith
      · have hEq : A={r} := by
          have hE := not_nonempty_iff_eq_empty.mp hN
          simpa [N,hE] using (insert_erase hr).symm
        have hu := sumDensity_one_active hR hEq
        linarith [density_le_one (slice false (G r))]
    · have he : A=∅ := not_nonempty_iff_eq_empty.mp hA
      have hs := sumDensity_no_active hR he
      have hv : CrossOmit 1 (sliceFamilies ∅ G) := by
        exact slices_cross (by decide : 1≤2) hR hG (∅ : Finset (Fin 3))
      have hh := crossOne_sum_density hv (slices_nonempty hD hR hn (empty_subset _))
      linarith

private theorem covering_of_omitted_active {n : ℕ} {G : Fin 3 → CubeFamily (n+1)}
    (hD : ∀ j, SubsetClosed (G j)) (hR : ∀ j, RightClosed (G j))
    {M : Finset (Fin 3)} {j : Fin 3} (hA : j∈activeIndices G) (hM : j∉M) :
    (deficientIndices 1 (sliceFamilies M G)).Nonempty := by
  refine ⟨j,mem_deficientIndices.mpr ?_⟩
  simpa [sliceFamilies,hM] using slice_false_covering hD hR hA

theorem crossOne_sum_with_covering {n : ℕ} {G : Fin 3 → CubeFamily n}
    (hD : ∀ j, SubsetClosed (G j)) (hR : ∀ j, RightClosed (G j))
    (hG : CrossOmit 1 G) (hn : ∀ j, (G j).Nonempty)
    (hc : (deficientIndices 1 G).Nonempty) : sumDensity G ≤ 5/4 := by
  classical
  induction n with
  | zero =>
    choose B hB using hn
    have h := hG B hB
    omega
  | succ n ih =>
    let A := activeIndices G
    obtain ⟨r,hr⟩ := hc
    let N := A.erase r
    have hRsub : ({r} : Finset (Fin 3))⊆A := singleton_subset_iff.mpr hr
    have hRne : ({r} : Finset (Fin 3)).Nonempty := singleton_nonempty _
    have hC (M : Finset (Fin 3)) (hm : M.Nonempty) : CrossOmit 1 (sliceFamilies M G) := by
      have hc := card_pos.mpr hm
      exact cross_deficit_mono (by omega) (slices_cross (by decide) hR hG M)
    by_cases hN : N.Nonempty
    · obtain ⟨s,hs⟩ := hN
      have hs_r : s≠r := (mem_erase.mp hs).1
      have hsA : s∈A := (mem_erase.mp hs).2
      have hD' : Disjoint ({r} : Finset (Fin 3)) N := by simp [N]
      have he : ({r} : Finset (Fin 3))∪N=A := by
        rw [singleton_union]
        exact insert_erase hr
      have hcoverM := covering_of_omitted_active hD hR hsA
        (show s∉({r} : Finset (Fin 3)) by simp [hs_r])
      have hcoverN := covering_of_omitted_active hD hR (M := N) hr (by simp [N])
      have hBound (M : Finset (Fin 3)) (hM : M⊆A) (hm : M.Nonempty)
          (hcov : (deficientIndices 1 (sliceFamilies M G)).Nonempty) :
          sumDensity (sliceFamilies M G) ≤ 5/4 :=
        ih (fun j => slice_out_closed (hD j) _) (fun j => slice_rightClosed (hR j) _)
          (hC M hm) (slices_nonempty hD hR hn hM) hcov
      have hu := sumDensity_slices_ge hR hD' he
      linarith [hBound {r} hRsub hRne hcoverM,hBound N (erase_subset _ _) ⟨s,hs⟩ hcoverN]
    · have hEq : A={r} := by
        have hE := not_nonempty_iff_eq_empty.mp hN
        have he : insert r N = A := insert_erase hr
        rw [hE,insert_empty] at he
        exact he.symm
      have hu := sumDensity_one_active hR hEq
      have hb := crossOne_sum_density (hC {r} hRne) (slices_nonempty hD hR hn hRsub)
      linarith [density_le_one (slice false (G r))]

theorem crossOne_sum_two_covering {n : ℕ} {G : Fin 3 → CubeFamily n}
    (hD : ∀ j, SubsetClosed (G j)) (hR : ∀ j, RightClosed (G j))
    (hG : CrossOmit 1 G) (hn : ∀ j, (G j).Nonempty)
    (hc : 2 ≤ (deficientIndices 1 G).card) : sumDensity G ≤ 9/8 := by
  classical
  cases n with
  | zero =>
    choose B hB using hn
    have h := hG B hB
    omega
  | succ n =>
    let A := activeIndices G
    have hAcard : 2 ≤ A.card := hc
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
    let N := A.erase a
    have hNcard : N.card+1 = A.card := card_erase_add_one ha
    obtain ⟨b,hb⟩ := card_pos.mp (show 0<N.card by omega)
    have hba : b≠a := (mem_erase.mp hb).1
    have haN : a∉N := by simp [N]
    have hbA : b∈A := (mem_erase.mp hb).2
    have haS : ({a} : Finset (Fin 3))⊆A := singleton_subset_iff.mpr ha
    have hDis : Disjoint ({a} : Finset (Fin 3)) N := by simp [N]
    have hUnion : ({a} : Finset (Fin 3))∪N=A := by
      rw [singleton_union]
      exact insert_erase ha
    have hBound (M : Finset (Fin 3)) (hM : M⊆A) (hne : M.Nonempty)
        {j : Fin 3} (hj : j∈A) (hjM : j∉M) :
        sumDensity (sliceFamilies M G) ≤ 5/4 := by
      have hC := card_pos.mpr hne
      exact crossOne_sum_with_covering (fun j => slice_out_closed (hD j) _)
        (fun j => slice_rightClosed (hR j) _)
        (cross_deficit_mono (by omega) (slices_cross (by decide) hR hG M))
        (slices_nonempty hD hR hn hM)
        (covering_of_omitted_active hD hR hj hjM)
    have hbM := hBound {a} haS (singleton_nonempty _) hbA (by simpa using hba)
    by_cases hN : 2≤N.card
    · have hbN : sumDensity (sliceFamilies N G) ≤ 1 :=
        crossTwo_sum_density (fun j => slice_out_closed (hD j) _)
        (fun j => slice_rightClosed (hR j) _)
        (cross_deficit_mono (by omega) (slices_cross (by decide) hR hG N))
        (slices_nonempty hD hR hn (erase_subset _ _))
      linarith [sumDensity_slices_ge hR hDis hUnion]
    · have hA₂ : A.card=2 := by omega
      have hN₁ : N.card=1 := by omega
      have hcomp : Aᶜ.card=1 := by
        rw [card_compl,Fintype.card_fin,hA₂]
      obtain ⟨c,hc⟩ := card_eq_one.mp hcomp
      have hcA : c∉A := mem_compl.mp (hc.symm ▸ mem_singleton_self c)
      by_cases hsmall : density (G c) ≤ 1/8
      · have hac : a≠c := fun h => hcA (h ▸ ha)
        have hbc : b≠c := fun h => hcA (h ▸ hbA)
        have he : ({a,b,c} : Finset (Fin 3))=univ := by
          apply eq_of_subset_of_card_le (subset_univ _)
          simp [hba.symm,hac,hbc]
        unfold sumDensity
        rw [←he,sum_insert (by simp [hba.symm,hac]),sum_insert (by simp [hbc]),sum_singleton]
        linarith [crossOne_pair_density hG hn hba.symm]
      · have hsc : density (slice false (G c)) > 1/4 := by
          have hh := density_slice_add (G c)
          rw [inactive_slice_zero hR hcA] at hh
          linarith
        have hs : (∑ j : Fin 3, if j∈A then 0 else density (slice false (G j))) =
            density (slice false (G c)) := by
          have he : (∑ j : Fin 3, if j∈A then 0 else density (slice false (G j))) =
              ∑ j : Fin 3, if j∉A then density (slice false (G j)) else 0 := by
            apply sum_congr rfl
            intro j _
            by_cases hj : j∈A <;> simp [hj]
          rw [he,←sum_filter]
          have hf : univ.filter (fun j => j∉A) = Aᶜ := by ext j; simp
          rw [hf,hc,sum_singleton]
        have hg := sumDensity_partition hR hDis hUnion
        change _ = 2*sumDensity G + (∑ j : Fin 3, if j∈A then 0 else _) at hg
        rw [hs] at hg
        linarith [hBound N (erase_subset _ _) ⟨b,hb⟩ ha haN]

def twoSlice {n : ℕ} (b c : Bool) (F : CubeFamily (n+2)) : CubeFamily n :=
  slice c (slice b F)

theorem twoSlice_closed {n : ℕ} {F : CubeFamily (n+2)} (hD : SubsetClosed F) (b c : Bool) :
    SubsetClosed (twoSlice b c F) :=
  slice_out_closed (slice_out_closed hD b) c

theorem twoSlice_rightClosed {n : ℕ} {F : CubeFamily (n+2)} (hR : RightClosed F) (b c : Bool) :
    RightClosed (twoSlice b c F) :=
  slice_rightClosed (slice_rightClosed hR b) c

theorem twoSlice_card {n : ℕ} (F : CubeFamily (n+2)) :
    4*density F = density (twoSlice false false F)+density (twoSlice false true F)+
      density (twoSlice true false F)+density (twoSlice true true F) := by
  rw [density_slice_add F, density_slice_add (slice true F), density_slice_add (slice false F)]
  unfold twoSlice
  ring

private theorem mem_twoSlice {n : ℕ} {F : CubeFamily (n+2)} {A : Finset (Fin n)} {b c : Bool} :
    A∈twoSlice b c F ↔ insertBit b (insertBit c A)∈F := by
  simp only [twoSlice,mem_slice]

theorem slice_subset_mono {n : ℕ} {F G : CubeFamily (n+1)} (hFG : F⊆G) (b : Bool) :
    slice b F ⊆ slice b G := fun _ h => mem_slice.mpr (hFG (mem_slice.mp h))

private theorem slice_true_subset_false {n : ℕ} {F : CubeFamily (n+1)} (hF : SubsetClosed F) :
    slice true F ⊆ slice false F := by
  intro A hA
  apply mem_slice.mpr
  apply hF _ (mem_slice.mp hA)
  exact subset_insert _ _

theorem twoSlice_side_subset_base {n : ℕ} {F : CubeFamily (n+2)} (hF : SubsetClosed F) :
    twoSlice false true F ⊆ twoSlice false false F :=
  slice_true_subset_false (slice_out_closed hF false)

theorem density_mono {n : ℕ} {F G : CubeFamily n} (h : F⊆G) :
    density F ≤ density G := by
  unfold density
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)

theorem sides_ordered {n : ℕ} {F : CubeFamily (n+2)} (hR : RightClosed F) :
    twoSlice true false F ⊆ twoSlice false true F := by
  intro A hA
  let first := (0 : Fin (n+2))
  let second := (0 : Fin (n+1)).succ
  let old := insertBit true (insertBit false A)
  have h0 : first∈old := (zero_mem_insertBit _ _).mpr rfl
  have h1 : second∉old := by
    intro h
    have hs := (succ_mem_insertBit true (insertBit false A) 0).mp h
    exact Bool.false_ne_true ((zero_mem_insertBit _ _).mp hs)
  have hmove : first<second := by change (0 : ℕ) < 1; decide
  have h := hR old (mem_twoSlice.mp hA) first h0 second h1 hmove
  have he : insert second (old.erase first) = insertBit false (insertBit true A) := by
    ext i
    induction i using Fin.cases with
    | zero =>
      simp [first,second,Ne.symm]
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        have hr : (0 : Fin (n+1)).succ ∈ insertBit false (insertBit true A) :=
          (succ_mem_insertBit _ _ _).mpr ((zero_mem_insertBit _ _).mpr rfl)
        exact ⟨fun _ => hr,fun _ => mem_insert_self _ _⟩
      | succ j =>
        have hne : j.succ.succ ≠ second := by
          intro h
          exact Fin.succ_ne_zero j (Fin.succ_inj.mp h)
        simp [old,first,hne,Fin.succ_ne_zero,Ne.symm]
  exact mem_twoSlice.mpr (he ▸ h)

theorem zero_slice_covering {n : ℕ} {F : CubeFamily (n+1)} (hD : SubsetClosed F)
    (hR : RightClosed F) (h : missingSupport F<1) :
    missingSupport (slice false F)<1 := by
  rw [omit_preserves_full_support hD hR h]
  decide

theorem twoSlice_base_covering {n : ℕ} {F : CubeFamily (n+2)} (hD : SubsetClosed F)
    (hR : RightClosed F) (h : missingSupport F<1) :
    missingSupport (twoSlice false false F)<1 :=
  zero_slice_covering (slice_out_closed hD false) (slice_rightClosed hR false)
    (zero_slice_covering hD hR h)

theorem twoSlice_side_nonempty {n : ℕ} {F : CubeFamily (n+2)} (hD : SubsetClosed F)
    (hR : RightClosed F) (h : missingSupport F<1) :
    (twoSlice false false F).Nonempty ∧ (twoSlice false true F).Nonempty ∧
      (twoSlice true false F).Nonempty := by
  have hS := support_full_of_zero hR ((zero_mem_support_iff hR).mpr h)
  have h0 : ∃ A∈F, (0 : Fin (n+2))∈A := member_of_support (by simp [hS])
  have h1 : ∃ A∈F, (0 : Fin (n+1)).succ∈A := member_of_support (by simp [hS])
  obtain ⟨A,hA,hA0⟩ := h0
  obtain ⟨B,hB,hB1⟩ := h1
  have hb00 : insertBit false (insertBit false (∅ : Finset (Fin n))) = ∅ := by
    simp [insertBit,liftSet]
  have hb01 : insertBit false (insertBit true (∅ : Finset (Fin n))) =
      {(0 : Fin (n+1)).succ} := by
    simp [insertBit,liftSet]
  have hb10 : insertBit true (insertBit false (∅ : Finset (Fin n))) = {0} := by
    simp [insertBit,liftSet]
  refine ⟨⟨∅,mem_twoSlice.mpr ?_⟩,⟨∅,mem_twoSlice.mpr ?_⟩,⟨∅,mem_twoSlice.mpr ?_⟩⟩
  · rw [hb00]
    exact hD A hA _ (empty_subset _)
  · rw [hb01]
    exact hD B hB _ (singleton_subset_iff.mpr hB1)
  · rw [hb10]
    exact hD A hA _ (singleton_subset_iff.mpr hA0)

theorem twoSlice_cross {n t : ℕ} (ht : 1≤t) {G : Fin 3 → CubeFamily (n+2)}
    (hR : ∀ j, RightClosed (G j)) (hG : CrossOmit t G) (M N : Finset (Fin 3))
    (hpos : 1≤t+M.card-1) :
    CrossOmit (t+M.card-1+N.card-1)
      (fun j => twoSlice (decide (j∈M)) (decide (j∈N)) (G j)) :=
  slices_cross hpos (fun j => slice_rightClosed (hR j) _) (slices_cross ht hR hG M) N

private theorem crossOne_sum_of_sparse_links {n : ℕ} {G : Fin 3 → CubeFamily (n+2)}
    (hD : ∀ i, SubsetClosed (G i)) (hR : ∀ i, RightClosed (G i))
    (hG : CrossOmit 1 G) (hC : ∀ i, missingSupport (G i) < 1)
    (hSparse : ∀ i, 1 ≤ missingSupport (slice true (G i))) :
    sumDensity G ≤ 15/16 := by
  let S (a b : Fin 3) := fun j => twoSlice (decide (j ∈ ({a} : Finset (Fin 3))))
    (decide (j ∈ ({b} : Finset (Fin 3)))) (G j)
  have hBound (a b c : Fin 3) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
      sumDensity (S a b) ≤ 5/4 := by
    have hCross : CrossOmit 1 (S a b) := by
      simpa [S] using twoSlice_cross (by decide : 1 ≤ 1) hR hG {a} {b} (by simp)
    have hN (j : Fin 3) : ((S a b) j).Nonempty := by
      obtain ⟨h00,h01,h10⟩ := twoSlice_side_nonempty (hD j) (hR j) (hC j)
      by_cases ha : j = a
      · subst j
        simpa [S,hab] using h10
      · by_cases hb : j = b
        · subst j
          simpa [S,ha] using h01
        · simpa [S,ha,hb] using h00
    have hc : c ∈ deficientIndices 1 (S a b) := by
      apply mem_deficientIndices.mpr
      simpa [S,hca,hcb] using twoSlice_base_covering (hD c) (hR c) (hC c)
    exact crossOne_sum_with_covering (fun j => twoSlice_closed (hD j) _ _)
      (fun j => twoSlice_rightClosed (hR j) _ _) hCross hN ⟨c,hc⟩
  have hSize (j : Fin 3) := twoSlice_card (G j)
  have hEmpty (j : Fin 3) : twoSlice true true (G j) = ∅ := by
    apply contains_slice_empty
    intro hj
    exact (not_lt_of_ge (hSparse j))
      ((zero_mem_support_iff (slice_rightClosed (hR j) true)).mp hj)
  have hzero (j : Fin 3) : density (twoSlice true true (G j)) = 0 := by
    simp [hEmpty,density]
  have h01 := hBound 0 1 2 (by decide) (by decide) (by decide)
  have h12 := hBound 1 2 0 (by decide) (by decide) (by decide)
  have h20 := hBound 2 0 1 (by decide) (by decide) (by decide)
  simp only [sumDensity, Fin.sum_univ_three] at h01 h12 h20 ⊢
  change density (twoSlice true false (G 0)) + density (twoSlice false true (G 1)) +
    density (twoSlice false false (G 2)) ≤ _ at h01
  change density (twoSlice false false (G 0)) + density (twoSlice true false (G 1)) +
    density (twoSlice false true (G 2)) ≤ _ at h12
  change density (twoSlice false true (G 0)) + density (twoSlice false false (G 1)) +
    density (twoSlice true false (G 2)) ≤ _ at h20
  linarith only [hSize 0,hSize 1,hSize 2,hzero 0,hzero 1,hzero 2,h01,h12,h20]

theorem crossOne_sum_all_covering {n : ℕ} {G : Fin 3 → CubeFamily n}
    (hD : ∀ i, SubsetClosed (G i)) (hR : ∀ i, RightClosed (G i))
    (hG : CrossOmit 1 G) (hN : ∀ i, (G i).Nonempty)
    (hC : ∀ i, missingSupport (G i) < 1) : sumDensity G ≤ 1 := by
  classical
  induction n with
  | zero =>
    choose B hB using hN
    have h := hG B hB
    omega
  | succ n ih =>
    have hA : activeIndices G = univ := by
      ext j
      exact iff_of_true (mem_deficientIndices.mpr (hC j)) (mem_univ _)
    have hNE (M : Finset (Fin 3)) : ∀ j, (sliceFamilies M G j).Nonempty :=
      slices_nonempty hD hR hN (by rw [hA]; exact subset_univ _)
    by_cases hLink : ∃ a, missingSupport (slice true (G a)) < 1
    · obtain ⟨a,ha⟩ := hLink
      let M : Finset (Fin 3) := {a}
      let N : Finset (Fin 3) := Mᶜ
      have hDis : Disjoint M N := disjoint_compl_right
      have hU : M ∪ N = activeIndices G := by rw [hA]; exact union_compl M
      have hC' (j : Fin 3) : missingSupport (sliceFamilies M G j) < 1 := by
        by_cases hj : j = a
        · subst j
          simpa [M,sliceFamilies] using ha
        · simpa [M,sliceFamilies,hj] using zero_slice_covering (hD j) (hR j) (hC j)
      have hM : sumDensity (sliceFamilies M G) ≤ 1 := by
        apply ih (fun j => slice_out_closed (hD j) _) (fun j => slice_rightClosed (hR j) _)
          _ (hNE M) hC'
        simpa [M] using slices_cross (by decide : 1 ≤ 1) hR hG M
      have hN' : sumDensity (sliceFamilies N G) ≤ 1 := by
        apply crossTwo_sum_density (fun j => slice_out_closed (hD j) _)
          (fun j => slice_rightClosed (hR j) _) _ (hNE N)
        have hcard : N.card = 2 := by simp [N,M,card_compl]
        simpa [hcard] using slices_cross (by decide : 1 ≤ 1) hR hG N
      linarith only [sumDensity_slices_ge hR hDis hU,hM,hN']
    · push Not at hLink
      cases n with
      | zero =>
        choose B hB using hNE univ
        have h := slices_cross (by decide : 1 ≤ 1) hR hG univ B hB
        simp [card_univ,Fintype.card_fin] at h
      | succ n =>
        exact (crossOne_sum_of_sparse_links hD hR hG hC hLink).trans (by norm_num)

end D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
