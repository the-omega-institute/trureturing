/- GID: D5/S3/Combinatorics/SetFamilies/ThreeWiseSlices
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/SetFamilies/CrossUnionSums]
   utility: none
   digest: Slicing a shifted three-wise union downset either finds a four-point hole or bounds its density. -/

import D5.S3.Combinatorics.SetFamilies.CrossUnionSums
import D5.S3.Combinatorics.SetFamilies.FourWiseDeficit

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct

open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit (Family covering)
attribute [local simp] zero_mem_insertBit succ_mem_insertBit tailSet_mem


private theorem repeat_twoSlice_cross {n t u : ℕ} (ht : 1≤t)
    {F : CubeFamily (n+2)} (hR : RightClosed F) (hG : CrossOmit t (fun _ => F))
    (M N : Finset (Fin 3)) (hpos : 1≤t+M.card-1) (hEq : u=t+M.card-1+N.card-1)
    (B : Fin 3 → CubeFamily n)
    (hB : ∀ j, B j=twoSlice (decide (j∈M)) (decide (j∈N)) F) :
    CrossOmit u B := by
  rw [hEq,show B=(fun j => twoSlice (decide (j∈M)) (decide (j∈N)) F) from funext hB]
  exact twoSlice_cross ht (fun _ => hR) hG M N hpos

private theorem base_base_rich_cross {n : ℕ} {F : CubeFamily (n+2)}
    (hR : RightClosed F) (hG : CrossOmit 1 (fun _ => F)) :
    CrossOmit 1 (![twoSlice false false F,twoSlice false false F,twoSlice true true F]) := by
  apply repeat_twoSlice_cross (by decide) hR hG {2} {2} (by decide) (by decide)
  intro j
  fin_cases j <;> rfl

private theorem sides_cross_two {n : ℕ} {F : CubeFamily (n+2)}
    (hR : RightClosed F) (hG : CrossOmit 1 (fun _ => F)) :
    CrossOmit 2 (![twoSlice false true F,twoSlice false true F,twoSlice true false F]) := by
  apply repeat_twoSlice_cross (by decide) hR hG {2} {0,1} (by decide) (by decide)
  intro j
  fin_cases j <;> rfl

private theorem base_sides_cross_one {n : ℕ} {F : CubeFamily (n+2)}
    (hR : RightClosed F) (hG : CrossOmit 1 (fun _ => F)) :
    CrossOmit 1 (![twoSlice false false F,twoSlice false true F,twoSlice true false F]) := by
  apply repeat_twoSlice_cross (by decide) hR hG {2} {1} (by decide) (by decide)
  intro j
  fin_cases j <;> rfl

private theorem rich_cross_five {n : ℕ} {F : CubeFamily (n+2)}
    (hR : RightClosed F) (hG : CrossOmit 1 (fun _ => F)) :
    CrossOmit 5 (fun _ => twoSlice true true F) := by
  apply repeat_twoSlice_cross (by decide) hR hG univ univ (by decide) (by decide)
  intro j
  simp

private theorem scaled_side_sum {b c : ℝ} (hcb : c≤b) (hb : b≤8)
    (hProd : b^2*c≤64) : b+c≤9 := by
  by_contra! hsum
  have hbl : 4≤b := by linarith
  have hx : 0≤(b-4)*(b+3) := mul_nonneg (by linarith) (by linarith)
  have hy : 0≤(8-b)*(b^2-b-8) := mul_nonneg (by linarith) (by nlinarith only [hx])
  have hm : b^2*(9-b)<b^2*c :=
    mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos (by linarith))
  nlinarith only [hy,hm,hProd]

private theorem side_sum_bound {b c : ℝ} (hcb : c≤b) (hb : b≤1/2)
    (hProd : b*b*c≤1/64) : b+c≤9/16 := by
  have hprod' : (16*b)^2*(16*c)≤64 := by nlinarith only [hProd]
  have hs := scaled_side_sum (b := 16*b) (c := 16*c) (by linarith) (by linarith) hprod'
  linarith

private theorem shifted_two_density' {n : ℕ} {G : Fin 3 → CubeFamily n}
    (hD : ∀ j, SubsetClosed (G j)) (hR : ∀ j, RightClosed (G j)) (hG : CrossOmit 2 G) :
    (∏ j : Fin 3, density (G j)) ≤ 1/64 := by
  simpa [density] using shifted_product_density_bound (by decide : 1 ≤ 2) hD hR hG

private theorem shifted_self_five {n : ℕ} {F : CubeFamily n} (hD : SubsetClosed F)
    (hR : RightClosed F) (hG : CrossOmit 5 (fun _ => F)) : density F ≤ 1/16 := by
  have h := shifted_product_density_bound (by decide : 1 ≤ 5) (fun _ => hD) (fun _ => hR) hG
  change (∏ _ : Fin 3, density F) ≤ _ at h
  rw [Fin.prod_univ_three] at h
  by_contra! hc
  have hh := pow_lt_pow_left₀ hc (by norm_num : (0:ℝ) ≤ 1/16) (by decide : 3 ≠ 0)
  norm_num at h hh
  nlinarith only [h,hh]

private theorem rich_twoSlice_density {n : ℕ} {F : CubeFamily (n+2)} (hD : SubsetClosed F)
    (hR : RightClosed F) (hCov : missingSupport F<1) (hG : CrossOmit 1 (fun _ => F))
    (hRich : (twoSlice true true F).Nonempty) :
    density F≤9/32 := by
  let a := twoSlice false false F
  let b := twoSlice false true F
  let c := twoSlice true false F
  let d := twoSlice true true F
  obtain ⟨ha,hb,hc⟩ := twoSlice_side_nonempty hD hR hCov
  have hPair : density a+density a≤1 := by
    have hN : ∀ j, ((![a,a,d] : Fin 3 → CubeFamily n) j).Nonempty := by
      intro j
      fin_cases j <;> assumption
    exact crossOne_pair_density (base_base_rich_cross hR hG) hN (i := 0) (j := 1) (by decide)
  have haB : density a≤1/2 := by linarith
  have hbB := (density_mono (twoSlice_side_subset_base hD)).trans haB
  have hcB := density_mono (sides_ordered hR)
  have hProd : density b*density b*density c≤1/64 := by
    let G : Fin 3 → CubeFamily n := ![b,b,c]
    have hcD : ∀ j, SubsetClosed (G j) := by
      intro j
      fin_cases j <;> exact twoSlice_closed hD _ _
    have hcR : ∀ j, RightClosed (G j) := by
      intro j
      fin_cases j <;> exact twoSlice_rightClosed hR _ _
    have hp := shifted_two_density' hcD hcR (sides_cross_two hR hG)
    rw [Fin.prod_univ_three] at hp
    exact hp
  have hs := side_sum_bound hcB hbB hProd
  have hdB : density d≤1/16 :=
    shifted_self_five (twoSlice_closed hD _ _) (twoSlice_rightClosed hR _ _) (rich_cross_five hR hG)
  have h₄ := twoSlice_card F
  change 4*density F=density a+density b+density c+density d at h₄
  linarith

private theorem sparse_twoSlice_density {n : ℕ} {F : CubeFamily (n+2)} (hD : SubsetClosed F)
    (hR : RightClosed F) (hCov : missingSupport F<1) (hG : CrossOmit 1 (fun _ => F))
    (hRich : twoSlice true true F=∅) (hSide : missingSupport (twoSlice false true F)<1) :
    density F≤9/32 := by
  let a := twoSlice false false F
  let b := twoSlice false true F
  let c := twoSlice true false F
  let G : Fin 3 → CubeFamily n := ![a,b,c]
  have hN : ∀ j, (G j).Nonempty := by
    obtain ⟨ha,hb,hc⟩ := twoSlice_side_nonempty hD hR hCov
    intro j
    fin_cases j <;> assumption
  have hD' : ∀ j, SubsetClosed (G j) := by
    intro j
    fin_cases j <;> exact twoSlice_closed hD _ _
  have hR' : ∀ j, RightClosed (G j) := by
    intro j
    fin_cases j <;> exact twoSlice_rightClosed hR _ _
  have hDft : ({0,1} : Finset (Fin 3))⊆deficientIndices 1 G := by
    intro j hj
    rcases mem_insert.mp hj with he|he
    · subst j
      exact mem_deficientIndices.mpr (twoSlice_base_covering hD hR hCov)
    · have ej := mem_singleton.mp he
      subst j
      exact mem_deficientIndices.mpr hSide
  have h := card_le_card hDft
  have hCard : 2≤(deficientIndices 1 G).card := by simpa using h
  have hsum := crossOne_sum_two_covering hD' hR' (base_sides_cross_one hR hG) hN hCard
  have hEq := twoSlice_card F
  have h0 : density (twoSlice true true F) = 0 := by simp [hRich,density]
  rw [h0,add_zero] at hEq
  rw [sumDensity,Fin.sum_univ_three] at hsum
  change density a+density b+density c≤9/8 at hsum
  change 4*density F=density a+density b+density c at hEq
  linarith

private abbrev threeSlice {n : ℕ} (b c d : Bool) (F : CubeFamily (n+3)) : CubeFamily n :=
  slice d (twoSlice b c F)

private theorem slice_empty {n : ℕ} (b : Bool) : slice b (∅ : CubeFamily (n+1)) = ∅ := by simp [slice]

private theorem density_empty (n : ℕ) : density (∅ : CubeFamily n) = 0 := by simp [density]

private theorem threeSlice_links_cross {n : ℕ} {F : CubeFamily (n+3)} (hR : RightClosed F)
    (hCross : CrossOmit 1 (fun _ => F)) :
    CrossOmit 1 (![threeSlice false false true F,threeSlice false true false F,
      threeSlice true false false F]) := by
  let G : Fin 3 → CubeFamily (n+1) := ![twoSlice false false F,twoSlice false true F,
    twoSlice true false F]
  have hG : CrossOmit 1 G := base_sides_cross_one hR hCross
  have hR' : ∀ j, RightClosed (G j) := by
    intro j
    fin_cases j <;> exact twoSlice_rightClosed hR _ _
  have hc := slices_cross (by decide : 1≤1) hR' hG ({0} : Finset (Fin 3))
  have he : (fun j => slice (decide (j∈({0} : Finset (Fin 3)))) (G j)) =
      ![threeSlice false false true F,threeSlice false true false F,
        threeSlice true false false F] := by
    funext j
    fin_cases j <;> rfl
  rw [he] at hc
  exact hc

private theorem absent_smaller_side {n : ℕ} {F : CubeFamily (n+3)}
    (hR : RightClosed F) (hSide : 1 ≤ missingSupport (twoSlice false true F)) :
    threeSlice true false true F=∅ := by
  have hAbsent : (0 : Fin (n+1))∉support (twoSlice false true F) := fun h =>
    (not_lt_of_ge hSide) ((zero_mem_support_iff (twoSlice_rightClosed hR _ _)).mp h)
  apply eq_empty_iff_forall_notMem.mpr
  intro A hA
  have hS : slice true (twoSlice true false F) ⊆ slice true (twoSlice false true F) :=
    slice_subset_mono (sides_ordered hR) true
  have hM := hS hA
  rw [contains_slice_empty hAbsent] at hM
  exact notMem_empty _ hM

private theorem absent_larger_side {n : ℕ} {F : CubeFamily (n+3)}
    (hR : RightClosed F) (hSide : 1 ≤ missingSupport (twoSlice false true F)) :
    threeSlice false true true F=∅ := by
  apply contains_slice_empty
  intro h
  exact (not_lt_of_ge hSide) ((zero_mem_support_iff (twoSlice_rightClosed hR _ _)).mp h)

private theorem threeSlice_sparse_sum {n : ℕ} {F : CubeFamily (n+3)}
    (hR : RightClosed F) (hRich : twoSlice true true F=∅)
    (hSide : 1 ≤ missingSupport (twoSlice false true F)) :
    8*density F=density (threeSlice false false false F)+
      density (threeSlice false false true F)+density (threeSlice false true false F)+
      density (threeSlice true false false F) := by
  have ha := absent_larger_side hR hSide
  have hb := absent_smaller_side hR hSide
  change slice true (twoSlice false true F) = ∅ at ha
  change slice true (twoSlice true false F) = ∅ at hb
  have he := twoSlice_card F
  rw [hRich,density_empty,add_zero,density_slice_add (twoSlice false false F),
    density_slice_add (twoSlice false true F),density_slice_add (twoSlice true false F),
    ha,hb,density_empty] at he
  linarith

private theorem threeSlice_links_nonempty {n : ℕ} {F : CubeFamily (n+3)} (hD : SubsetClosed F)
    (hR : RightClosed F) (hCov : missingSupport F<1) :
    ∀ j : Fin 3, ((![threeSlice false false true F,threeSlice false true false F,
      threeSlice true false false F] : Fin 3 → CubeFamily n) j).Nonempty := by
  let G : Fin 3 → CubeFamily (n+1) := ![twoSlice false false F,twoSlice false true F,
    twoSlice true false F]
  have hN : ∀ j, (G j).Nonempty := by
    obtain ⟨h₀,h₁,h₂⟩ := twoSlice_side_nonempty hD hR hCov
    intro j
    fin_cases j <;> assumption
  have hD' : ∀ j, SubsetClosed (G j) := by intro j; fin_cases j <;> exact twoSlice_closed hD _ _
  have hR' : ∀ j, RightClosed (G j) := by intro j; fin_cases j <;> exact twoSlice_rightClosed hR _ _
  have hc : ({0} : Finset (Fin 3))⊆activeIndices G :=
    singleton_subset_iff.mpr (mem_deficientIndices.mpr (twoSlice_base_covering hD hR hCov))
  have h := slices_nonempty hD' hR' hN hc
  intro j
  fin_cases j
  · exact h 0
  · exact h 1
  · exact h 2

private theorem sparse_threeSlice_density {n : ℕ} {F : CubeFamily (n+3)}
    (hD : SubsetClosed F) (hR : RightClosed F) (hCov : missingSupport F<1)
    (hCross : CrossOmit 1 (fun _ => F)) (hRich : twoSlice true true F=∅)
    (hSide : 1 ≤ missingSupport (twoSlice false true F))
    (hLargest : missingSupport (threeSlice false false true F)<1) :
    density F ≤ 9/32 := by
  let G : Fin 3 → CubeFamily n := ![threeSlice false false true F,threeSlice false true false F,
    threeSlice true false false F]
  have hD' : ∀ j, SubsetClosed (G j) := by
    intro j
    fin_cases j <;> exact slice_out_closed (twoSlice_closed hD _ _) _
  have hR' : ∀ j, RightClosed (G j) := by
    intro j
    fin_cases j <;> exact slice_rightClosed (twoSlice_rightClosed hR _ _) _
  have hOne : (deficientIndices 1 G).Nonempty :=
    ⟨0,mem_deficientIndices.mpr hLargest⟩
  have hsum := crossOne_sum_with_covering hD' hR' (threeSlice_links_cross hR hCross)
    (threeSlice_links_nonempty hD hR hCov) hOne
  rw [sumDensity,Fin.sum_univ_three] at hsum
  change density (threeSlice false false true F)+density (threeSlice false true false F)+
    density (threeSlice true false false F)≤5/4 at hsum
  have he := threeSlice_sparse_sum hR hRich hSide
  linarith [density_le_one (threeSlice false false false F)]

def HasFourPointHole {n : ℕ} (F : Family n) : Prop :=
  ∃ Z : Finset (Fin n), Z.card=4 ∧ ∀ A ∈ F, (A∩Z).card ≤ 1

private theorem tail_mem_slice {n : ℕ} {F : Family (n+1)} {A : Finset (Fin (n+1))}
    (hA : A∈F) : tailSet A∈slice (decide (0∈A)) F :=
  mem_image.mpr ⟨A,mem_filter.mpr ⟨hA,rfl⟩,rfl⟩

private theorem four_point_hole_from_slices {n : ℕ} {F : Family (n+4)}
    (hR : RightClosed F) (hRich : twoSlice true true F=∅)
    (hSide : 1 ≤ missingSupport (twoSlice false true F))
    (hLargest : 1 ≤ missingSupport (threeSlice false false true F)) :
    HasFourPointHole F := by
  classical
  let p₀ := (0 : Fin (n+4))
  let p₁ := (0 : Fin (n+3)).succ
  let p₂ := (0 : Fin (n+2)).succ.succ
  let p₃ := (0 : Fin (n+1)).succ.succ.succ
  let S : Finset (Fin (n+4)) := {p₀,p₁,p₂,p₃}
  have hv₀ : p₀.val=0 := rfl
  have hv₁ : p₁.val=1 := rfl
  have hv₂ : p₂.val=2 := rfl
  have hv₃ : p₃.val=3 := rfl
  have h₀₁ : p₀≠p₁ := by intro h; have := congrArg Fin.val h; omega
  have h₀₂ : p₀≠p₂ := by intro h; have := congrArg Fin.val h; omega
  have h₀₃ : p₀≠p₃ := by intro h; have := congrArg Fin.val h; omega
  have h₁₂ : p₁≠p₂ := by intro h; have := congrArg Fin.val h; omega
  have h₁₃ : p₁≠p₃ := by intro h; have := congrArg Fin.val h; omega
  have h₂₃ : p₂≠p₃ := by intro h; have := congrArg Fin.val h; omega
  have hSC : S.card=4 := by simp [S,h₀₁,h₀₂,h₀₃,h₁₂,h₁₃,h₂₃]
  refine ⟨S,hSC,?_⟩
  intro A hA
  let T₁ := tailSet A
  let T₂ := tailSet T₁
  let T₃ := tailSet T₂
  let b₀ : Bool := decide (p₀∈A)
  let b₁ : Bool := decide (p₁∈A)
  let b₂ : Bool := decide (p₂∈A)
  have hT₁ : T₁∈slice b₀ F := tail_mem_slice hA
  have hT₂ : T₂∈twoSlice b₀ b₁ F := by
    have he : (0 : Fin (n+3))∈T₁ ↔ p₁∈A := by rw [tailSet_mem]
    simpa only [he,twoSlice] using tail_mem_slice hT₁
  have hT₃ : T₃∈threeSlice b₀ b₁ b₂ F := by
    have he : (0 : Fin (n+2))∈T₂ ↔ p₂∈A := by rw [tailSet_mem,tailSet_mem]
    simpa only [he] using tail_mem_slice hT₂
  have hAt₃ : (0 : Fin (n+1))∈T₃ ↔ p₃∈A := by
    rw [tailSet_mem,tailSet_mem,tailSet_mem]
  have hNest₁ : threeSlice true false false F ⊆ threeSlice false true false F :=
    slice_subset_mono (sides_ordered hR) false
  have hNest₂ : threeSlice false true false F ⊆ threeSlice false false true F :=
    sides_ordered (slice_rightClosed hR false)
  have hNo₃ : (0 : Fin (n+1))∉support (threeSlice false false true F) := by
    intro hi
    exact (not_lt_of_ge hLargest)
      ((zero_mem_support_iff (slice_rightClosed (twoSlice_rightClosed hR _ _) _)).mp hi)
  have hAllExcept₃ (h : T₃∈threeSlice false false true F) : p₃∉A :=
    fun hp => hNo₃ (mem_biUnion.mpr ⟨T₃,h,hAt₃.mpr hp⟩)
  have hBound (p : Fin (n+4)) (h : ∀ v∈S, v∈A → v=p) : (A∩S).card≤1 := by
    have hsub : A∩S ⊆ {p} := fun v hv =>
      mem_singleton.mpr (h v (mem_inter.mp hv).2 (mem_inter.mp hv).1)
    simpa using card_le_card hsub
  by_cases h₀ : p₀∈A <;> by_cases h₁ : p₁∈A <;> by_cases h₂ : p₂∈A
  · have h' : T₂∈twoSlice true true F := by simpa [b₀,b₁,h₀,h₁] using hT₂
    rw [hRich] at h'
    exact (notMem_empty _ h').elim
  · have h' : T₂∈twoSlice true true F := by simpa [b₀,b₁,h₀,h₁] using hT₂
    rw [hRich] at h'
    exact (notMem_empty _ h').elim
  · have h' : T₃∈threeSlice true false true F := by simpa [b₀,b₁,b₂,h₀,h₁,h₂] using hT₃
    rw [absent_smaller_side hR hSide] at h'
    exact (notMem_empty _ h').elim
  · have h' : T₃∈threeSlice true false false F := by simpa [b₀,b₁,b₂,h₀,h₁,h₂] using hT₃
    have h₃ := hAllExcept₃ (hNest₂ (hNest₁ h'))
    apply hBound p₀
    intro v hv hAv
    simp only [S,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> first | rfl | contradiction
  · have h' : T₃∈threeSlice false true true F := by simpa [b₀,b₁,b₂,h₀,h₁,h₂] using hT₃
    rw [absent_larger_side hR hSide] at h'
    exact (notMem_empty _ h').elim
  · have h' : T₃∈threeSlice false true false F := by simpa [b₀,b₁,b₂,h₀,h₁,h₂] using hT₃
    have h₃ := hAllExcept₃ (hNest₂ h')
    apply hBound p₁
    intro v hv hAv
    simp only [S,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> first | rfl | contradiction
  · have h' : T₃∈threeSlice false false true F := by simpa [b₀,b₁,b₂,h₀,h₁,h₂] using hT₃
    have h₃ := hAllExcept₃ h'
    apply hBound p₂
    intro v hv hAv
    simp only [S,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> first | rfl | contradiction
  · apply hBound p₃
    intro v hv hAv
    simp only [S,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> first | rfl | contradiction

private theorem density_to_card_bound {n : ℕ} {F : Family n} (h : density F≤9/32) :
    32*F.card ≤ 9*2^n := by
  unfold density at h
  rw [div_le_iff₀ (by positivity)] at h
  have hNat : (32:ℝ)*(F.card:ℝ) ≤ 9*(2:ℝ)^n := by linarith
  exact_mod_cast hNat

theorem right_closed_density_or_hole {n : ℕ} (hn : 4≤n) {F : Family n}
    (hD : SubsetClosed F) (hR : RightClosed F) (hC : covering F)
    (hCross : CrossOmit 1 (fun _ => F)) :
    HasFourPointHole F ∨ 32*F.card ≤ 9*2^n := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
  have hCov : missingSupport F < 1 := by
    have hc : support F = univ := eq_univ_of_forall fun i => by
      obtain ⟨A,hA,hi⟩ := hC i
      exact mem_biUnion.mpr ⟨A,hA,hi⟩
    simp [missingSupport,hc]
  by_cases hRich : (twoSlice true true F).Nonempty
  · exact Or.inr (density_to_card_bound (rich_twoSlice_density hD hR hCov hCross hRich))
  have he := not_nonempty_iff_eq_empty.mp hRich
  by_cases hSide : missingSupport (twoSlice false true F)<1
  · exact Or.inr (density_to_card_bound (sparse_twoSlice_density hD hR hCov hCross he hSide))
  have hSide' : 1 ≤ missingSupport (twoSlice false true F) := by omega
  by_cases hLargest : missingSupport (threeSlice false false true F)<1
  · exact Or.inr (density_to_card_bound
      (sparse_threeSlice_density hD hR hCov hCross he hSide' hLargest))
  exact Or.inl (four_point_hole_from_slices hR he hSide' (by omega))

end D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
