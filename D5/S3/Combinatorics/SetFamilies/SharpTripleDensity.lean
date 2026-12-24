/- GID: D5/S3/Combinatorics/SetFamilies/SharpTripleDensity
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Induction on the ground-set size gives sharp density bounds for triple deficits three and four. -/

import D5.S3.Combinatorics.SetFamilies.CrossUnionSectionCounts

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct

open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit (Family covering)
attribute [local simp] zero_mem_insertBit succ_mem_insertBit tailSet_mem


private theorem self_density_ge_four_of_basis {n t : ℕ} (ht : 4 ≤ t) {F : CubeFamily n}
    (hD : SubsetClosed F) (hR : RightClosed F) (hCross : CrossOmit t (fun _ => F))
    (hBasis : ∀ k ≤ n, ∀ G : CubeFamily k, SubsetClosed G → RightClosed G →
      CrossOmit 4 (fun _ => G) → density G ≤ 1/16) :
    density F ≤ (1/16 : ℝ) * (5/8)^(t-4) := by
  induction n generalizing t with
  | zero =>
    have hEmpty : F = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      have h := hCross (fun _ => A) (fun _ => hA)
      omega
    rw [hEmpty, show density (∅ : CubeFamily 0) = 0 by simp [density]]
    positivity
  | succ n ih =>
    by_cases he : t = 4
    · subst t
      simpa using hBasis _ le_rfl _ hD hR hCross
    · have ht5 : 5 ≤ t := by omega
      have hC0 : CrossOmit (t-1) (fun _ => slice false F) := by
        simpa [sliceFamilies] using slices_cross (show 1 ≤ t by omega) (fun _ => hR) hCross ∅
      have hC1 : CrossOmit (t+2) (fun _ => slice true F) := by
        have h := slices_cross (show 1 ≤ t by omega) (fun _ => hR) hCross univ
        simpa [sliceFamilies,card_univ,Fintype.card_fin,show t+3-1=t+2 by omega] using h
      have hBase (k : ℕ) (hk : k ≤ n) := hBasis k (hk.trans (Nat.le_succ _))
      have h0 := ih (show 4 ≤ t-1 by omega) (slice_out_closed hD false) (slice_rightClosed hR false) hC0 hBase
      have h1 := ih (show 4 ≤ t+2 by omega) (slice_out_closed hD true) (slice_rightClosed hR true) hC1 hBase
      rw [show t-1-4 = t-5 by omega] at h0
      rw [show t+2-4=(t-5)+3 by omega, pow_add] at h1
      rw [show t-4=(t-5)+1 by omega,pow_succ]
      have hnn : 0 ≤ (5/8:ℝ)^(t-5) := by positivity
      have h := density_slice_add F
      norm_num at h1 ⊢
      linarith only [h,h0,h1,hnn]

private theorem tailLimit_four_positive {n : ℕ} {F : Family n} (hD : SubsetClosed F)
    (hR : RightClosed F) (hG : CrossOmit 4 (fun _ => F)) : density F ≤ 3/32 := by
  have h := shifted_product_density_bound (by decide : 1 ≤ 4) (fun _ => hD) (fun _ => hR) hG
  change (∏ _ : Fin 3, density F) ≤ _ at h
  rw [Fin.prod_univ_three] at h
  by_contra! hc
  have hh := pow_lt_pow_left₀ hc (by norm_num : (0:ℝ) ≤ 3/32) (by decide : 3 ≠ 0)
  norm_num at h hh
  nlinarith only [h,hh]

private theorem false_slice_cross_one {n : ℕ} {F : Family (n+1)}
    (hR : RightClosed F) (hF : CrossOmit 2 (fun _ => F)) :
    CrossOmit 1 (fun _ => slice false F) := by
  simpa using slices_cross (by decide : 1 ≤ 2) (fun _ => hR) hF (∅ : Finset (Fin 3))

private theorem true_slice_cross_four {n : ℕ} {F : Family (n+1)}
    (hR : RightClosed F) (hF : CrossOmit 2 (fun _ => F)) :
    CrossOmit 4 (fun _ => slice true F) := by
  simpa using slices_cross (by decide : 1 ≤ 2) (fun _ => hR) hF (univ : Finset (Fin 3))

private theorem lift_pair {n : ℕ} {x y : Fin n} :
    insertBit false {x,y} = {x.succ,y.succ} := by
  ext z
  refine Fin.cases (by simp [Fin.succ_ne_zero,Ne.symm]) (fun j => ?_) z
  simp [Fin.succ_inj]

private theorem hole_support_disjoint {n : ℕ} {F : Family (n+1)}
    (hD : SubsetClosed F) (hR : RightClosed F)
    {Z : Finset (Fin n)} (hZ : Z.card=4)
    (hHole : ∀ A ∈ slice false F, (A∩Z).card ≤ 1) :
    Z ⊆ (support (slice true F))ᶜ := by
  intro x hx
  apply mem_compl.mpr
  intro hs
  obtain ⟨A,hA,hxA⟩ := member_of_support hs
  have h0x : ({0,x.succ} : Finset (Fin (n+1)))∈F := by
    apply hD (insertBit true A) (_root_.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct.mem_slice.mp hA)
    apply insert_subset_iff.mpr
    exact ⟨(zero_mem_insertBit true A).mpr rfl,
      singleton_subset_iff.mpr ((succ_mem_insertBit true A x).mpr hxA)⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Z.erase x).card by
    have h := card_erase_add_one hx
    omega)
  obtain ⟨hyx,hyZ⟩ := mem_erase.mp hy
  have hpairF : ({x.succ,y.succ} : Finset (Fin (n+1))) ∈ F := by
    have hnot : y.succ ∉ ({0,x.succ} : Finset (Fin (n+1))) := by
      simp [Fin.succ_ne_zero,Fin.succ_inj,hyx]
    have hnew := hR _ h0x 0 (mem_insert_self _ _) y.succ hnot (Fin.succ_pos y)
    rw [show ({x.succ,y.succ} : Finset (Fin (n+1))) = {y.succ,x.succ} from pair_comm _ _]
    simpa [Fin.succ_ne_zero,Ne.symm] using hnew
  have hpair : ({x,y} : Finset (Fin n)) ∈ slice false F := by
    apply _root_.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct.mem_slice.mpr
    rwa [lift_pair]
  have h := hHole _ hpair
  exact hyx ((card_le_one_iff.mp h)
    (mem_inter.mpr ⟨by simp,hyZ⟩) (mem_inter.mpr ⟨by simp,hx⟩))

private theorem hole_density_upper {n : ℕ} {F : Family n} {Z : Finset (Fin n)}
    (hZ : Z.card=4) (h : ∀ A ∈ F, (A∩Z).card ≤ 1) : density F ≤ 5/16 := by
  let pattern : Finset (Finset (Fin n)) := insert ∅ (Z.image fun z => {z})
  let f (A : Finset (Fin n)) := (A∩Z,A \ Z)
  have hsub : F.image f ⊆ pattern ×ˢ Zᶜ.powerset := by
    rintro _ hm
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hm
    apply mem_product.mpr
    constructor
    · change A ∩ Z ∈ pattern
      have hsz := h A hA
      by_cases hEmpty : (A∩Z).card=0
      · rw [card_eq_zero.mp hEmpty]
        exact mem_insert_self _ _
      · obtain ⟨z,hz⟩ := card_eq_one.mp (by omega : (A∩Z).card=1)
        have hMem : z∈A∩Z := hz.symm ▸ mem_singleton_self z
        exact mem_insert_of_mem (mem_image.mpr ⟨z,(mem_inter.mp hMem).2,hz.symm⟩)
    · exact mem_powerset.mpr (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2)
  have hinj : Function.Injective f := by
    intro A B he
    have h1 : A∩Z=B∩Z := congrArg Prod.fst he
    have h2 : A \ Z=B \ Z := congrArg Prod.snd he
    ext x
    by_cases hx : x∈Z
    · have hm := congrArg (fun T : Finset (Fin n) => x∈T) h1
      simpa [hx] using hm
    · have hm := congrArg (fun T : Finset (Fin n) => x∈T) h2
      simpa [hx] using hm
  have hc : pattern.card ≤ 5 := by
    have hInsert : pattern.card ≤ (Z.image fun z => ({z} : Finset (Fin n))).card+1 :=
      card_insert_le _ _
    have he : (Z.image fun z => ({z} : Finset (Fin n))).card ≤ Z.card := card_image_le
    omega
  have hbound := card_le_card hsub
  rw [card_image_of_injective _ hinj,card_product,card_powerset,card_compl,Fintype.card_fin,hZ] at hbound
  have hn : 4 ≤ n := by
    have hle := card_le_univ Z
    simpa [hZ,Fintype.card_fin] using hle
  have hpow : (2:ℕ)^n = 2^(n-4)*16 := by
    conv_lhs => rw [show n=n-4+4 by omega,pow_add]
    norm_num
  have hcast : (16:ℕ)*F.card ≤ 5*2^n := by
    rw [hpow]
    have hh := Nat.mul_le_mul_right (2^(n-4)) hc
    omega
  unfold density
  rw [div_le_iff₀ (by positivity)]
  have hReal : (16:ℝ)*F.card ≤ 5*(2:ℝ)^n := by exact_mod_cast hcast
  linarith

private theorem shifted_covering_two_density {n : ℕ} {F : Family n} (hD : SubsetClosed F)
    (hR : RightClosed F) (hC : covering F) (hF : CrossOmit 2 (fun _ => F)) :
    density F ≤ 3/16 := by
  classical
  cases n with
  | zero =>
    by_cases hU : F.Nonempty
    · obtain ⟨A,hA⟩ := hU
      have h := hF (fun _ => A) (fun _ => hA)
      omega
    · norm_num [density,not_nonempty_iff_eq_empty.mp hU]
  | succ n =>
    let G := slice false F
    let H := slice true F
    have hGcov : covering G := by
      have hFull : missingSupport G < 1 := zero_slice_covering hD hR (covering_missingSupport hC)
      intro j
      have hm : j∈support G := by
        by_contra! h
        have hc := card_pos.mpr ⟨j,mem_compl.mpr h⟩
        change 0 < missingSupport G at hc
        omega
      exact member_of_support hm
    have hG0 : (∅ : Finset (Fin n)) ∈ G := by
      obtain ⟨A,hA,_⟩ := hC (0 : Fin (n+1))
      exact _root_.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct.mem_slice.mpr (hD A hA _ (by simp [insertBit,liftSet]))
    have hFour : 4 ≤ n := by
      by_contra! hn
      choose A hA using hGcov
      let B (j : Fin 3) := if hj : j.val<n then A ⟨j.val,hj⟩ else ∅
      have hB (j : Fin 3) : B j∈G := by
        by_cases hj : j.val<n
        · exact by simpa [B,hj] using (hA ⟨j.val,hj⟩).1
        · simpa [B,hj] using hG0
      have hFull : univ.biUnion B = univ := by
        apply eq_univ_of_forall
        intro j
        let idx : Fin 3 := ⟨j.val,j.isLt.trans_le (by omega)⟩
        have hidx : idx.val<n := j.isLt
        exact mem_biUnion.mpr ⟨idx,mem_univ _,by simpa [B,hidx,idx] using (hA j).2⟩
      have hm := false_slice_cross_one hR hF B hB
      rw [hFull,card_univ,Fintype.card_fin] at hm
      omega
    have hz := density_or_four_point_hole hFour (slice_out_closed hD false) hGcov
      (false_slice_cross_one hR hF)
    have havg := density_slice_add F
    change density F = (density H+density G)/2 at havg
    rcases hz with ⟨Z,hZ,hHole⟩|hBound
    · have hG' := hole_density_upper (F := G) hZ hHole
      have hsub := hole_support_disjoint hD hR hZ hHole
      have hmiss : 4 ≤ missingSupport H := by
        rw [←hZ]
        exact card_le_card hsub
      have hH' := density_le_missingSupport H hmiss
      norm_num at hH'
      linarith
    · have hG' : density G ≤ 9/32 := by
        unfold density
        rw [div_le_iff₀ (by positivity)]
        have hc : (32:ℝ)*G.card ≤ 9*(2:ℝ)^n := by exact_mod_cast hBound
        linarith
      have hH' := tailLimit_four_positive (slice_out_closed hD true) (slice_rightClosed hR true)
        (true_slice_cross_four hR hF)
      linarith

private abbrev SharpFourInDimension (n : ℕ) : Prop :=
  ∀ F : Family n, SubsetClosed F → RightClosed F → CrossOmit 4 (fun _ => F) → density F ≤ 1/16

private theorem covering_three_density_of_covering_sections {n : ℕ} {F : Family (5+n)}
    (hD : SubsetClosed F) (hR : RightClosed F) (hC : covering F)
    (hF : CrossOmit 3 (fun _ => F))
    (hLinks : ∀ i : Fin 5, covering (sectionAt F {i}))
    (hBasis : ∀ k ≤ n, SharpFourInDimension k) : density F ≤ 7/64 := by
  let Q := terminalPair 5 (by decide)
  have hQ : Q.card = 2 := terminalPair_card 5 (by decide)
  have hEmptyQ := empty_and_pair_density_sum hC hF (by decide) rfl hQ
  have h₂ := sectionDensityAtCard_two_le F hQ (1/16) (by
    intro P hP hne
    exact hBasis n le_rfl _ (sectionAt_closed hD P) (sectionAt_rightClosed hR P)
      (sectionDeficit_of_nonterminal_pair hR hF (by decide) rfl hP hne))
  have h₁ := five_singleton_density_sum hD hR hC hF hLinks
  rw [← sectionDensityAtCard_one] at h₁
  have hlarge (k : ℕ) (hk : 3 ≤ k) : sectionDensityAtCard F k ≤ (Nat.choose 5 k : ℝ) * (1/64) := by
    apply sectionDensityAtCard_le
    intro P hP
    have h := sectionDeficit_of_large_pattern hR hF (by decide) (P := P) (by omega)
    have h' := self_density_ge_four_of_basis (by decide : 4 ≤ 7) (sectionAt_closed hD P) (sectionAt_rightClosed hR P)
      (cross_deficit_mono (by omega) h) hBasis
    exact h'.trans (by norm_num)
  have h₃ := hlarge 3 (by decide)
  have h₄ := hlarge 4 (by decide)
  have h₅ := hlarge 5 (by decide)
  have he := sectionDensityAtCard_partition F
  rw [show (5:ℕ)+1=6 by decide] at he
  norm_num [sum_range_succ,sectionDensityAtCard_zero,Nat.choose] at he h₂ h₃ h₄ h₅
  linarith only [hEmptyQ,h₁,h₂,h₃,h₄,h₅,he]

private theorem covering_four_density_of_covering_sections {n : ℕ} {F : Family (6+n)}
    (hD : SubsetClosed F) (hR : RightClosed F) (hC : covering F)
    (hF : CrossOmit 4 (fun _ => F))
    (hLinks : ∀ i : Fin 6, covering (sectionAt F {i}))
    (hBasis : ∀ k ≤ n, SharpFourInDimension k) : density F ≤ 1/16 := by
  let Q := terminalPair 6 (by decide)
  have hQ : Q.card = 2 := terminalPair_card 6 (by decide)
  have hEmptyQ := empty_and_pair_density_sum hC hF (by decide) rfl hQ
  have h₂ordinary := sectionDensityAtCard_two_le F hQ (1/16) (by
    intro P hP hne
    exact hBasis n le_rfl _ (sectionAt_closed hD P) (sectionAt_rightClosed hR P)
      (sectionDeficit_of_nonterminal_pair hR hF (by decide) rfl hP hne))
  have h₁ := six_singleton_density_sum hD hR hC hF hLinks
  rw [← sectionDensityAtCard_one] at h₁
  have hlarge (k : ℕ) (hk : 3 ≤ k) :
      sectionDensityAtCard F k ≤ (Nat.choose 6 k : ℝ) * ((1/16)*(5/8)^(3*k-6)) := by
    apply sectionDensityAtCard_le
    intro P hP
    have h := sectionDeficit_of_large_pattern hR hF (by decide) (P := P) (by omega)
    have h' := self_density_ge_four_of_basis (by omega : 4 ≤ 4+3*P.card-6)
        (sectionAt_closed hD P) (sectionAt_rightClosed hR P) h hBasis
    rwa [show 4+3*P.card-6-4=3*k-6 by omega] at h'
  have h₃ := hlarge 3 (by decide)
  have h₄ := hlarge 4 (by decide)
  have h₅ := hlarge 5 (by decide)
  have h₆ := hlarge 6 (by decide)
  have he := sectionDensityAtCard_partition F
  rw [show (6:ℕ)+1=7 by decide] at he
  norm_num [sum_range_succ,sectionDensityAtCard_zero] at he
  norm_num [Nat.choose] at h₂ordinary h₃ h₄ h₅ h₆
  by_cases hSmall : density (sectionAt F ∅) ≤ 1/2
  · by_cases hQSmall : density (sectionAt F Q) ≤ 1/4
    · linarith only [he,hSmall,hQSmall,h₁,h₂ordinary,h₃,h₄,h₅,h₆]
    · have h₂sharp := sectionDensityAtCard_two_le F hQ (3/400) (by
        intro P hP hne
        let G : Fin 3 → Family n := ![sectionAt F Q,sectionAt F Q,sectionAt F P]
        have hd : ∀ j, SubsetClosed (G j) := by
          intro j
          fin_cases j <;> exact sectionAt_closed hD _
        have hr : ∀ j, RightClosed (G j) := by
          intro j
          fin_cases j <;> exact sectionAt_rightClosed hR _
        have hcg : CrossOmit 4 G := crossDeficit_with_terminal_pair hR hF (by decide) rfl hP hQ hne
        have hProd := shifted_product_density_bound (by decide : 1 ≤ 4) hd hr hcg
        change (∏ j : Fin 3, density (G j)) ≤ _ at hProd
        rw [Fin.prod_univ_three] at hProd
        change density (sectionAt F Q) * density (sectionAt F Q) * density (sectionAt F P) ≤ _ at hProd
        norm_num at hProd
        have hq : (1/16:ℝ) ≤ density (sectionAt F Q) * density (sectionAt F Q) := by
          have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) (le_of_lt (lt_of_not_ge hQSmall)) 2
          nlinarith only [hs]
        have hh := mul_le_mul_of_nonneg_right hq (density_nonneg (sectionAt F P))
        linarith only [hh,hProd])
      norm_num [Nat.choose] at h₂sharp
      linarith only [he,hEmptyQ,h₁,h₂sharp,h₃,h₄,h₅,h₆]
  · have hz (k : ℕ) (hk : 3 ≤ k) : sectionDensityAtCard F k ≤ 0 := by
      simpa using sectionDensityAtCard_le F k 0 (by
        intro P hP
        have h := large_sections_empty_of_big_empty hR hF (by decide) rfl
          (lt_of_not_ge hSmall) (by omega : 3 ≤ P.card)
        simp [h,density])
    linarith only [he,hEmptyQ,h₁,h₂ordinary,hz 3 (by decide),hz 4 (by decide),
      hz 5 (by decide),hz 6 (by decide)]

private abbrev CoveringThreeInDimension (n : ℕ) : Prop :=
  ∀ F : Family n, SubsetClosed F → RightClosed F → covering F →
    CrossOmit 3 (fun _ => F) → density F ≤ 7/64

private theorem covering_of_missingSupport_lt_one {n : ℕ} {F : Family n}
    (hF : missingSupport F < 1) : covering F := by
  intro i
  apply member_of_support
  by_contra hi
  have hp : 0 < missingSupport F := card_pos.mpr ⟨i,mem_compl.mpr hi⟩
  omega

private theorem three_more_than_deficit {n t : ℕ} (ht : 3 ≤ t) {F : Family n}
    (hC : covering F) (hN : F.Nonempty) (hF : CrossOmit t (fun _ => F)) : t+3 ≤ n := by
  obtain ⟨B,hB⟩ := hN
  have htn : t ≤ n := by
    have h := hF (fun _ => B) (fun _ => hB)
    omega
  let p (j : Fin 3) : Fin n := ⟨j.val,by omega⟩
  have hp : Function.Injective p := by
    intro j k h
    apply Fin.ext
    exact congrArg (fun x : Fin n => x.val) h
  choose A hA hAp using (fun j : Fin 3 => hC (p j))
  have hs : univ.image p ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨j,mem_univ _,hAp j⟩
  have hl := card_le_card hs
  rw [card_image_of_injective _ hp,card_univ,Fintype.card_fin] at hl
  have h := hF A hA
  omega

private theorem startingLink_missingSupport_of_missing_pair {m n : ℕ} [NeZero m]
    (hm : 1 ≤ m) {F : Family (m+(n+1))}
    (hD : SubsetClosed F) (hR : RightClosed F)
    (hSparse : glue (m := m) (n := n+1) {0} {0} ∉ F) :
    m ≤ missingSupport (slice true F) := by
  let i : Fin (m+n) := ⟨m-1,by omega⟩
  have hmiss : i ∉ support (slice true F) := by
    intro hi
    obtain ⟨A,hA,hiA⟩ := member_of_support hi
    have hsingle := slice_out_closed hD true A hA {i} (singleton_subset_iff.mpr hiA)
    have he : insertBit true ({i} : Finset (Fin (m+n))) =
        glue (m := m) (n := n+1) {0} {0} := by
      have hfirst : headEmb m (n+1) (0 : Fin m) = 0 := by
        apply Fin.ext
        rfl
      have hsecond : tailEmb m (n+1) (0 : Fin (n+1)) = i.succ := by
        apply Fin.ext
        change m+0=(m-1)+1
        omega
      simp [insertBit,liftSet,glue,hfirst,hsecond]
    exact hSparse (he ▸ mem_slice.mp hsingle)
  have hs : Iic i ⊆ (support (slice true F))ᶜ := by
    intro j hj
    apply mem_compl.mpr
    intro hSupp
    rcases (mem_Iic.mp hj).lt_or_eq with hj' | rfl
    · exact hmiss (support_upward (slice_rightClosed hR true) hSupp hj')
    · exact hmiss hSupp
  have hcard := card_le_card hs
  rw [Fin.card_Iic] at hcard
  change m-1+1 ≤ missingSupport (slice true F) at hcard
  omega

private theorem self_three_density {n : ℕ} {F : Family n} (hD : SubsetClosed F)
    (hR : RightClosed F) (hG : CrossOmit 3 (fun _ => F)) : density F ≤ 1/8 := by
  have h := shifted_product_density_bound (by decide : 1 ≤ 3) (fun _ => hD) (fun _ => hR) hG
  change (∏ _ : Fin 3, density F) ≤ _ at h
  rw [Fin.prod_univ_three] at h
  by_contra! hc
  have hh := pow_lt_pow_left₀ hc (by norm_num : (0:ℝ) ≤ 1/8) (by decide : 3 ≠ 0)
  norm_num at h hh
  nlinarith only [h,hh]

private theorem false_slice_cross {n t : ℕ} (ht : 1 ≤ t) {F : Family (n+1)}
    (hR : RightClosed F) (hF : CrossOmit t (fun _ => F)) :
    CrossOmit (t-1) (fun _ => slice false F) := by
  simpa [sliceFamilies] using slices_cross ht (fun _ => hR) hF ∅

theorem sharp_three_and_four_density (n : ℕ) :
    CoveringThreeInDimension n ∧ SharpFourInDimension n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · intro F hD hR hC hF
      by_cases hN : F.Nonempty
      · have hdim := three_more_than_deficit (by decide : 3 ≤ 3) hC hN hF
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 6 ≤ n by omega)
        have hEq : n = 5+(k+1) := by omega
        clear hk
        subst n
        by_cases hPair : glue (m := 5) (n := k+1) {0} {0} ∈ F
        · apply covering_three_density_of_covering_sections hD hR hC hF
          · exact sectionAt_cov_of_lowest_pair hR (fun j => Fin.zero_le j) hPair
          · exact fun d hd => (ih d (by omega)).2
        · have hMiss := startingLink_missingSupport_of_missing_pair (by decide : 1 ≤ 5) hD hR hPair
          have hLink := density_le_missingSupport (slice true F) hMiss
          norm_num at hLink
          have hCov := covering_of_missingSupport_lt_one
            (zero_slice_covering hD hR (covering_missingSupport hC))
          have h0 := shifted_covering_two_density (slice_out_closed hD false)
            (slice_rightClosed hR false) hCov (false_slice_cross (by decide : 1≤3) hR hF)
          linarith only [density_slice_add F,h0,hLink]
      · norm_num [not_nonempty_iff_eq_empty.mp hN,density]
    · intro F hD hR hF
      cases n with
      | zero =>
        have hEmpty : F = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro A hA
          have h := hF (fun _ => A) (fun _ => hA)
          omega
        simp [hEmpty,density]
      | succ d =>
        have hFalse : CrossOmit 3 (fun _ => slice false F) :=
          false_slice_cross (by decide : 1 ≤ 4) hR hF
        by_cases hC : covering F
        · have hN : F.Nonempty := by obtain ⟨A,hA,_⟩ := hC 0; exact ⟨A,hA⟩
          have hdim := three_more_than_deficit (by decide : 3 ≤ 4) hC hN hF
          obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ d by omega)
          change Family (6+(k+1)) at F
          by_cases hPair : glue (m := 6) (n := k+1) {0} {0} ∈ F
          · apply covering_four_density_of_covering_sections hD hR hC hF
            · exact sectionAt_cov_of_lowest_pair hR (fun j => Fin.zero_le j) hPair
            · exact fun r hr => (ih r (by omega)).2
          · have hMiss := startingLink_missingSupport_of_missing_pair (by decide : 1 ≤ 6) hD hR hPair
            have hLink := density_le_missingSupport (slice true F) hMiss
            norm_num at hLink
            have hCov := covering_of_missingSupport_lt_one
              (zero_slice_covering hD hR (covering_missingSupport hC))
            have h0 := (ih _ (Nat.lt_succ_self _)).1 _ (slice_out_closed hD false)
              (slice_rightClosed hR false) hCov hFalse
            linarith only [density_slice_add F,h0,hLink]
        · have hmiss : (0 : Fin (d+1)) ∉ support F := by
            intro h0
            apply hC
            exact covering_of_missingSupport_lt_one ((zero_mem_support_iff hR).mp h0)
          have hZero : density (slice true F) = 0 := by simp [contains_slice_empty hmiss,density]
          have h0 := self_three_density (slice_out_closed hD false) (slice_rightClosed hR false) hFalse
          linarith only [density_slice_add F,h0,hZero]

end D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
