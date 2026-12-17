/- GID: D5/S3/Combinatorics/SetFamilies/FourWiseMinimumDegree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamilies/FourWiseMinimumDegree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp minimum-degree bound and all equality families for four-wise union. -/

import D5.S3.Combinatorics.SetFamilies.FourWiseLargeTripleDeficit
import D5.S3.Combinatorics.SetFamilies.FourWiseHole

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace D5.S3.Combinatorics.SetFamilies.FourWiseMinimumDegree

open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit (Family degree covering unionDeficitAtLeast)
open _root_.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseLargeTripleDeficit
  (minimum_degree_of_large_triple_deficit subsetClosure_deficit)

private theorem extend_cover_deficit {n k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r)
    {F : Family n} (hC : covering F) (hR : unionDeficitAtLeast F r 1) :
    unionDeficitAtLeast F k (r-k+1) := by
  intro A hA
  let U := univ.biUnion A
  let Z := Uᶜ
  have hsplit : Z.card + U.card = n := by
    simp [Z,Fintype.card_fin]
  by_contra! hDef
  have hfill : k+Z.card ≤ r := by
    change n < U.card+(r-k+1) at hDef
    omega
  let e : Z ≃ Fin Z.card := Z.equivFinOfCardEq rfl
  choose C hC' using hC
  let zero : Fin k := ⟨0,by omega⟩
  let B (j : Fin r) :=
    if hj : j.val < k then A ⟨j.val,hj⟩ else
      if hz : j.val-k < Z.card then C (e.symm ⟨j.val-k,hz⟩) else A zero
  have hB (j : Fin r) : B j∈F := by
    by_cases hj : j.val<k
    · simpa [B,hj] using hA ⟨j.val,hj⟩
    · by_cases hz : j.val-k<Z.card
      · simpa [B,hj,hz] using (hC' (e.symm ⟨j.val-k,hz⟩)).1
      · simpa [B,hj,hz] using hA zero
  have hFull : univ.biUnion B=univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x∈U
    · obtain ⟨j,_,hxj⟩ := mem_biUnion.mp hx
      let idx := j.castLE hkr
      have hi : idx.val < k := j.isLt
      exact mem_biUnion.mpr ⟨idx,mem_univ _,by simpa [B,hi,idx] using hxj⟩
    · let z : Z := ⟨x,mem_compl.mpr hx⟩
      let idx : Fin r := ⟨k+(e z).val,by have := (e z).isLt; omega⟩
      have hidx : ¬ idx.val < k := by dsimp [idx]; omega
      have hEq : idx.val-k=(e z).val := by dsimp [idx]; omega
      have hvalid : idx.val-k<Z.card := hEq ▸ (e z).isLt
      have hev : (⟨idx.val-k,hvalid⟩ : Fin Z.card) = e z := Fin.ext hEq
      apply mem_biUnion.mpr
      refine ⟨idx,mem_univ _,?_⟩
      simpa only [B,dite_eq_right hidx,dite_eq_left hvalid,hev,e.symm_apply_apply] using (hC' x).2
  have hh := hR B hB
  rw [hFull,card_univ,Fintype.card_fin] at hh
  omega

private theorem pair_deficit_gives_hole {n : ℕ} {F : Family n} (hC : covering F)
    (hFour : unionDeficitAtLeast F 4 1) (hPair : unionDeficitAtLeast F 2 3)
    (hLow : ¬ unionDeficitAtLeast F 2 4) :
    ∃ Z : Finset (Fin n), Z.card=3 ∧ ∀ B ∈ F, (B∩Z).card≤1 := by
  unfold unionDeficitAtLeast at hLow
  push Not at hLow
  obtain ⟨A,hAF,hA⟩ := hLow
  let U := univ.biUnion A
  let Z := Uᶜ
  have h₀ := hPair A hAF
  change U.card+3 ≤ n at h₀
  change n < U.card+4 at hA
  have hsplit : Z.card+U.card=n := by
    simp [Z,Fintype.card_fin]
  have hZ : Z.card=3 := by omega
  refine ⟨Z,hZ,fun B hB => ?_⟩
  by_contra! hBsize
  have hrem : (Z \ B).card ≤ 1 := by
    have h := card_sdiff_add_card_inter Z B
    rw [inter_comm] at h
    omega
  have hcoverRest : ∃ C∈F, Z \ B ⊆ C := by
    by_cases hEmpty : Z \ B = ∅
    · exact ⟨A 0,hAF 0,by simp [hEmpty]⟩
    · obtain ⟨x,hx⟩ := card_eq_one.mp
        (by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hEmpty); omega :
          (Z \ B).card=1)
      obtain ⟨C,hCF,hxC⟩ := hC x
      exact ⟨C,hCF,by rw [hx]; exact singleton_subset_iff.mpr hxC⟩
  obtain ⟨C,hCF,hRest⟩ := hcoverRest
  let E : Fin 4 → Finset (Fin n) := ![A 0,A 1,B,C]
  have hE (i : Fin 4) : E i∈F := by
    fin_cases i
    · exact hAF 0
    · exact hAF 1
    · exact hB
    · exact hCF
  have hU : univ.biUnion E=univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x∈U
    · obtain ⟨j,_,hxj⟩ := mem_biUnion.mp hx
      fin_cases j
      · exact mem_biUnion.mpr ⟨0,mem_univ _,hxj⟩
      · exact mem_biUnion.mpr ⟨1,mem_univ _,hxj⟩
    · by_cases hxB : x∈B
      · exact mem_biUnion.mpr ⟨2,mem_univ _,hxB⟩
      · exact mem_biUnion.mpr ⟨3,mem_univ _,hRest (mem_sdiff.mpr ⟨mem_compl.mpr hx,hxB⟩)⟩
  have h := hFour E hE
  rw [hU,card_univ,Fintype.card_fin] at h
  omega

open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseHole
  (braceDaykin minimum_degree_of_three_point_hole)

private theorem covering_of_positive_degree {n : ℕ} {F : Family n}
    (h : ∀ x : Fin n, 2^n ≤ 32*degree F x) : covering F := by
  intro x
  have hp : 0 < (2:ℕ)^n := by positivity
  obtain ⟨A,hA⟩ := card_pos.mp (by have := h x; change 0 < degree F x; omega)
  exact ⟨A,(mem_filter.mp hA).1,(mem_filter.mp hA).2⟩

private theorem four_wise_equality_of_downset {n : ℕ} (hn : 1≤n) (F : Family n)
    (hD : SubsetClosed F) (h4 : unionDeficitAtLeast F 4 1) :
    (∀ x : Fin n, 2^n ≤ 32*degree F x) ↔
      ∃ Z : Finset (Fin n), Z.card = 5 ∧ F = braceDaykin Z := by
  constructor
  · intro hEq
    have hC := covering_of_positive_degree hEq
    have h3 : ¬ unionDeficitAtLeast F 3 3 := by
      intro h3
      obtain ⟨x,_,hx⟩ := minimum_degree_of_large_triple_deficit hn F hC h4 h3
      have hp : 0 < (2:ℝ)^n/32 := by positivity
      have hStrict : (degree F x : ℝ) < (2:ℝ)^n/32 :=
        hx.trans (mul_lt_of_lt_one_left hp (by norm_num))
      have hLower : (2:ℝ)^n ≤ 32*(degree F x : ℝ) := by exact_mod_cast hEq x
      linarith only [hStrict,hLower]
    have h2 : ¬ unionDeficitAtLeast F 2 4 := by
      intro h2
      have h3' : unionDeficitAtLeast F 3 2 :=
        extend_cover_deficit (by decide) (by decide : 3 ≤ 4) hC h4
      obtain ⟨x,hx⟩ :=
        D5.S3.Combinatorics.SetFamilies.FourWiseDeficit.strict_minimum_degree F hC hD h4 h3' h3 h2
      exact (not_lt_of_ge (hEq x)) hx
    have h2' : unionDeficitAtLeast F 2 3 :=
      extend_cover_deficit (by decide) (by decide : 2 ≤ 4) hC h4
    have hHole := minimum_degree_of_three_point_hole F hC hD h4
      (pair_deficit_gives_hole hC h4 h2' h2)
    obtain ⟨x,hx⟩ := hHole.1
    exact hHole.2.mp ⟨⟨x,le_antisymm hx (hEq x)⟩,hEq⟩
  · rintro ⟨Z,hZ,rfl⟩
    have hC : covering (braceDaykin Z) := by
      intro x
      refine ⟨{x},?_ ,mem_singleton_self _⟩
      have hcard := card_le_card (inter_subset_left : ({x}∩Z) ⊆ {x})
      simpa [braceDaykin] using hcard
    obtain ⟨Y,hYZ,hY⟩ := exists_subset_card_eq (s := Z) (show 3 ≤ Z.card by omega)
    have hhole : ∀ A ∈ braceDaykin Z, (A∩Y).card ≤ 1 := by
      intro A hA
      have hsub : A∩Y ⊆ A∩Z := inter_subset_inter (Subset.refl _) hYZ
      exact (card_le_card hsub).trans (by simpa [braceDaykin] using hA)
    exact ((minimum_degree_of_three_point_hole (braceDaykin Z) hC hD h4
      ⟨Y,hY,hhole⟩).2.mpr ⟨Z,hZ,rfl⟩).2

private theorem mem_braceDaykin {n : ℕ} {Z A : Finset (Fin n)} :
    A ∈ braceDaykin Z ↔ (A∩Z).card ≤ 1 := by simp [braceDaykin]

private theorem one_block_point {n : ℕ} {Z B : Finset (Fin n)} {x : Fin n}
    (hx : x∈Z) (hB : B ⊆ Zᶜ) : insert x B ∩ Z = {x} := by
  ext u
  simp only [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨(hu|hu),huz⟩
    · exact hu
    · exact (mem_compl.mp (hB hu) huz).elim
  · rintro rfl
    exact ⟨Or.inl rfl,hx⟩

private theorem insert_sdiff_block {n : ℕ} {Z B : Finset (Fin n)} {x : Fin n}
    (hx : x∈Z) (hB : B ⊆ Zᶜ) : insert x B \ Z = B := by
  ext u
  simp only [mem_sdiff,mem_insert]
  constructor
  · rintro ⟨(rfl|hu),hn⟩
    · exact (hn hx).elim
    · exact hu
  · exact fun hu => ⟨Or.inr hu,mem_compl.mp (hB hu)⟩

private theorem degree_inside_block {n : ℕ} {Z : Finset (Fin n)} {x : Fin n}
    (hx : x∈Z) :
    degree (braceDaykin Z) x = 2^Zᶜ.card := by
  have hImage : Zᶜ.powerset.image (insert x) =
      (braceDaykin Z).filter (fun A => x∈A) := by
    ext A
    constructor
    · intro hA
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
      refine mem_filter.mpr ⟨mem_braceDaykin.mpr ?_,mem_insert_self _ _⟩
      rw [one_block_point hx (mem_powerset.mp hB),card_singleton]
    · intro hA
      obtain ⟨hA,hxA⟩ := mem_filter.mp hA
      refine mem_image.mpr ⟨A.erase x,mem_powerset.mpr ?_,insert_erase hxA⟩
      intro y hy
      apply mem_compl.mpr
      intro hyZ
      obtain ⟨hnx,hyA⟩ := mem_erase.mp hy
      exact hnx ((card_le_one_iff.mp (mem_braceDaykin.mp hA))
        (mem_inter.mpr ⟨hyA,hyZ⟩) (mem_inter.mpr ⟨hxA,hx⟩))
  have hinj : Set.InjOn (insert x) (↑Zᶜ.powerset : Set (Finset (Fin n))) := by
    intro B hB C hC he
    have hb := mem_powerset.mp hB
    have hc := mem_powerset.mp hC
    exact (insert_sdiff_block hx hb).symm.trans ((congrArg (fun A => A\Z) he).trans
      (insert_sdiff_block hx hc))
  unfold degree
  rw [←hImage,card_image_of_injOn hinj,card_powerset]

private theorem degree_saturated_block {n : ℕ} {F : Family n} {Z : Finset (Fin n)}
    (hZ : 2 ≤ Z.card)
    (hSat : ∀ B : Finset (Fin n), (B∩Z).card=1 → B∈F) (x : Fin n) :
    2^Zᶜ.card ≤ degree F x := by
  classical
  by_cases hx : x∈Z
  · let P := Zᶜ.powerset
    have hinj : Set.InjOn (insert x) (↑P : Set (Finset (Fin n))) := by
      intro A hA B hB he
      have ha := insert_sdiff_block hx (mem_powerset.mp hA)
      have hb := insert_sdiff_block hx (mem_powerset.mp hB)
      exact ha.symm.trans ((congrArg (fun C => C\Z) he).trans hb)
    have hin : P.image (insert x) ⊆ F.filter (fun A => x∈A) := by
      intro A hA
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
      refine mem_filter.mpr ⟨hSat _ ?_,mem_insert_self _ _⟩
      rw [one_block_point hx (mem_powerset.mp hB),card_singleton]
    have hc := card_le_card hin
    rw [card_image_of_injOn hinj,card_powerset] at hc
    exact hc
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0<Z.card by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0<(Z.erase a).card by
      have h := card_erase_add_one ha
      omega)
    obtain ⟨hba,hbz⟩ := mem_erase.mp hb
    let f (B : Finset (Fin n)) := if x∈B then insert a B else insert b (insert x B)
    have hx' : x∈Zᶜ := mem_compl.mpr hx
    have hTail (B : Finset (Fin n)) (hB : B ⊆ Zᶜ) : insert x B ⊆ Zᶜ :=
      insert_subset_iff.mpr ⟨hx',hB⟩
    have hn (B : Finset (Fin n)) (hB : B ⊆ Zᶜ) : (f B∩Z).card=1 := by
      by_cases h : x∈B
      · simp only [f,ite_eq_left h,one_block_point ha hB,card_singleton]
      · simp only [f,ite_eq_right h,one_block_point hbz (hTail B hB),card_singleton]
    have hin : Zᶜ.powerset.image f ⊆ F.filter (fun A => x∈A) := by
      intro A hA
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
      exact mem_filter.mpr ⟨hSat _ (hn B (mem_powerset.mp hB)),by
        by_cases h : x∈B <;> simp [f,h]⟩
    have hinj : Set.InjOn f (↑Zᶜ.powerset : Set (Finset (Fin n))) := by
      intro A hA B hB he
      have hA' := mem_powerset.mp hA
      have hB' := mem_powerset.mp hB
      by_cases ha' : x∈A <;> by_cases hb' : x∈B
      · have he' := congrArg (fun C => C\Z) he
        simpa [f,ha',hb',insert_sdiff_block ha hA',insert_sdiff_block ha hB'] using he'
      · have t := congrArg (fun C => C∩Z) he
        have te : ({a} : Finset (Fin n))={b} := by
          simpa only [f,ite_eq_left ha',ite_eq_right hb',
            one_block_point ha hA',one_block_point hbz (hTail B hB')] using t
        exact (hba (mem_singleton.mp (te ▸ mem_singleton_self a)).symm).elim
      · have t := congrArg (fun C => C∩Z) he.symm
        have te : ({a} : Finset (Fin n))={b} := by
          simpa only [f,ite_eq_left hb',ite_eq_right ha',
            one_block_point ha hB',one_block_point hbz (hTail A hA')] using t
        exact (hba (mem_singleton.mp (te ▸ mem_singleton_self a)).symm).elim
      · have t := congrArg (fun C => C\Z) he
        have te : insert x A=insert x B := by
          simpa only [f,ite_eq_right ha',ite_eq_right hb',
            insert_sdiff_block hbz (hTail A hA'),insert_sdiff_block hbz (hTail B hB')] using t
        simpa [erase_insert ha',erase_insert hb'] using congrArg (fun C => C.erase x) te
    have hc := card_le_card hin
    rw [card_image_of_injOn hinj,card_powerset] at hc
    exact hc

private theorem scale_degree {n : ℕ} {Z : Finset (Fin n)} (hZ : Z.card=5) :
    (2:ℕ)^n = 32*2^Zᶜ.card := by
  have h := card_compl_add_card Z
  rw [Fintype.card_fin,hZ] at h
  calc
    _ = 2^(Zᶜ.card+5) := congrArg (fun k : ℕ => 2^k) h.symm
    _ = _ := by rw [pow_add]; norm_num [mul_comm]

theorem four_wise_equality {n : ℕ} (hn : 1≤n) (F : Family n)
    (h : unionDeficitAtLeast F 4 1) :
    (∀ x : Fin n, 2^n ≤ 32*degree F x) ↔
      ∃ Z : Finset (Fin n), Z.card=5 ∧ F ⊆ braceDaykin Z ∧
        ∀ A : Finset (Fin n), (A∩Z).card=1 → A∈F := by
  constructor
  · intro hdeg
    let G := subsetClosure F
    have hsub : F ⊆ G := subset_subsetClosure F
    have hLower (x : Fin n) : 2^n ≤ 32*degree G x := (hdeg x).trans
      (Nat.mul_le_mul_left 32 (card_le_card (filter_subset_filter (fun A => x∈A) hsub)))
    obtain ⟨Z,hZ,he⟩ := (four_wise_equality_of_downset hn G
      (subsetClosure_closed F) (subsetClosure_deficit h)).mp hLower
    rw [he] at hsub
    refine ⟨Z,hZ,hsub,fun A hA => ?_⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A∩Z).card by omega)
    obtain ⟨hxA,hxZ⟩ := mem_inter.mp hx
    have hFilt := filter_subset_filter (fun B : Finset (Fin n) => x∈B) hsub
    have hCard : ((braceDaykin Z).filter (fun B => x∈B)).card ≤
        (F.filter (fun B => x∈B)).card := by
      change degree (braceDaykin Z) x ≤ degree F x
      rw [degree_inside_block hxZ]
      have ha := hdeg x
      rw [scale_degree hZ] at ha
      omega
    have hFiltEq := eq_of_subset_of_card_le hFilt hCard
    have hIn : A∈(braceDaykin Z).filter (fun B => x∈B) :=
      mem_filter.mpr ⟨mem_braceDaykin.mpr hA.le,hxA⟩
    exact (mem_filter.mp (hFiltEq.symm ▸ hIn)).1
  · rintro ⟨Z,hZ,hsub,hs⟩ x
    rw [scale_degree hZ]
    exact Nat.mul_le_mul_left 32 (degree_saturated_block (by omega : 2 ≤ Z.card) hs x)

theorem four_wise_minimum_degree {n : ℕ} (hn : 1≤n) (F : Family n)
    (h : unionDeficitAtLeast F 4 1) : ∃ x : Fin n, 32*degree F x ≤ 2^n := by
  by_contra! hLarge
  obtain ⟨Z,hZ,hSub,_⟩ := (four_wise_equality hn F h).mp (fun x => (hLarge x).le)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Z.card by omega)
  have hFilter := filter_subset_filter (fun A : Finset (Fin n) => x∈A) hSub
  have hDeg : degree F x ≤ degree (braceDaykin Z) x := card_le_card hFilter
  rw [degree_inside_block hx] at hDeg
  exact (not_lt_of_ge (by
    rw [scale_degree hZ]
    exact Nat.mul_le_mul_left 32 hDeg)) (hLarge x)

end D5.S3.Combinatorics.SetFamilies.FourWiseMinimumDegree
