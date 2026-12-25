/- GID: D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Envy-free-up-to-two complete allocations exist for up to four agents with nonnegative additive values. -/

import D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo.MaximumSize

/-!
# Envy-free allocation after deleting any two goods

Ashuri, Gkatzelis and Sgouritsa, arXiv:2412.00254v2, Theorem 3.1
and Section 4. The additive extremal argument follows AlyciaBHZ's
Lean4Human 9CBB discussion (CC BY 4.0):
https://github.com/lean4human/L4H-20261222-082522-9CBB-EnvyFreeUpToAnyTwoGoodsForAtMostFourAgents/issues/2#issuecomment-7944571671
The Lean formalization and proof decomposition were developed for 9CBB.
-/

namespace D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo

-- StageLastExchange
section
namespace Construction

open Finset

variable {m : Nat}

private theorem last_stage_exchange {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    {t : ℝ} (ht : maximal_bound v t) {A B C D : Finset (Fin m)} {i j : Fin 4}
    (st : LastStage v t A B C D i j) (hiLow : trim 1 (v i) C < value (v i) A)
    {a h k K : Fin m} (ha : a ∈ C) (hamin : ∀ c ∈ C, v j a ≤ v j c)
    (hh : h ∈ D) (hhmin : ∀ d ∈ D, v j h ≤ v j d)
    (hk : k ∈ D) (hkmin : ∀ d ∈ D, v i k ≤ v i d)
    (hK : K ∈ D.erase k) (hKmin : ∀ d ∈ D.erase k, v i K ≤ v i d)
    (haK : v i K < v i a) (hCase : v j a < v j h)
    (hShift : trim 1 (v j) D < trim 1 (v j) (insert h C)) : False := by
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  obtain ⟨⟨⟨hi,hj,hij,hp,hA,hB,_,_,_,_⟩,_,_,_⟩,_,_,hiA,hiB,hjA,hjB⟩ := st
  have hCD : Disjoint C D := hp.2.2 2 3 (by decide)
  have hhC : h ∉ C := fun hm => disjoint_left.mp hCD hm hh
  have hDsize : 2 < D.card := by
    by_contra! hz
    rw [trim_small hz] at hjA
    exact not_lt_of_ge (value_nonneg (hn j) _) hjA
  have hDjV := least_item_double_bound (hn j) hh hhmin (by omega)
  have hDjTrim := trim_one_erase_value (hn j) hh hhmin
  have hDjA : value (v j) A + v j h < trim 1 (v j) D := by linarith
  have hDjB : value (v j) B + v j h < trim 1 (v j) D := by linarith
  have hMinNew : ∀ c ∈ insert h C, v j a ≤ v j c := by
    intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact hCase.le
    · exact hamin c hc
  have hTrimNew := trim_one_erase_value (hn j) (show a ∈ insert h C from mem_insert_of_mem ha) hMinNew
  have hha : h ≠ a := fun he => hhC (he.symm ▸ ha)
  have hValueNew : value (v j) ((insert h C).erase a) = v j h + value (v j) (C.erase a) := by
    rw [erase_insert_of_ne hha]
    exact sum_insert (fun hm => hhC (erase_subset _ _ hm))
  have hjBaseA : value (v j) A < value (v j) (C.erase a) := by linarith
  have hjBaseB : value (v j) B < value (v j) (C.erase a) := by linarith
  let W := (D.erase k).erase K
  have hWD : W ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
  have hkW : k ∉ W := fun hm => (mem_erase.mp (erase_subset _ _ hm)).1 rfl
  have hKW : K ∉ W := notMem_erase _ _
  have hK' : K ∈ D := erase_subset _ _ hK
  have hki : v i k ≤ v i K := hkmin K hK'
  have hWval : trim 2 (v i) D = value (v i) W := by
    rw [← trim_erase_min (k := 1) hk hkmin]
    exact trim_one_erase_value (hn i) hK hKmin
  have hWj : value (v j) W ≤ trim 1 (v j) D :=
    (value_mono (hn j) (erase_subset K (D.erase k))).trans (trim_erase_value_le hk)
  obtain ⟨x,y,hxy,hOrd⟩ : ∃ x y, ((x = k ∧ y = K) ∨ (x = K ∧ y = k)) ∧ v j x ≤ v j y := by
    rcases le_total (v j k) (v j K) with h | h
    · exact ⟨k,K,Or.inl ⟨rfl,rfl⟩,h⟩
    · exact ⟨K,k,Or.inr ⟨rfl,rfl⟩,h⟩
  have hne : x ≠ y := by
    have he := (mem_erase.mp hK).1
    rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact he.symm
    · exact he
  have hxD : x ∈ D := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
  have hyD : y ∈ D := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
  have hxW : x ∉ W := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
  have hyW : y ∉ W := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
  have hxi : v i x ≤ v i K := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> first | exact hki | rfl
  have hyi : v i y ≤ v i K := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> first | exact hki | rfl
  have hxC : x ∉ C := fun hm => disjoint_left.mp hCD hm hxD
  have hyC : y ∉ C := fun hm => disjoint_left.mp hCD hm hyD
  have haD : a ∉ D := disjoint_left.mp hCD ha
  let U := swapPiece C y a
  let V := insert a W
  have hU : U ⊆ (C ∪ D).erase x := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact mem_erase.mpr ⟨hne.symm,mem_union_right _ hyD⟩
    · have hc := erase_subset _ _ hr
      exact mem_erase.mpr ⟨fun he => hxC (he ▸ hc),mem_union_left _ hc⟩
  have hV : V ⊆ (C ∪ D).erase x := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact mem_erase.mpr ⟨fun he => hxC (he ▸ ha),mem_union_left _ ha⟩
    · exact mem_erase.mpr ⟨fun he => hxW (he ▸ hr),mem_union_right _ (hWD hr)⟩
  have hDis : Disjoint U V := by
    apply disjoint_insert_left.mpr
    have hya : y ≠ a := fun he => hyC (he.symm ▸ ha)
    refine ⟨by simp [V,hyW,hya],?_⟩
    exact disjoint_insert_right.mpr ⟨notMem_erase _ _,hCD.mono (erase_subset _ _) hWD⟩
  obtain ⟨hxA,hFour⟩ := quad_repartition_after_pick hp.2.2 (mem_union_right C hxD) hU hV hDis
  have valA (r : Fin 4) : value (v r) (insert x A) = v r x + value (v r) A :=
    sum_insert hxA
  have valU (r : Fin 4) : value (v r) U = v r y + value (v r) (C.erase a) :=
    sum_insert (fun hm => hyC (erase_subset _ _ hm))
  have valV (r : Fin 4) : value (v r) V = v r a + value (v r) W :=
    sum_insert (fun hm => haD (hWD hm))
  have hiUc := trim_erase_value_le (u := v i) ha
  have hjMin : ∀ d ∈ V, v j a ≤ v j d := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact le_rfl
    · exact hCase.le.trans (hhmin _ (hWD hd))
  have hjV : trim 1 (v j) V = value (v j) W := by
    rw [trim_one_erase_value (hn j) (mem_insert_self _ _) hjMin]
    have haW : a ∉ W := fun hm => haD (hWD hm)
    simp [erase_eq_of_notMem haW]
  have hI : Supports 1 (v i) ![insert x A,B,U,V] 3 := by
    have hAP : value (v i) (insert x A) ≤ value (v i) V := by linarith [valA i,valV i]
    have hBP : value (v i) B ≤ value (v i) V := by linarith [valV i,hn i a]
    have hUP : value (v i) U ≤ value (v i) V := by linarith [valU i,valV i]
    exact supports_four.mpr ⟨(trim_le_full (hn i) _).trans hAP,
      (trim_le_full (hn i) _).trans hBP,(trim_le_full (hn i) _).trans hUP,trim_le_full (hn i) _⟩
  have hJ : Supports 1 (v j) ![insert x A,B,U,V] 2 := by
    have hAU : value (v j) (insert x A) ≤ value (v j) U := by linarith [valA j,valU j]
    have hBU : value (v j) B ≤ value (v j) U := by linarith [valU j,hn j y]
    have hVU : trim 1 (v j) V ≤ value (v j) U := by linarith [valU j,hhmin y hyD]
    exact supports_four.mpr ⟨(trim_le_full (hn j) _).trans hAU,
      (trim_le_full (hn j) _).trans hBU,trim_le_full (hn j) _,hVU⟩
  exact forbid_four_two ht hFour hj hi hij.symm hJ hI (by linarith [valA 0,pos 0 x]) hB

end Construction
end


-- StageLastMatching
section
namespace Construction

open Finset

variable {m : Nat}

private theorem last_stage_match_after_move {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    {t : ℝ} (ht : maximal_bound v t) {A B C D : Finset (Fin m)} {i j : Fin 4}
    (st : LastStage v t A B C D i j) (hiLow : trim 1 (v i) C < value (v i) A)
    {g a h k : Fin m} (hg : g ∈ C) (hgmin : ∀ c ∈ C, v i g ≤ v i c)
    (hamin : ∀ c ∈ C, v j a ≤ v j c)
    (hh : h ∈ D) (hhmin : ∀ d ∈ D, v j h ≤ v j d)
    (hk : k ∈ D) (hkmin : ∀ d ∈ D, v i k ≤ v i d) (hkh : k ≠ h)
    (hCase : v j h < v j a)
    (hShift : trim 1 (v j) D < trim 1 (v j) (insert h C)) :
    ∃ P : Fin m → Fin 4, IsEFkX 2 v P := by
  classical
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  have hMargin := last_stage_margin pos ht st hh hhmin
  have hiH := (st.order g hg h hh).2 (hCase.trans_le (hamin g hg))
  obtain ⟨⟨⟨hi,hj,hij,hp,hA,hB,h0A,_,hI,_⟩,hjBest,_,_⟩,_,_,_,_,hjA,hjB⟩ := st
  have hPart := move_last_partition hp hh
  have hIns : h ∉ C := fun hm => disjoint_left.mp (hp.2.2 2 3 (by decide)) hm hh
  let C' := insert h C
  let D' := D.erase h
  have heC : C'.erase h = C := by simp [C',hIns]
  have hjNewMin : ∀ c ∈ C', v j h ≤ v j c := by
    intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact le_rfl
    · exact hCase.le.trans (hamin c hc)
  have hiNewMin : ∀ c ∈ C', v i h ≤ v i c := by
    intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact le_rfl
    · exact hiH.le.trans (hgmin c hc)
  have hJq : trim 2 (v j) C' = trim 1 (v j) C := by
    rw [← trim_erase_min (k := 1) (mem_insert_self h C) hjNewMin,heC]
  have hIq : trim 2 (v i) C' = trim 1 (v i) C := by
    rw [← trim_erase_min (k := 1) (mem_insert_self h C) hiNewMin,heC]
  have hDJ : trim 1 (v j) D = value (v j) D' := trim_one_erase_value (hn j) hh hhmin
  have hDJtrim : trim 1 (v j) D' = trim 2 (v j) D := trim_erase_min hh hhmin
  have hDne : D'.Nonempty := by
    by_contra! he
    rw [← hDJtrim, trim_small (by simp [he])] at hjA
    exact not_lt_of_ge (value_nonneg (hn j) A) hjA
  have h0C := first_transfer hn (pos 0) ht hPart.2.2 hj hA hB hDne
    (hjA.le.trans_eq hDJtrim.symm)
    ((trim_le_full (hn j) B).trans (hjB.le.trans (hDJtrim.symm.trans_le (trim_le_full (hn j) _))))
    (hJq.trans_le ((hjBest 2).trans_eq hDJ))
  have h0D : trim 1 (v 0) D' ≤ t := (trim_mono (erase_subset h D)).trans (hA ▸ h0A 3)
  have h0 := supports_first_pair (hn 0) hA hB (hA ▸ h0A 1) h0C h0D
  have hJval : value (v j) D' < value (v j) C' :=
    hDJ.symm.trans_lt (hShift.trans_le (trim_le_full (hn j) _))
  have hJCA : trim 2 (v j) A ≤ value (v j) D' :=
    (trim_le_full (hn j) _).trans (hjA.le.trans (hDJtrim.symm.trans_le (trim_le_full (hn j) _)))
  have hJCB : trim 2 (v j) B ≤ value (v j) D' := by
    have hB' : value (v j) B ≤ value (v j) D' :=
      hjB.le.trans (hDJtrim.symm.trans_le (trim_le_full (hn j) _))
    exact (trim_le_full (hn j) B).trans hB'
  have hjSupD : Supports 2 (v j) ![A,B,C',D'] 3 :=
    supports_four.mpr ⟨hJCA,hJCB,hJq.trans_le ((hjBest 2).trans_eq hDJ),trim_le_full (hn j) _⟩
  have hjSupC : Supports 2 (v j) ![A,B,C',D'] 2 :=
    fun r => (hjSupD r).trans hJval.le
  have hiGain : value (v i) C ≤ value (v i) C' :=
    value_mono (hn i) (subset_insert _ _)
  have hiSupC : Supports 2 (v i) ![A,B,C',D'] 2 :=
    support_weaken (supports_four.mpr ⟨(hI 0).trans hiGain,(hI 1).trans hiGain,
      trim_le_full (hn i) _,(trim_mono (erase_subset h D)).trans ((hI 3).trans hiGain)⟩)
  have hk' : k ∈ D' := mem_erase.mpr ⟨hkh,hk⟩
  have htk : trim 1 (v i) D = value (v i) (D.erase k) := trim_one_erase_value (hn i) hk hkmin
  have htk' : trim 1 (v i) D' = value (v i) (D'.erase k) :=
    trim_one_erase_value (hn i) hk' (fun d hd => hkmin d (erase_subset _ _ hd))
  have hhh : h ∈ D.erase k := mem_erase.mpr ⟨hkh.symm,hh⟩
  have hval : trim 1 (v i) D' + v i h = trim 1 (v i) D := by
    have he : D'.erase k = (D.erase k).erase h := by
      ext x
      simp only [D',mem_erase]
      tauto
    rw [htk,htk',he]
    exact sum_erase_add (D.erase k) (v i) hhh
  have hiQd : trim 2 (v i) D' < value (v i) A := by
    apply (trim_delete_antitone (by decide : 1 ≤ 2)).trans_lt
    have hle : trim 1 (v i) D ≤ value (v i) C := hI 3
    linarith
  have hiQc : trim 2 (v i) C' < value (v i) A := hIq.trans_lt hiLow
  have hiRest : Supports 2 (v i) ![A,B,C',D'] 0 ∨ Supports 2 (v i) ![A,B,C',D'] 1 := by
    rcases le_total (value (v i) B) (value (v i) A) with hb | hb
    · exact Or.inl (supports_four.mpr ⟨trim_le_full (hn i) _,(trim_le_full (hn i) _).trans hb,
        hiQc.le,hiQd.le⟩)
    · exact Or.inr (supports_four.mpr ⟨(trim_le_full (hn i) _).trans hb,trim_le_full (hn i) _,
        hiQc.le.trans hb,hiQd.le.trans hb⟩)
  have hiTwo : 2 ≤ (univ.filter (fun r => Supports 2 (v i) ![A,B,C',D'] r)).card := by
    rcases hiRest with h | h
    · exact accepts_two_of_distinct _ (by decide : (0 : Fin 4) ≠ 2) h hiSupC
    · exact accepts_two_of_distinct _ (by decide : (1 : Fin 4) ≠ 2) h hiSupC
  exact match_two_choices hn hi hj hij hPart (support_weaken h0.1) (support_weaken h0.2)
    hiSupC hjSupD hiTwo (accepts_two_of_distinct _ (by decide : (2 : Fin 4) ≠ 3) hjSupC hjSupD)
    (hiRest.imp id Or.inl)

end Construction
end


-- FourSolution
section
namespace Construction

open Finset

variable {m : Nat}

private theorem close_last_stage {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    (inj : ∀ r, Function.Injective (value (v r)))
    {t : ℝ} (ht : maximal_bound v t) {A B C D : Finset (Fin m)} {i j : Fin 4}
    (st : LastStage v t A B C D i j)
    {h : Fin m} (hh : h ∈ D) (hhmin : ∀ d ∈ D, v j h ≤ v j d)
    (hShift : trim 1 (v j) D < trim 1 (v j) (insert h C)) :
    ∃ P : Fin m → Fin 4, IsEFkX 2 v P := by
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  have hiLow := last_stage_requires_shift pos inj ht st
  have hMargin := last_stage_margin pos ht st hh hhmin
  have hstage := st.stage.1
  obtain ⟨_,_,_,hp,_,_,_,_,hI,_⟩ := hstage
  have hDsize : 2 < D.card := by
    by_contra! hz
    have h := st.iA
    rw [trim_small hz] at h
    exact not_lt_of_ge (value_nonneg (hn i) _) h
  have hCne : C.Nonempty := by
    by_contra! hC
    have hfull : trim 2 (v i) D ≤ value (v i) C :=
      (trim_delete_antitone (by decide : 1 ≤ 2)).trans (hI 3)
    rw [hC] at hfull
    have h := st.iA
    have hA := value_nonneg (hn i) A
    simp [value] at hfull
    linarith
  obtain ⟨g,hg,hgmin⟩ := exists_min_image C (v i) hCne
  obtain ⟨a,ha,hamin⟩ := exists_min_image C (v j) hCne
  obtain ⟨k,hk,hkmin⟩ := exists_min_image D (v i) ⟨h,hh⟩
  have hErase := card_erase_of_mem hk
  obtain ⟨K,hK,hKmin⟩ := exists_min_image (D.erase k) (v i) (card_pos.mp (by omega))
  have htD := trim_one_eq_two_add_second (hn i) hk hkmin hK hKmin
  have htC := trim_one_erase_value (hn i) hg hgmin
  have hvC : value (v i) (C.erase g) + v i g = value (v i) C := sum_erase_add C (v i) hg
  have hti : trim 1 (v i) D ≤ value (v i) C := hI 3
  have hiA := st.iA
  have hKa : v i K < v i a := by linarith [hgmin a ha]
  have hKh : v i K < v i h := by linarith
  have hkh : k ≠ h := by
    intro he
    have hle := hkmin K (erase_subset _ _ hK)
    rw [he] at hle
    exact not_lt_of_ge hle hKh
  have hah : a ≠ h := by
    intro he
    exact disjoint_left.mp (hp.2.2 2 3 (by decide)) ha (he.symm ▸ hh)
  have hne : v j a ≠ v j h := fun he => hah (distinct_singletons (inj j) he)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (last_stage_exchange pos ht st hiLow ha hamin hh hhmin hk hkmin hK hKmin
      hKa hlt hShift).elim
  · exact last_stage_match_after_move pos ht st hiLow hg hgmin hamin hh hhmin hk hkmin
      hkh hlt hShift

private theorem close_stage_star : CloseStageStar := by
  intro m _ v pos inj t A B C D i j ht st
  by_contra noSol
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  have large : LargeLast v t A B C D i j := ⟨st.1,st.2.2⟩
  obtain ⟨A',B',C',D',i',j',hBig,hMax⟩ := largest_third_exists large
  have hStar := large_last_is_best pos inj ht hBig noSol
  have hMax2 : LargestThird v t C'.card := hMax
  obtain ⟨U,V,_,hp,hI,hJ,hJBest,hJA,hJB,ord,_,hCard,h0U,_⟩ :=
    normalize_star pos ht hStar
  have hMaxU : LargestThird v t U.card := hCard.symm ▸ hMax2
  obtain ⟨⟨hi,hj,hij,_,ha,hb,h0A,_,_,_⟩,_,_,_⟩ := hStar
  have h0B' : trim 1 (v 0) B' ≤ t := ha ▸ h0A 1
  have h0V' : trim 1 (v 0) V ≤ t := by
    by_contra! hV
    exact False.elim (maximal_third_without_supports pos ht
      hi hj hij hp ha hb h0B' hI hMaxU noSol hV)
  have h0 := supports_first_pair (hn 0) ha hb h0B' h0U h0V'
  have hU : StageB v t A' B' U V i' j' := ⟨hi,hj,hij,hp,ha,hb,h0.1,h0.2,hI,hJ⟩
  have hStar' : StageStar v t A' B' U V i' j' := ⟨hU,hJBest,hJA,hJB⟩
  have hiLow : trim 1 (v i') U ≤ value (v i') A' := by
    by_contra! h
    exact normalized_high_impossible pos inj ht hStar' ord h noSol
  obtain ⟨h,hh,hmin,last,rise⟩ := low_support_common pos inj ht hStar' ord hiLow hMaxU noSol
  exact noSol (close_last_stage pos inj ht last hh hmin rise)

end Construction

theorem exists_ef2x :
    ∀ n m : ℕ, 0 < n → n ≤ 4 → ∀ v : Fin n → Fin m → ℝ, (∀ i g, 0 ≤ v i g) →
      ∃ A : Fin m → Fin n, IsEFkX 2 v A :=
  Construction.exact_stage_star.mpr Construction.close_stage_star
end

end D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo
