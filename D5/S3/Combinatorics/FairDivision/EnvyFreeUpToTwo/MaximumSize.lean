/- GID: D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/MaximumSize
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/MaximumSize
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The largest supported bundle forces a transfer in the remaining configuration. -/

import D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo.ExchangeBounds

/-!
# Envy-free allocation after deleting any two goods

Ashuri, Gkatzelis and Sgouritsa, arXiv:2412.00254v2, Theorem 3.1
and Section 4. The additive extremal argument follows AlyciaBHZ's
Lean4Human 9CBB discussion (CC BY 4.0):
https://github.com/lean4human/L4H-20261222-082522-9CBB-EnvyFreeUpToAnyTwoGoodsForAtMostFourAgents/issues/2#issuecomment-7944571671
The Lean formalization and proof decomposition were developed for 9CBB.
-/

namespace D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo

-- StageLastLarge
section
namespace Construction

open Finset

variable {m : Nat}

private theorem trim_swap_mono_both {u : Fin m → ℝ} {S : Finset (Fin m)}
    {a g h k : Fin m} (ha : a ∈ S) (hg : g ∈ S) (hh : h ∉ S) (hk : k ∉ S)
    (hfirst : u a ≤ u g) (hsecond : u h ≤ u k) (n : Nat) :
    trim n u (swapPiece S h g) ≤ trim n u (swapPiece S k a) := by
  have hStep : trim n u (swapPiece S h g) ≤ trim n u (swapPiece S k g) := by
    by_cases he : k = h
    · simp [he]
    · have hne : k ∉ swapPiece S h g := by simp [swapPiece,he,hk]
      have hInsert : h ∈ swapPiece S h g := mem_insert_self _ _
      have hEq : swapPiece (swapPiece S h g) k h = swapPiece S k g := by
        have hh' : h ∉ S.erase g := fun he => hh (erase_subset _ _ he)
        simp [swapPiece,erase_eq_of_notMem hh']
      exact (trim_swap_mono n hInsert hne hsecond).trans_eq (congrArg (trim n u) hEq)
  apply hStep.trans
  by_cases he : a = g
  · simp [he]
  · have ha' : a ∈ swapPiece S k g := mem_insert_of_mem (mem_erase.mpr ⟨he,ha⟩)
    have hkg : k ≠ g := fun he => hk (he.symm ▸ hg)
    have hg' : g ∉ swapPiece S k g := by simp [swapPiece,hkg.symm]
    have hEq : swapPiece (swapPiece S k g) g a = swapPiece S k a := by
      ext x
      have hka : k ≠ a := fun he => hk (he.symm ▸ ha)
      by_cases hx : x = g
      · subst x
        simp [swapPiece,Ne.symm he,hg,hkg.symm]
      · simp only [swapPiece,mem_insert,mem_erase,hx,false_or]
        aesop
    exact (trim_swap_mono n ha' hg' hfirst).trans_eq (congrArg (trim n u) hEq)

private theorem trim_second_le_distinguished {u : Fin m → ℝ} (hn : ∀ d, 0 ≤ u d)
    {W : Finset (Fin m)} {h a : Fin m} (hh : h ∈ W) (ha : a ∈ W) (hlt : u a < u h) :
    trim 1 u W ≤ trim 2 u W + u h := by
  obtain ⟨z,hz,hmin⟩ := exists_min_image W u ⟨h,hh⟩
  have hzlt := (hmin a ha).trans_lt hlt
  have hh' : h ∈ W.erase z := mem_erase.mpr ⟨fun e => (ne_of_lt hzlt) (congrArg u e.symm),hh⟩
  obtain ⟨w,hw,hwmin⟩ := exists_min_image (W.erase z) u ⟨h,hh'⟩
  exact (trim_one_eq_two_add_second hn hz hmin hw hwmin).trans_le
    (add_le_add_right (hwmin h hh') _)

private theorem last_stage_large_minimum {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    (inj : ∀ r, Function.Injective (value (v r)))
    {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (st : LastStage v t A B C D i j)
    {g h k K : Fin m} (hg : g ∈ C) (hgmin : ∀ c ∈ C, v i g ≤ v i c)
    (hh : h ∈ D) (hhmin : ∀ d ∈ D, v j h ≤ v j d)
    (hk : k ∈ D) (hkmin : ∀ d ∈ D, v i k ≤ v i d) (hK : K ∈ D.erase k)
    (hiRoom : value (v i) A + v i g ≤ value (v i) C) (hlarge : v i K < v i g) :
    False := by
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  have hRise := last_stage_replacement_rises pos ht st hg hh hhmin hiRoom
  have hgHi : v i g < v i h := by linarith [last_stage_margin pos ht st hh hhmin]
  have hgHj := (st.order g hg h hh).1 hgHi
  obtain ⟨⟨⟨hi,hj,hij,hp,ha,hb,_,_,_,_⟩,hjBest,_,_⟩,_,⟨hiQ,hjQ⟩,hiA,hiB,hjA,hjB⟩ := st
  have hCD : Disjoint C D := hp.2.2 2 3 (by decide)
  have hhC : h ∉ C := fun he => disjoint_left.mp hCD he hh
  have hkC : k ∉ C := fun he => disjoint_left.mp hCD he hk
  let W := swapPiece C h g
  have hhW : h ∈ W := mem_insert_self _ _
  have hWitness : ∃ a ∈ W, v j a < v j h := by
    by_contra! hnomin
    have he := trim_one_erase_value (hn j) hhW hnomin
    have hh' : h ∉ C.erase g := fun he => hhC (erase_subset _ _ he)
    have hE : W.erase h = C.erase g := by simp [W,swapPiece,erase_eq_of_notMem hh']
    rw [hE] at he
    exact not_lt_of_ge ((he.trans_le (trim_erase_value_le hg)).trans (hjBest 2)) hRise
  obtain ⟨aW,haW,hval⟩ := hWitness
  have hW : trim 1 (v j) W ≤ trim 2 (v j) W + v j h :=
    trim_second_le_distinguished (hn j) hhW haW hval
  have hDsize : 2 < D.card := by
    by_contra! hsmall
    rw [trim_small hsmall] at hjA
    exact not_lt_of_ge (value_nonneg (hn j) _) hjA
  have hRest := least_item_double_bound (hn j) hh hhmin (by omega)
  have hD := trim_one_erase_value (hn j) hh hhmin
  have hqRise : trim 2 (v j) D < trim 2 (v j) W := by
    change trim 1 (v j) D < trim 1 (v j) W at hRise
    linarith
  obtain ⟨a,hAc,hAmin⟩ := exists_min_image C (v j) ⟨g,hg⟩
  have haD : a ∉ D := disjoint_left.mp hCD hAc
  let C' := swapPiece C k a
  let D' := swapPiece D a k
  obtain ⟨_,hDis⟩ := swap_disjoint_union hCD hAc hk
  have hsubC : C' ⊆ C ∪ D := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_union_right _ hk
    · exact mem_union_left _ (erase_subset _ _ hx)
  have hsubD : D' ⊆ C ∪ D := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_union_left _ hAc
    · exact mem_union_right _ (erase_subset _ _ hx)
  have hAC : Disjoint A (C ∪ D) :=
    disjoint_union_right.mpr ⟨hp.2.2 0 2 (by decide),hp.2.2 0 3 (by decide)⟩
  have hBC : Disjoint B (C ∪ D) :=
    disjoint_union_right.mpr ⟨hp.2.2 1 2 (by decide),hp.2.2 1 3 (by decide)⟩
  have hQuad : QuadDisjoint A B C' D' := quad_disjoint (hp.2.2 0 1 (by decide))
    (hAC.mono_right hsubC) (hAC.mono_right hsubD) (hBC.mono_right hsubC)
    (hBC.mono_right hsubD) hDis
  have hik : v i k ≤ v i a :=
    ((hkmin K (erase_subset _ _ hK)).trans hlarge.le).trans (hgmin a hAc)
  have hjk : v j a ≤ v j k := ((hAmin g hg).trans hgHj.le).trans (hhmin k hk)
  have hCi : trim 2 (v i) C' ≤ trim 2 (v i) C := by
    have hkIn : k ∈ C' := mem_insert_self _ _
    have haOut : a ∉ C' := by
      have hne : a ≠ k := fun he => haD (he.symm ▸ hk)
      simp [C',swapPiece,hne]
    exact (trim_swap_mono 2 hkIn haOut hik).trans_eq (congrArg _ (swap_back hAc hkC))
  have hDi : trim 2 (v i) D ≤ trim 2 (v i) D' := trim_swap_mono 2 hk haD hik
  have hCj : trim 2 (v j) W ≤ trim 2 (v j) C' :=
    trim_swap_mono_both hAc hg hhC hkC (hAmin g hg) (hhmin k hk) 2
  have hDj : trim 2 (v j) D' ≤ trim 2 (v j) D := by
    have haIn : a ∈ D' := mem_insert_self _ _
    have hkOut : k ∉ D' := by
      have hne : k ≠ a := fun he => hkC (he ▸ hAc)
      simp [D',swapPiece,hne]
    exact (trim_swap_mono 2 haIn hkOut hjk).trans_eq (congrArg _ (swap_back hk haD))
  exact separate_without_normalization hn (pos 0) ht hQuad hj hi hij.symm (inj j) ha hb
    (hjA.trans (hqRise.trans_le hCj)) (hjB.trans (hqRise.trans_le hCj))
    (hDj.trans (hqRise.le.trans hCj)) (hiA.trans_le hDi) (hiB.trans_le hDi)
    (hCi.trans (hiQ.trans hDi))

end Construction
end


-- StageHighClosed
section
namespace Construction

open Finset

variable {m : Nat}

theorem last_stage_requires_shift {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    (inj : ∀ r, Function.Injective (value (v r)))
    {t : ℝ} (ht : maximal_bound v t) {A B C D : Finset (Fin m)} {i j : Fin 4}
    (st : LastStage v t A B C D i j) :
    trim 1 (v i) C < value (v i) A := by
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  have hiS := st.stage.1.2.2.2.2.2.2.2.2.1
  have hDsize : 2 < D.card := by
    by_contra! hs
    have h := st.iA
    rw [trim_small hs] at h
    exact not_lt_of_ge (value_nonneg (hn i) _) h
  have hCne : C.Nonempty := by
    by_contra! hC
    have hfull : trim 2 (v i) D ≤ value (v i) C :=
      (trim_delete_antitone (by decide : 1 ≤ 2)).trans (hiS 3)
    rw [hC] at hfull
    have hA := value_nonneg (hn i) A
    have h := st.iA
    simp [value] at hfull
    linarith
  obtain ⟨g,hg,hgmin⟩ := exists_min_image C (v i) hCne
  obtain ⟨h,hh,hhmin⟩ := exists_min_image D (v j) (card_pos.mp (by omega))
  obtain ⟨k,hk,hkmin⟩ := exists_min_image D (v i) (card_pos.mp (by omega))
  have hErase := card_erase_of_mem hk
  obtain ⟨K,hK,hKmin⟩ := exists_min_image (D.erase k) (v i) (card_pos.mp (by omega))
  by_contra! hA
  have hCtrim := trim_one_erase_value (hn i) hg hgmin
  have hCg : value (v i) (C.erase g) + v i g = value (v i) C :=
    sum_erase_add C (v i) hg
  have hRoom : value (v i) A + v i g ≤ value (v i) C := by linarith
  by_cases he : v i g ≤ v i K
  · exact last_stage_small_minimum pos ht st hg hgmin hh hhmin hk hkmin hK hKmin hRoom he
  · exact last_stage_large_minimum pos inj ht st hg hgmin hh hhmin hk hkmin hK hRoom
      (lt_of_not_ge he)

theorem normalized_high_impossible {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    (inj : ∀ r, Function.Injective (value (v r)))
    {t : ℝ} (ht : maximal_bound v t) {A B C D : Finset (Fin m)} {i j : Fin 4}
    (st : StageStar v t A B C D i j) (ord : OrderedAcross v C D i j)
    (hiA : value (v i) A < trim 1 (v i) C)
    (noSol : ¬ ∃ P : Fin m → Fin 4, IsEFkX 2 v P) : False := by
  obtain ⟨C',D',i',j',s,o,hI,hq,hiA',hiB',hjA',hjB'⟩ :=
    high_support_oriented pos inj ht st hiA ord noSol
  exact not_lt_of_ge hI.le
    (last_stage_requires_shift pos inj ht ⟨s,o,hq,hiA',hiB',hjA',hjB'⟩)

end Construction
end


-- StageWide
section
namespace Construction

open Finset
variable {m : Nat}

def LargeLast (v : Fin 4 → Fin m → ℝ) (t : ℝ) (A B C D : Finset (Fin m))
    (i j : Fin 4) : Prop :=
  StageB v t A B C D i j ∧
    value (v j) A < trim 1 (v j) D ∧ value (v j) B < trim 1 (v j) D

private theorem make_star {v : Fin 4 → Fin m → ℝ} (hn : ∀ r g, 0 ≤ v r g)
    {t : ℝ} {A B C D : Finset (Fin m)} {i j : Fin 4} (st : LargeLast v t A B C D i j)
    (hmax : trim 1 (v j) C ≤ trim 1 (v j) D) : StageStar v t A B C D i j := by
  refine ⟨st.1,?_,st.2.1,st.2.2⟩
  intro r
  fin_cases r
  · exact (trim_le_full (hn j) _).trans st.2.1.le
  · exact (trim_le_full (hn j) _).trans st.2.2.le
  · exact hmax
  · exact le_rfl

private theorem close_high_star {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    (inj : ∀ r, Function.Injective (value (v r))) {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (st : StageStar v t A B C D i j)
    (hiA : value (v i) A < trim 1 (v i) C)
    (noSol : ¬ ∃ P : Fin m → Fin 4, IsEFkX 2 v P) : False := by
  obtain ⟨C',D',_,hp,hiS,hjS,hJBest,hjA,hjB,hOrd,hMono,_,h0C,h0D⟩ := normalize_star pos ht st
  have hiA' := hiA.trans_le hMono
  obtain ⟨⟨hi,hj,hij,_,ha,hb,h0A,_,_,_⟩,_,_,_⟩ := st
  have h0D' := h0D hiA'
  have hn0 (g) : 0 ≤ v 0 g := (pos 0 g).le
  have ha' : Supports 1 (v 0) ![A,B,C',D'] 0 :=
    supports_four.mpr ⟨h0A 0,h0A 1,ha.symm ▸ h0C,ha.symm ▸ h0D'⟩
  have hb' : Supports 1 (v 0) ![A,B,C',D'] 1 :=
    supports_four.mpr ⟨(trim_le_full hn0 _).trans (ha.trans_le hb.le),trim_le_full hn0 _,
      h0C.trans hb.le,h0D'.trans hb.le⟩
  exact normalized_high_impossible pos inj ht
    ⟨⟨hi,hj,hij,hp,ha,hb,ha',hb',hiS,hjS⟩,hJBest,hjA,hjB⟩ hOrd hiA' noSol

private theorem no_two_large {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    (inj : ∀ r, Function.Injective (value (v r))) {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (st : LargeLast v t A B C D i j)
    (hiA : value (v i) A < trim 1 (v i) C)
    (noSol : ¬ ∃ P : Fin m → Fin 4, IsEFkX 2 v P) : False := by
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  have others : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∃ u : Fin 4, u ≠ 0 ∧ i ≠ u ∧ j ≠ u := by decide +kernel
  obtain ⟨hstage,hjA,hjB⟩ := st
  obtain ⟨hi,hj,hij,hp,ha,hb,h0A,h0B,hI,hJ⟩ := hstage
  obtain ⟨u,hu,hiu,hju⟩ := others i j hi hj hij
  obtain ⟨r,hr,hBest,huA,huB⟩ := unmatched_best_large hn
    (⟨hi,hj,hij,hp,ha,hb,h0A,h0B,hI,hJ⟩ : StageB v t A B C D i j) hu hiu hju noSol
  rcases hr with rfl | rfl
  · have hU := best_support 1 (v u) ![A,B,C,D] 2 (hn u) hBest
    have swapped := swap_stageB (⟨hu,hj,hju.symm,hp,ha,hb,h0A,h0B,hU,hJ⟩ :
      StageB v t A B C D u j)
    have hstar := make_star hn (⟨swapped,huA,huB⟩ : LargeLast v t A B D C j u) (hBest 3)
    exact close_high_star pos inj ht hstar hjA noSol
  · have hU := best_support 1 (v u) ![A,B,C,D] 3 (hn u) hBest
    have hstar : StageStar v t A B C D i u :=
      ⟨⟨hi,hu,hiu,hp,ha,hb,h0A,h0B,hI,hU⟩,hBest,huA,huB⟩
    exact close_high_star pos inj ht hstar hiA noSol

theorem large_last_is_best {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    (inj : ∀ r, Function.Injective (value (v r))) {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (st : LargeLast v t A B C D i j)
    (noSol : ¬ ∃ P : Fin m → Fin 4, IsEFkX 2 v P) :
    StageStar v t A B C D i j := by
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  apply make_star hn st
  by_contra! hjBetter
  have others : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∃ u : Fin 4, u ≠ 0 ∧ i ≠ u ∧ j ≠ u := by decide +kernel
  obtain ⟨stage,hjA,hjB⟩ := st
  obtain ⟨hi,hj,hij,hp,ha,hb,h0A,h0B,hI,hJ⟩ := stage
  obtain ⟨u,hu,hiu,hju⟩ := others i j hi hj hij
  obtain ⟨r,hr,hBest,huA,huB⟩ := unmatched_best_large hn
    (⟨hi,hj,hij,hp,ha,hb,h0A,h0B,hI,hJ⟩ : StageB v t A B C D i j) hu hiu hju noSol
  rcases hr with rfl | rfl
  · have hU := best_support 1 (v u) ![A,B,C,D] 2 (hn u) hBest
    exact no_two_large pos inj ht
      (⟨⟨hu,hj,hju.symm,hp,ha,hb,h0A,h0B,hU,hJ⟩,hjA,hjB⟩ :
        LargeLast v t A B C D u j) huA noSol
  · have hJBest (r : Fin 4) : trim 1 (v j) (![A,B,C,D] r) ≤ trim 1 (v j) C := by
      fin_cases r
      · exact (trim_le_full (hn j) _).trans (hjA.trans hjBetter).le
      · exact (trim_le_full (hn j) _).trans (hjB.trans hjBetter).le
      · exact le_rfl
      · exact hjBetter.le
    have hJ' := best_support 1 (v j) ![A,B,C,D] 2 (hn j) hJBest
    have hU := best_support 1 (v u) ![A,B,C,D] 3 (hn u) hBest
    exact no_two_large pos inj ht
      (⟨⟨hj,hu,hju,hp,ha,hb,h0A,h0B,hJ',hU⟩,huA,huB⟩ :
        LargeLast v t A B C D j u) (hjA.trans hjBetter) noSol

end Construction
end


-- StageMaxMove
section
namespace Construction

open Finset
variable {m : Nat}

def LargestThird (v : Fin 4 → Fin m → ℝ) (t : ℝ) (n : Nat) : Prop :=
  ∀ (A B C D : Finset (Fin m)) (i j : Fin 4), LargeLast v t A B C D i j → C.card ≤ n

theorem largest_third_exists {v : Fin 4 → Fin m → ℝ} {t : ℝ}
    {A B C D : Finset (Fin m)} {i j : Fin 4} (st : LargeLast v t A B C D i j) :
    ∃ A' B' C' D' i' j', LargeLast v t A' B' C' D' i' j' ∧ LargestThird v t C'.card := by
  classical
  let configs := (univ : Finset ((Fin 4 → Finset (Fin m)) × (Fin 4 × Fin 4))).filter
    (fun p => LargeLast v t (p.1 0) (p.1 1) (p.1 2) (p.1 3) p.2.1 p.2.2)
  have hstart : ((![A,B,C,D] : Fin 4 → Finset (Fin m)),i,j) ∈ configs :=
    mem_filter.mpr ⟨mem_univ _,st⟩
  obtain ⟨⟨X,r,s⟩,hx,hm⟩ := exists_max_image configs (fun p => (p.1 2).card) ⟨_,hstart⟩
  refine ⟨X 0,X 1,X 2,X 3,r,s,(mem_filter.mp hx).2,?_⟩
  intro P Q R S a b h
  exact hm ((![P,Q,R,S] : Fin 4 → Finset (Fin m)),a,b) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem supports_first_pair {v : Fin 4 → Fin m → ℝ} (hn : ∀ g, 0 ≤ v 0 g)
    {t : ℝ} {A B C D : Finset (Fin m)}
    (ha : value (v 0) A = t) (hb : t < value (v 0) B)
    (hB : trim 1 (v 0) B ≤ t) (hC : trim 1 (v 0) C ≤ t) (hD : trim 1 (v 0) D ≤ t) :
    Supports 1 (v 0) ![A,B,C,D] 0 ∧ Supports 1 (v 0) ![A,B,C,D] 1 :=
  ⟨supports_four.mpr ⟨trim_le_full hn _,ha.symm ▸ hB,ha.symm ▸ hC,ha.symm ▸ hD⟩,
   supports_four.mpr ⟨(trim_le_full hn _).trans (ha.trans_le hb.le),trim_le_full hn _,
     hC.trans hb.le,hD.trans hb.le⟩⟩

theorem move_last_partition {A B C D : Finset (Fin m)}
    (hp : PartitionOn ![A,B,C,D] univ) {h : Fin m} (hh : h ∈ D) :
    PartitionOn ![A,B,insert h C,D.erase h] univ := by
  have hAB := hp.2.2 0 1 (by decide)
  have hAC : Disjoint A C := hp.2.2 0 2 (by decide)
  have hAD : Disjoint A D := hp.2.2 0 3 (by decide)
  have hBC : Disjoint B C := hp.2.2 1 2 (by decide)
  have hBD : Disjoint B D := hp.2.2 1 3 (by decide)
  have hCD : Disjoint C D := hp.2.2 2 3 (by decide)
  have hdis : QuadDisjoint A B (insert h C) (D.erase h) :=
    quad_disjoint hAB (disjoint_insert_right.mpr ⟨fun he => disjoint_left.mp hAD he hh,hAC⟩)
      (hAD.mono_right (erase_subset _ _))
      (disjoint_insert_right.mpr ⟨fun he => disjoint_left.mp hBD he hh,hBC⟩)
      (hBD.mono_right (erase_subset _ _))
      (disjoint_insert_left.mpr ⟨notMem_erase _ _,hCD.mono_right (erase_subset _ _)⟩)
  refine ⟨fun _ => subset_univ _,?_,hdis⟩
  intro g hg
  obtain ⟨r,hr⟩ := hp.2.1 g hg
  fin_cases r
  · exact ⟨0,hr⟩
  · exact ⟨1,hr⟩
  · exact ⟨2,mem_insert_of_mem hr⟩
  · by_cases he : g = h
    · subst g
      exact ⟨2,mem_insert_self _ _⟩
    · exact ⟨3,mem_erase.mpr ⟨he,hr⟩⟩

private theorem largest_third_forces_shift {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    {t : ℝ} (ht : maximal_bound v t) {A B C D : Finset (Fin m)} {i j : Fin 4}
    (st : StageStar v t A B C D i j) (maximal : LargestThird v t C.card)
    (hD : trim 1 (v 0) D ≤ t) {h : Fin m} (hh : h ∈ D) (hmin : ∀ d ∈ D, v j h ≤ v j d) :
    trim 2 (v j) D ≤ max (value (v j) A) (value (v j) B) ∨
      trim 1 (v j) D < trim 1 (v j) (insert h C) := by
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  by_contra! gap
  obtain ⟨⟨hi,hj,hij,hp,ha,hb,h0A,_,hI,hJ⟩,_,_,_⟩ := st
  have hPart := move_last_partition hp hh
  have hCE : h ∉ C := fun hC => disjoint_left.mp (hp.2.2 2 3 (by decide)) hC hh
  have hJC := trim_one_erase_value (hn j) hh hmin
  have hJTrim : trim 1 (v j) (D.erase h) = trim 2 (v j) D := trim_erase_min hh hmin
  have hjA : value (v j) A < trim 1 (v j) (D.erase h) := by
    rw [hJTrim]
    exact (le_max_left _ _).trans_lt gap.1
  have hjB : value (v j) B < trim 1 (v j) (D.erase h) := by
    rw [hJTrim]
    exact (le_max_right _ _).trans_lt gap.1
  have hjC : trim 1 (v j) (insert h C) ≤ value (v j) (D.erase h) :=
    gap.2.trans_eq hJC
  have hDne : (D.erase h).Nonempty := by
    by_contra! he
    rw [trim_small (by simp [he])] at hjA
    exact not_lt_of_ge (value_nonneg (hn j) A) hjA
  let C' := insert h C
  let D' := D.erase h
  have h0C := first_transfer hn (pos 0) ht hPart.2.2 hj ha hb hDne hjA.le
    ((trim_le_full (hn j) B).trans (hjB.le.trans (trim_le_full (hn j) _)))
    ((trim_delete_antitone (by decide : 1 ≤ 2)).trans hjC)
  have h0 := supports_first_pair (hn 0) ha hb (ha ▸ h0A 1) h0C
    ((trim_mono (erase_subset h D)).trans hD)
  have hiGain : value (v i) C ≤ value (v i) C' :=
    value_mono (hn i) (subset_insert _ _)
  have hiS : Supports 1 (v i) ![A,B,C',D'] 2 :=
    supports_four.mpr ⟨(hI 0).trans hiGain,(hI 1).trans hiGain,trim_le_full (hn i) _,
      (trim_mono (erase_subset _ _)).trans ((hI 3).trans hiGain)⟩
  have hjS : Supports 1 (v j) ![A,B,C',D'] 3 :=
    supports_four.mpr ⟨(trim_le_full (hn j) _).trans (hjA.le.trans (trim_le_full (hn j) _)),
      (trim_le_full (hn j) _).trans (hjB.le.trans (trim_le_full (hn j) _)),
      hjC,trim_le_full (hn j) _⟩
  have hle := maximal A B C' D' i j
    ⟨⟨hi,hj,hij,hPart,ha,hb,h0.1,h0.2,hiS,hjS⟩,hjA,hjB⟩
  change (insert h C).card ≤ C.card at hle
  rw [card_insert_of_notMem hCE] at hle
  omega

end Construction
end


-- StageMaxBound
section
namespace Construction

open Finset
variable {m : Nat}

private theorem first_three_support {v : Fin 4 → Fin m → ℝ} (hn : ∀ g, 0 ≤ v 0 g)
    {t : ℝ} {A B V U : Finset (Fin m)} (ha : value (v 0) A = t)
    (hb : t < value (v 0) B) (hv : t < value (v 0) V)
    (hb' : trim 1 (v 0) B ≤ t) (hv' : trim 1 (v 0) V ≤ t) (hu' : trim 1 (v 0) U ≤ t) :
    ∀ r : Fin 4, r ≠ 3 → Supports 1 (v 0) ![A,B,V,U] r := by
  have hSup : Supports 1 (v 0) ![A,B,V,U] 0 :=
    supports_four.mpr ⟨trim_le_full hn A,ha.symm ▸ hb',ha.symm ▸ hv',ha.symm ▸ hu'⟩
  intro r hr
  have he : value (v 0) A ≤ value (v 0) (![A,B,V,U] r) := by
    fin_cases r
    · exact le_rfl
    · exact ha.trans_le hb.le
    · exact ha.trans_le hv.le
    · exact (hr rfl).elim
  exact fun s => (hSup s).trans he

private theorem qualifying_with_third_large {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    {t : ℝ} (ht : maximal_bound v t) {A B V U : Finset (Fin m)} {i r s : Fin 4}
    (hi : i ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (hir : i ≠ r) (his : i ≠ s) (hrs : r ≠ s)
    (hp : PartitionOn ![A,B,V,U] univ) (ha : value (v 0) A = t)
    (hb : t < value (v 0) B) (hv : t < value (v 0) V)
    (hu : U.Nonempty)
    (h0 : ∀ b : Fin 4, b ≠ 3 → Supports 1 (v 0) ![A,B,V,U] b)
    (hIBest : ∀ b : Fin 4, trim 1 (v i) (![A,B,V,U] b) ≤ trim 1 (v i) U)
    (noSol : ¬ ∃ P : Fin m → Fin 4, IsEFkX 2 v P) :
    ∃ B' D', LargeLast v t A B' U D' i r := by
  have hn (a g) : 0 ≤ v a g := (pos a g).le
  let X : Fin 4 → Finset (Fin m) := ![A,B,V,U]
  have hI : Supports 1 (v i) X 3 := best_support 1 (v i) X 3 (hn i) hIBest
  have choose (a : Fin 4) (ha0 : a ≠ 0) (hia : i ≠ a) :
      ∃ p : Fin 4, (p = 1 ∨ p = 2) ∧ ∀ b, trim 1 (v a) (X b) ≤ trim 1 (v a) (X p) := by
    obtain ⟨p,_,hBest⟩ := exists_max_image univ (fun b => trim 1 (v a) (X b)) univ_nonempty
    have hBest' b := hBest b (mem_univ b)
    have hSupport : Supports 1 (v a) X p :=
      best_support 1 (v a) X p (hn a) hBest'
    refine ⟨p,?_,hBest'⟩
    fin_cases p
    · exact False.elim (support_min_excluded ht ha0 hi hia.symm hp.2.2 hb hv hSupport hI)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (one_shared_excluded pos ht hi ha0 hia hp.2.2 ha hb hv
        hIBest hBest' hu)
  obtain ⟨p,hp',hR⟩ := choose r hr hir
  obtain ⟨q,hq',hS⟩ := choose s hs his
  have hR' : Supports 1 (v r) X p := best_support 1 (v r) X p (hn r) hR
  have hS' : Supports 1 (v s) X q := best_support 1 (v s) X q (hn s) hS
  have solve {p q : Fin 4} (hp' : p = 1 ∨ p = 2) (hq' : q = 1 ∨ q = 2) (hne : p ≠ q)
      (hR : Supports 1 (v r) X p) (hS : Supports 1 (v s) X q) : False := by
    have hfin : ∀ p q : Fin 4, (p = 1 ∨ p = 2) → (q = 1 ∨ q = 2) →
        0 ≠ p ∧ 0 ≠ q ∧ 3 ≠ p ∧ 3 ≠ q := by decide +kernel
    obtain ⟨h0p,h0q,h3p,h3q⟩ := hfin p q hp' hq'
    exact noSol (two_protected_match hn hp (a := 0) (b := q) (c := 3) (d := p)
      h0q h3p (by decide) h0p h3q.symm hne.symm hi hr hs hir his hrs
      (support_weaken (h0 0 (by decide))) (support_weaken hS)
      (support_weaken hI) (support_weaken hR))
  have hpq : p = q := by
    by_contra! h
    exact solve hp' hq' h hR' hS'
  subst q
  have hRgt : value (v r) A < trim 1 (v r) (X p) := by
    by_contra! he
    exact support_min_excluded ht hr hi hir.symm hp.2.2 hb hv
      (fun b => (hR b).trans he) hI
  have hbuild (e : Equiv.Perm (Fin 4)) (he0 : e 0 = 0) (he2 : e 2 = 3)
      (he3 : e 3 = p) (he1 : e 1 = 1 ∨ e 1 = 2) :
      ∃ B' D', LargeLast v t A B' U D' i r := by
    let Y := X ∘ e
    have hpart : PartitionOn Y univ := by
      refine ⟨fun _ => subset_univ _,?_,reindex_disjoint hp.2.2 e⟩
      intro g hg
      obtain ⟨k,hk⟩ := hp.2.1 g hg
      exact ⟨e.symm k, by simpa [Y] using hk⟩
    have hy0 : Y 0 = A := by simp [Y,X,he0]
    have hy2 : Y 2 = U := by simp [Y,X,he2]
    have hy3 : Y 3 = X p := by simp [Y,he3]
    have hy1 : Y 1 = B ∨ Y 1 = V := by
      rcases he1 with h | h
      · exact Or.inl (by simp [Y,X,h])
      · exact Or.inr (by simp [Y,X,h])
    have hY : (![A,Y 1,U,Y 3] : Fin 4 → _) = Y := by rw [← hy0,← hy2]; exact quadruple_eta _
    have hOff : e 1 ≠ p := fun h => (by decide : (1 : Fin 4) ≠ 3)
      (e.injective (h.trans he3.symm))
    have hMore : value (v r) (Y 1) < trim 1 (v r) (Y 3) := by
      rw [hy3]
      by_contra! h
      exact solve he1 hp' hOff (fun b => (hR b).trans h) hS'
    have hhB : t < value (v 0) (Y 1) := by
      rcases hy1 with h | h <;> rw [h] <;> assumption
    have hSupport0 : Supports 1 (v 0) Y 0 := support_reindex e (he0.symm ▸ h0 0 (by decide))
    have hSupport1 : Supports 1 (v 0) Y 1 := support_reindex e
      (h0 (e 1) (by rcases he1 with h | h <;> simp [h]))
    have hSupport2 : Supports 1 (v i) Y 2 := support_reindex e (he2.symm ▸ hI)
    have hSupport3 : Supports 1 (v r) Y 3 := support_reindex e (he3.symm ▸ hR')
    refine ⟨Y 1,Y 3,⟨hi,hr,hir,hY.symm ▸ hpart,ha,hhB,?_⟩,hy3.symm ▸ hRgt,hMore⟩
    exact ⟨hY.symm ▸ hSupport0,hY.symm ▸ hSupport1,hY.symm ▸ hSupport2,hY.symm ▸ hSupport3⟩
  rcases hp' with rfl | rfl
  · let e := (Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 2)
    exact hbuild e (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (Or.inr (by decide +kernel))
  · exact hbuild (Equiv.swap 2 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (Or.inl (by decide +kernel))

theorem maximal_third_without_supports {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    {t : ℝ} (ht : maximal_bound v t) {A B C D : Finset (Fin m)} {i j : Fin 4}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hp : PartitionOn ![A,B,C,D] univ) (ha : value (v 0) A = t) (hb : t < value (v 0) B)
    (h0B : trim 1 (v 0) B ≤ t) (hI : Supports 1 (v i) ![A,B,C,D] 2)
    (maximal : LargestThird v t C.card) (noSol : ¬ ∃ P : Fin m → Fin 4, IsEFkX 2 v P)
    (tall : t < trim 1 (v 0) D) : False := by
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  have hnn : 0 ≤ t := ha ▸ value_nonneg (hn 0) A
  have hD := tall.trans_le (trim_le_full (hn 0) D)
  obtain ⟨V,hV,hVt,hVm⟩ := minimal_above (v 0) D hD
  have hVt' := trim_one_le (hn 0) hnn hVm
  have hproper : V ⊂ D := by
    apply ssubset_of_subset_of_ne hV
    intro he
    rw [he] at hVt'
    exact not_lt_of_ge hVt' tall
  let U := C ∪ (D \ V)
  have hUB : C ⊆ U := subset_union_left
  have hCVD : Disjoint C D := hp.2.2 2 3 (by decide)
  have hVU : Disjoint V U :=
    disjoint_union_right.mpr ⟨hCVD.symm.mono_left hV,disjoint_sdiff⟩
  have hUV : V ∪ U = C ∪ D := by
    dsimp [U]
    rw [union_left_comm, union_sdiff_of_subset hV]
  have hgt : C.card < U.card := by
    obtain ⟨d,hd,hdV⟩ := exists_of_ssubset hproper
    have hsub : insert d C ⊆ U := insert_subset (mem_union_right _ (mem_sdiff.mpr ⟨hd,hdV⟩)) hUB
    have hCard := card_le_card hsub
    rw [card_insert_of_notMem (fun he => disjoint_left.mp hCVD he hd)] at hCard
    omega
  have hUp : U.Nonempty := card_pos.mp (by omega)
  have hAB : Disjoint A B := hp.2.2 0 1 (by decide)
  have hACD : Disjoint A (C ∪ D) := disjoint_union_right.mpr
    ⟨hp.2.2 0 2 (by decide),hp.2.2 0 3 (by decide)⟩
  have hBCD : Disjoint B (C ∪ D) := disjoint_union_right.mpr
    ⟨hp.2.2 1 2 (by decide),hp.2.2 1 3 (by decide)⟩
  have hAU : Disjoint A (V ∪ U) := hUV.symm ▸ hACD
  have hBU : Disjoint B (V ∪ U) := hUV.symm ▸ hBCD
  have hdis := quad_disjoint hAB (disjoint_union_right.mp hAU).1
    (disjoint_union_right.mp hAU).2 (disjoint_union_right.mp hBU).1
    (disjoint_union_right.mp hBU).2 hVU
  have hcover : (A ∪ B) ∪ (V ∪ U) = univ := by
    rw [hUV]
    apply eq_univ_of_forall
    intro g
    obtain ⟨r,hr⟩ := hp.2.1 g (mem_univ _)
    fin_cases r
    · exact mem_union_left _ (mem_union_left _ hr)
    · exact mem_union_left _ (mem_union_right _ hr)
    · exact mem_union_right _ (mem_union_left _ hr)
    · exact mem_union_right _ (mem_union_right _ hr)
  have hpart := quad_partition hdis hcover
  have hUT : trim 1 (v 0) U ≤ t := by
    by_contra! hT
    obtain ⟨g,hg,hgT⟩ := above_trim_one (hn 0) hnn hT
    have hKeep : V ⊆ (V ∪ U).erase g := by
      intro x hx
      exact mem_erase.mpr ⟨fun he => disjoint_left.mp hVU hx (he.symm ▸ hg),
        mem_union_left _ hx⟩
    have hRest : U.erase g ⊆ (V ∪ U).erase g :=
      erase_subset_erase _ subset_union_right
    obtain ⟨hgA,hDis⟩ := quad_repartition_after_pick hdis (mem_union_right _ hg)
      hKeep hRest (hVU.mono_right (erase_subset _ _))
    have hNew : value (v 0) (insert g A) = v 0 g + value (v 0) A := sum_insert hgA
    exact forbid_four_none ht hDis (by linarith [pos 0 g]) hb hVt hgT
  have h0 : ∀ r : Fin 4, r ≠ 3 → Supports 1 (v 0) ![A,B,V,U] r :=
    first_three_support (hn 0) ha hb hVt h0B hVt' hUT
  have hC1 : value (v i) C ≤ trim 1 (v i) U := by
    apply value_le_trim hUB
    omega
  have hIBest (r : Fin 4) : trim 1 (v i) (![A,B,V,U] r) ≤ trim 1 (v i) U := by
    fin_cases r
    · exact (hI 0).trans hC1
    · exact (hI 1).trans hC1
    · exact (trim_mono hV).trans ((hI 3).trans hC1)
    · exact le_rfl
  have others : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∃ u : Fin 4, u ≠ 0 ∧ i ≠ u ∧ j ≠ u := by decide +kernel
  obtain ⟨k,hk,hik,hjk⟩ := others i j hi hj hij
  obtain ⟨B',D',hLarge⟩ := qualifying_with_third_large pos ht hi hj hk hij hik hjk
    hpart ha hb hVt hUp h0 hIBest noSol
  exact not_lt_of_ge (maximal A B' U D' i j hLarge) hgt

end Construction
end


-- StageLow
section
namespace Construction

open Finset
open scoped Classical
variable {m : Nat}

theorem accepts_two_of_distinct {u : Fin m → ℝ} (X : Fin 4 → Finset (Fin m))
    {r s : Fin 4} (hne : r ≠ s) (hR : Supports 2 u X r) (hS : Supports 2 u X s) :
    2 ≤ (univ.filter (fun b => Supports 2 u X b)).card := by
  classical
  have hsub : ({r,s} : Finset (Fin 4)) ⊆ univ.filter (fun b => Supports 2 u X b) := by
    intro b hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _,hR⟩
    · exact mem_filter.mpr ⟨mem_univ _,hS⟩
  simpa [hne] using card_le_card hsub

private theorem second_choice_last {u : Fin m → ℝ} (hn : ∀ g, 0 ≤ u g)
    {A B C D : Finset (Fin m)}
    (hq : trim 2 u D ≤ max (value u A) (max (value u B) (value u C))) :
    ∃ r : Fin 4, r ≠ 3 ∧ Supports 2 u ![A,B,C,D] r := by
  let M := max (value u A) (max (value u B) (value u C))
  have hA : value u A ≤ M := le_max_left _ _
  have hB : value u B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hC : value u C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hh ⦃r : Fin 4⦄ (he : M = value u (![A,B,C,D] r)) :
      Supports 2 u ![A,B,C,D] r :=
    supports_four.mpr ⟨(trim_le_full hn _).trans (hA.trans_eq he),
      (trim_le_full hn _).trans (hB.trans_eq he),
      (trim_le_full hn _).trans (hC.trans_eq he),hq.trans_eq he⟩
  by_cases hle : max (value u B) (value u C) ≤ value u A
  · exact ⟨0,by decide,hh (max_eq_left hle)⟩
  · have eq : M = max (value u B) (value u C) := max_eq_right (le_of_not_ge hle)
    rcases le_total (value u B) (value u C) with h | h
    · exact ⟨2,by decide,hh (eq.trans (max_eq_right h))⟩
    · exact ⟨1,by decide,hh (eq.trans (max_eq_left h))⟩

theorem low_support_common {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    (inj : ∀ r, Function.Injective (value (v r)))
    {t : ℝ} (ht : maximal_bound v t) {A B C D : Finset (Fin m)} {i j : Fin 4}
    (st : StageStar v t A B C D i j) (ord : OrderedAcross v C D i j)
    (hlow : trim 1 (v i) C ≤ value (v i) A)
    (maximal : LargestThird v t C.card) (noSol : ¬ ∃ P : Fin m → Fin 4, IsEFkX 2 v P) :
    ∃ h ∈ D, (∀ d ∈ D, v j h ≤ v j d) ∧
      LastStage v t A B C D i j ∧ trim 1 (v j) D < trim 1 (v j) (insert h C) := by
  classical
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  have hFirst := st.1
  obtain ⟨hi,hj,hij,hp,ha,hb,h0A,h0B,hI,hJ⟩ := hFirst
  have hDne : D.Nonempty := by
    by_contra! he
    have h := st.2.2.1
    rw [trim_small (by simp [he])] at h
    exact not_lt_of_ge (value_nonneg (hn j) _) h
  obtain ⟨h,hh,hmin⟩ := exists_min_image D (v j) hDne
  have gap := largest_third_forces_shift pos ht st maximal (ha ▸ h0A 3) hh hmin
  have hjQ : trim 2 (v j) D ≤ max (value (v j) A) (max (value (v j) B) (value (v j) C)) := by
    rcases gap with hq | rise
    · exact hq.trans (max_le_max le_rfl (le_max_left _ _))
    · by_contra! he
      have hCD : Disjoint C D := hp.2.2 2 3 (by decide)
      have hIns : h ∉ C := fun hc => disjoint_left.mp hCD hc hh
      have htD := trim_one_erase_value (hn j) hh hmin
      have hDsize : 2 < D.card := by
        by_contra! hc
        rw [trim_small hc] at he
        exact not_lt_of_ge ((value_nonneg (hn j) A).trans (le_max_left _ _)) he
      have hDval := least_item_double_bound (hn j) hh hmin (by omega)
      have hCj : value (v j) C ≤ max (value (v j) A) (max (value (v j) B) (value (v j) C)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hVal : value (v j) (insert h C) = v j h + value (v j) C := sum_insert hIns
      linarith [rise.trans_le (trim_le_full (hn j) (insert h C))]
  obtain ⟨s,hs,hJS⟩ := second_choice_last (hn j) hjQ
  have hj2 := accepts_two_of_distinct (![A,B,C,D] : Fin 4 → _) hs hJS (support_weaken hJ)
  have hStage : StageB v t A B C D i j := ⟨hi,hj,hij,hp,ha,hb,h0A,h0B,hI,hJ⟩
  have hIC : Supports 2 (v i) ![A,B,C,D] 2 := support_weaken hI
  have hi0 (hA : Supports 2 (v i) ![A,B,C,D] 0) : False :=
    noSol (stageB_match hn hStage
      (accepts_two_of_distinct _ (by decide : (0 : Fin 4) ≠ 2) hA hIC) hj2 (Or.inl hA))
  have hi1 (hB : Supports 2 (v i) ![A,B,C,D] 1) : False :=
    noSol (stageB_match hn hStage
      (accepts_two_of_distinct _ (by decide : (1 : Fin 4) ≠ 2) hB hIC) hj2 (Or.inr (Or.inl hB)))
  have hiM := reject_two_under i hi0 hi1 (hn i)
  have hiQ : trim 2 (v i) C ≤ trim 2 (v i) D := by
    by_contra! hc
    rw [max_eq_left hc.le] at hiM
    exact not_lt_of_ge ((trim_delete_antitone (by decide : 1 ≤ 2)).trans hlow) hiM.1
  rw [max_eq_right hiQ] at hiM
  have hiS : Supports 2 (v i) ![A,B,C,D] 3 :=
    supports_four.mpr ⟨(trim_le_full (hn i) _).trans (hiM.1.le.trans (trim_le_full (hn i) _)),
      (trim_le_full (hn i) _).trans (hiM.2.le.trans (trim_le_full (hn i) _)),
      hiQ.trans (trim_le_full (hn i) _),trim_le_full (hn i) _⟩
  have hi2 := accepts_two_of_distinct (![A,B,C,D] : Fin 4 → _) (by decide : (2 : Fin 4) ≠ 3) hIC hiS
  have hj0 (hA : Supports 2 (v j) ![A,B,C,D] 0) : False :=
    noSol (stageB_match hn hStage hi2 hj2 (Or.inr (Or.inr (Or.inl hA))))
  have hj1 (hB : Supports 2 (v j) ![A,B,C,D] 1) : False :=
    noSol (stageB_match hn hStage hi2 hj2 (Or.inr (Or.inr (Or.inr hB))))
  have hjM := reject_two_under j hj0 hj1 (hn j)
  have hjLast : trim 2 (v j) C ≤ trim 2 (v j) D := by
    by_contra! hC
    rw [max_eq_left hC.le] at hjM
    exact separate_without_normalization hn (pos 0) ht hp.2.2 hj hi hij.symm (inj j)
      ha hb hjM.1 hjM.2 hC.le hiM.1 hiM.2 hiQ
  rw [max_eq_right hjLast] at hjM
  have hrise : trim 1 (v j) D < trim 1 (v j) (insert h C) :=
    gap.resolve_left (not_le.mpr (max_lt hjM.1 hjM.2))
  exact ⟨h,hh,hmin,⟨st,ord,⟨hiQ,hjLast⟩,hiM.1,hiM.2,hjM.1,hjM.2⟩,hrise⟩

end Construction
end

end D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo
