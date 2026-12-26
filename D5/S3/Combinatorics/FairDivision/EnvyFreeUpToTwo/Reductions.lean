/- GID: D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/Reductions
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/Reductions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three-agent completion and the reduction to two common-maximizer configurations. -/

import D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo.ExtremalConfigurations

/-!
# Envy-free allocation after deleting any two goods

Ashuri, Gkatzelis and Sgouritsa, arXiv:2412.00254v2, Theorem 3.1
and Section 4. The additive extremal argument follows AlyciaBHZ's
Lean4Human 9CBB discussion (CC BY 4.0):
https://github.com/lean4human/L4H-20261222-082522-9CBB-EnvyFreeUpToAnyTwoGoodsForAtMostFourAgents/issues/2#issuecomment-7944571671
The Lean formalization and proof decomposition were developed for 9CBB.
-/

namespace D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo

-- StageBest
section
namespace Construction

open Finset
variable {m : Nat}

private theorem allocate_four {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    (X : Fin 4 → Finset (Fin m)) (hp : PartitionOn X univ)
    (f : Fin 4 → Fin 4) (hf : Function.Injective f)
    (hs : ∀ i, Supports 2 (v i) X (f i)) :
    ∃ A : Fin m → Fin 4, IsEFkX 2 v A := by
  let e := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  obtain ⟨A,hA⟩ := partition_to_alloc hp
  have hb (i) : allocBundle (e.symm ∘ A) i = X (e i) := by
    rw [← hA]
    ext g
    simp only [allocBundle, mem_filter, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun he => by rw [← he,e.apply_symm_apply], fun he => by rw [he,e.symm_apply_apply]⟩
  refine ⟨e.symm ∘ A, (frozen_iff hn).mpr ?_⟩
  intro i j
  rw [hb i,hb j]
  exact hs i (e j)

theorem two_protected_match {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    {X : Fin 4 → Finset (Fin m)} (hp : PartitionOn X univ)
    {a b c d i j u : Fin 4} (ha : a ≠ b) (hc : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hi : i ≠ 0) (hj : j ≠ 0) (hu : u ≠ 0) (hij : i ≠ j) (hiu : i ≠ u) (hju : j ≠ u)
    (h0 : Supports 2 (v 0) X a) (hU : Supports 2 (v u) X b)
    (hI : Supports 2 (v i) X c) (hJ : Supports 2 (v j) X d) :
    ∃ A : Fin m → Fin 4, IsEFkX 2 v A := by
  let f : Fin 4 → Fin 4 := fun z => if z = 0 then a else if z = i then c else if z = j then d else b
  have hs0 : f 0 = a := by simp [f]
  have hsI : f i = c := by simp [f,hi]
  have hsJ : f j = d := by simp [f,hj,hij.symm]
  have hsU : f u = b := by simp [f,hu,hiu.symm,hju.symm]
  have all (z : Fin 4) : z = 0 ∨ z = i ∨ z = j ∨ z = u := by
    have h : ∀ i j u z : Fin 4, i ≠ 0 → j ≠ 0 → u ≠ 0 → i ≠ j → i ≠ u → j ≠ u →
        z = 0 ∨ z = i ∨ z = j ∨ z = u := by decide +kernel
    exact h i j u z hi hj hu hij hiu hju
  apply allocate_four hn X hp f
  · intro x y h
    rcases all x with rfl | rfl | rfl | rfl <;>
      rcases all y with rfl | rfl | rfl | rfl <;>
      simp only [hs0,hsI,hsJ,hsU] at h <;>
      first | rfl | exact (ha h).elim | exact (hc h).elim | exact (hac h).elim |
        exact (had h).elim | exact (hbc h).elim | exact (hbd h).elim |
        exact (ha h.symm).elim | exact (hc h.symm).elim | exact (hac h.symm).elim |
        exact (had h.symm).elim | exact (hbc h.symm).elim | exact (hbd h.symm).elim
  · intro r
    rcases all r with rfl | rfl | rfl | rfl
    · rwa [hs0]
    · rwa [hsI]
    · rwa [hsJ]
    · rwa [hsU]

private theorem unmatched_rejects {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    {t : ℝ} {A B C D : Finset (Fin m)} {i j u : Fin 4}
    (hB : StageB v t A B C D i j) (hu : u ≠ 0) (hiu : i ≠ u) (hju : j ≠ u)
    (noSol : ¬∃ A : Fin m → Fin 4, IsEFkX 2 v A) :
    ¬Supports 2 (v u) ![A,B,C,D] 0 ∧ ¬Supports 2 (v u) ![A,B,C,D] 1 := by
  obtain ⟨hi,hj,hij,hp,_,_,hA,hB,hC,hD⟩ := hB
  constructor
  · intro h
    exact noSol (two_protected_match hn hp (a := 1) (b := 0) (c := 2) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hi hj hu hij hiu hju (support_weaken hB) h (support_weaken hC) (support_weaken hD))
  · intro h
    exact noSol (two_protected_match hn hp (a := 0) (b := 1) (c := 2) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hi hj hu hij hiu hju (support_weaken hA) h (support_weaken hC) (support_weaken hD))

theorem unmatched_best_large {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    {t : ℝ} {A B C D : Finset (Fin m)} {i j u : Fin 4}
    (hB : StageB v t A B C D i j) (hu : u ≠ 0) (hiu : i ≠ u) (hju : j ≠ u)
    (noSol : ¬∃ A : Fin m → Fin 4, IsEFkX 2 v A) :
    ∃ r : Fin 4, (r = 2 ∨ r = 3) ∧
      (∀ s : Fin 4, trim 1 (v u) (![A,B,C,D] s) ≤ trim 1 (v u) (![A,B,C,D] r)) ∧
      value (v u) A < trim 1 (v u) (![A,B,C,D] r) ∧
      value (v u) B < trim 1 (v u) (![A,B,C,D] r) := by
  let X : Fin 4 → Finset (Fin m) := ![A,B,C,D]
  have both := unmatched_rejects hn hB hu hiu hju noSol
  obtain ⟨r,_,hr⟩ := exists_max_image univ (fun x => trim 1 (v u) (X x)) univ_nonempty
  have ha : value (v u) A < trim 1 (v u) (X r) := by
    by_contra! h
    apply both.1
    exact fun s => (trim_delete_antitone (by decide : 1 ≤ 2)).trans ((hr s (mem_univ s)).trans h)
  have hb : value (v u) B < trim 1 (v u) (X r) := by
    by_contra! h
    apply both.2
    exact fun s => (trim_delete_antitone (by decide : 1 ≤ 2)).trans ((hr s (mem_univ s)).trans h)
  refine ⟨r,?_,fun s => hr s (mem_univ s),ha,hb⟩
  fin_cases r
  · exact False.elim (not_lt_of_ge (trim_le_full (hn u) _) ha)
  · exact False.elim (not_lt_of_ge (trim_le_full (hn u) _) hb)
  · exact Or.inl rfl
  · exact Or.inr rfl

end Construction
end


-- FourTransfer
section
namespace Construction

open Finset

variable {m : Nat}

theorem first_transfer {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    (pos : ∀ g, 0 < v 0 g) {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} (hd : QuadDisjoint A B C D)
    {j : Fin 4} (hj : j ≠ 0)
    (ha : value (v 0) A = t) (hb : t < value (v 0) B) (hD : D.Nonempty)
    (hDA : value (v j) A ≤ trim 1 (v j) D)
    (hDB : trim 1 (v j) B ≤ value (v j) D)
    (hDC : trim 2 (v j) C ≤ value (v j) D) :
    trim 1 (v 0) C ≤ t := by
  by_contra! hbad
  have ht0 : 0 ≤ t := ha ▸ value_nonneg (hn 0) A
  obtain ⟨z,hz,hzval⟩ := above_trim_one (hn 0) ht0 hbad
  obtain ⟨h,hh,hhval⟩ := min_item (v j) (hn j) hD
  have hAB : Disjoint A B := hd 0 1 (by decide)
  have hAC : Disjoint A C := hd 0 2 (by decide)
  have hAD : Disjoint A D := hd 0 3 (by decide)
  have hBC : Disjoint B C := hd 1 2 (by decide)
  have hBD : Disjoint B D := hd 1 3 (by decide)
  have hCD : Disjoint C D := hd 2 3 (by decide)
  have hznA : z ∉ A := fun hx => disjoint_left.mp hAC hx hz
  have hhnA : h ∉ A := fun hx => disjoint_left.mp hAD hx hh
  have hznB : z ∉ B := fun hx => disjoint_left.mp hBC hx hz
  have hhnB : h ∉ B := fun hx => disjoint_left.mp hBD hx hh
  have hznD : z ∉ D := fun hx => disjoint_left.mp hCD hz hx
  have hhnC : h ∉ C := fun hx => disjoint_left.mp hCD hx hh
  have hne : z ≠ h := fun e => hznD (e ▸ hh)
  have check (x y : Fin m) (hxy : (x = z ∧ y = h) ∨ (x = h ∧ y = z))
      (horder : v j x ≤ v j y) (hgain : v j h ≤ v j y) : False := by
    have hxA : x ∉ A := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
    have hxB : x ∉ B := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
    have hyB : y ∉ B := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
    have hyA : y ∉ A := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
    have hxC : x ∉ C.erase z := by
      rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [hhnC]
    have hxD : x ∉ D.erase h := by
      rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [hznD]
    have hyC : y ∉ C.erase z := by
      rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [hhnC]
    have hyD : y ∉ D.erase h := by
      rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [hznD]
    have hdiff : x ≠ y := by
      rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hne
      · exact hne.symm
    let A' := insert x A
    let C' := C.erase z
    let D' := insert y (D.erase h)
    have hdis : QuadDisjoint A' B C' D' := by
      apply quad_disjoint
      · exact disjoint_insert_left.mpr ⟨hxB,hAB⟩
      · exact disjoint_insert_left.mpr ⟨hxC,hAC.mono_right (erase_subset _ _)⟩
      · apply disjoint_insert_left.mpr
        refine ⟨by simp [D',hdiff,hxD],disjoint_insert_right.mpr ?_⟩
        exact ⟨hyA,hAD.mono_right (erase_subset _ _)⟩
      · exact hBC.mono_right (erase_subset _ _)
      · exact disjoint_insert_right.mpr ⟨hyB,hBD.mono_right (erase_subset _ _)⟩
      · exact disjoint_insert_right.mpr ⟨hyC,hCD.mono (erase_subset _ _) (erase_subset _ _)⟩
    have hA' : value (v 0) A' = v 0 x + value (v 0) A := sum_insert hxA
    have hAj : value (v j) A' = v j x + value (v j) A := sum_insert hxA
    have hDj : value (v j) D' = v j y + trim 1 (v j) D := by
      have he : value (v j) D' = v j y + value (v j) (D.erase h) := sum_insert hyD
      rw [he,hhval]
    have hDr : value (v j) (D.erase h) + v j h = value (v j) D :=
      sum_erase_add D (v j) hh
    have hD'v : value (v j) D ≤ value (v j) D' := by linarith
    have hs : Supports 1 (v j) ![A',B,C',D'] 3 :=
      supports_four.mpr ⟨(trim_le_full (hn j) A').trans (by change value (v j) A' ≤ value (v j) D'; linarith),hDB.trans hD'v,
        (trim_erase_le hz).trans (hDC.trans hD'v),trim_le_full (hn j) D'⟩
    exact forbid_four_one ht hdis hj hs (by have hpos := pos x; linarith) hb hzval
  rcases le_total (v j z) (v j h) with horder | horder
  · exact check z h (Or.inl ⟨rfl,rfl⟩) horder le_rfl
  · exact check h z (Or.inr ⟨rfl,rfl⟩) horder horder

end Construction
end


-- FourNormalize
section
namespace Construction

open Finset

variable {m : Nat}

private theorem normalized_supports {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    {A B C D : Finset (Fin m)} (hp : PartitionOn ![A,B,C,D] univ) (i j : Fin 4)
    (hi : Supports 1 (v i) ![A,B,C,D] 2) (hj : Supports 1 (v j) ![A,B,C,D] 3) :
    ∃ C' D' : Finset (Fin m), C' ∪ D' = C ∪ D ∧ PartitionOn ![A,B,C',D'] univ ∧
      C'.card = C.card ∧ Supports 1 (v i) ![A,B,C',D'] 2 ∧ Supports 1 (v j) ![A,B,C',D'] 3 ∧
      (∀ k, trim k (v i) C ≤ trim k (v i) C' ∧ trim k (v i) D' ≤ trim k (v i) D ∧
        trim k (v j) D ≤ trim k (v j) D' ∧ trim k (v j) C' ≤ trim k (v j) C) ∧
      (∀ c ∈ C', ∀ d ∈ D', v i c ≤ v i d → v j d ≤ v j c →
        ¬ (v i c < v i d ∨ v j d < v j c)) := by
  obtain ⟨C',D',hU,hCD,hCard,hiV,hjV,hK,hNorm⟩ := normalized_pair (v i) (v j) C D
    (hp.2.2 2 3 (by decide))
  have ha : Disjoint A (C' ∪ D') := by
    rw [hU]
    exact disjoint_union_right.mpr ⟨hp.2.2 0 2 (by decide),hp.2.2 0 3 (by decide)⟩
  have hb : Disjoint B (C' ∪ D') := by
    rw [hU]
    exact disjoint_union_right.mpr ⟨hp.2.2 1 2 (by decide),hp.2.2 1 3 (by decide)⟩
  have AB : Disjoint A B := hp.2.2 0 1 (by decide)
  have hcover : (A ∪ B) ∪ (C' ∪ D') = univ := by
    rw [hU]
    apply eq_univ_of_forall
    intro g
    obtain ⟨r,hr⟩ := hp.2.1 g (mem_univ _)
    fin_cases r
    · exact mem_union_left _ (mem_union_left _ hr)
    · exact mem_union_left _ (mem_union_right _ hr)
    · exact mem_union_right _ (mem_union_left _ hr)
    · exact mem_union_right _ (mem_union_right _ hr)
  have hpart := quad_partition (quad_disjoint AB (disjoint_union_right.mp ha).1
    (disjoint_union_right.mp ha).2 (disjoint_union_right.mp hb).1 (disjoint_union_right.mp hb).2
    hCD) hcover
  have hU0 : Supports 1 (v i) ![A,B,C',D'] 2 :=
    supports_four.mpr ⟨(hi 0).trans hiV,(hi 1).trans hiV,trim_le_full (hn i) _,
      (hK 1).2.1.trans ((hi 3).trans hiV)⟩
  have hV0 : Supports 1 (v j) ![A,B,C',D'] 3 :=
    supports_four.mpr ⟨(hj 0).trans hjV,(hj 1).trans hjV,
      (hK 1).2.2.2.trans ((hj 2).trans hjV),trim_le_full (hn j) _⟩
  exact ⟨C',D',hU,hpart,hCard,hU0,hV0,hK,hNorm⟩

theorem normalized_order {u v : Fin m → ℝ} {C D : Finset (Fin m)}
    (hNorm : ∀ c ∈ C, ∀ d ∈ D, u c ≤ u d → v d ≤ v c → ¬ (u c < u d ∨ v d < v c)) :
    ∀ c ∈ C, ∀ d ∈ D, (u c < u d → v c < v d) ∧ (v d < v c → u d < u c) := by
  intro c hc d hd'
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · by_contra! hbad
    exact hNorm c hc d hd' hh.le hbad (Or.inl hh)
  · by_contra! hbad
    exact hNorm c hc d hd' hbad hh.le (Or.inr hh)

end Construction
end


-- FourSeparate
section
namespace Construction

open Finset
variable {m : Nat}

theorem least_item_double_bound {u : Fin m → ℝ} (hn : ∀ g, 0 ≤ u g)
    {S : Finset (Fin m)} {g : Fin m} (hg : g ∈ S)
    (hmin : ∀ h ∈ S, u g ≤ u h) (hsize : 1 < S.card) :
    trim 2 u S + u g ≤ value u (S.erase g) := by
  have hne : (S.erase g).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hg]
    omega
  obtain ⟨h,hh,hv⟩ := min_item u hn hne
  have hsum : value u ((S.erase g).erase h) + u h = value u (S.erase g) :=
    sum_erase_add (S.erase g) u hh
  rw [hv, trim_erase_min hg hmin] at hsum
  linarith [hmin h (erase_subset _ _ hh)]

theorem distinct_singletons {u : Fin m → ℝ}
    (h : Function.Injective (value u)) : Function.Injective u := by
  intro a b hab
  have eq : value u ({a} : Finset (Fin m)) = value u {b} := by simpa [value] using hab
  exact singleton_inj.mp (h eq)

theorem two_separate_best_impossible {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    (pos : ∀ g, 0 < v 0 g) {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} (hd : QuadDisjoint A B C D)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hinj : Function.Injective (value (v i)))
    (ha : value (v 0) A = t) (hb : t < value (v 0) B)
    (hIA : value (v i) A < trim 2 (v i) C) (hIB : value (v i) B < trim 2 (v i) C)
    (hIC : trim 2 (v i) D ≤ trim 2 (v i) C)
    (hJA : value (v j) A < trim 2 (v j) D) (hJB : value (v j) B < trim 2 (v j) D)
    (hJD : trim 2 (v j) C ≤ trim 2 (v j) D)
    (hnorm : ∀ c ∈ C, ∀ d ∈ D, v i c < v i d → v j c < v j d) : False := by
  have hCsz : 2 < C.card := by
    by_contra! hle
    rw [trim_small hle] at hIA
    exact not_lt_of_ge (value_nonneg (hn i) _) hIA
  have hDsz : 2 < D.card := by
    by_contra! hle
    rw [trim_small hle] at hJA
    exact not_lt_of_ge (value_nonneg (hn j) _) hJA
  obtain ⟨g,hg,hgmin⟩ := exists_min_image C (v i) (card_pos.mp (by omega))
  obtain ⟨h,hh,hhmin⟩ := exists_min_image D (v j) (card_pos.mp (by omega))
  have hAB : Disjoint A B := hd 0 1 (by decide)
  have hAC : Disjoint A C := hd 0 2 (by decide)
  have hAD : Disjoint A D := hd 0 3 (by decide)
  have hBC : Disjoint B C := hd 1 2 (by decide)
  have hBD : Disjoint B D := hd 1 3 (by decide)
  have hCD : Disjoint C D := hd 2 3 (by decide)
  have hgh : g ≠ h := fun e => disjoint_left.mp hCD (e ▸ hg) hh
  have vne : v i g ≠ v i h := fun e => hgh (distinct_singletons hinj e)
  obtain ⟨x,hx,hxi,hxj⟩ : ∃ x, (x = g ∨ x = h) ∧ v i x ≤ v i g ∧ v j x ≤ v j h := by
    rcases lt_or_gt_of_ne vne with he | he
    · exact ⟨g,Or.inl rfl,le_rfl,(hnorm g hg h hh he).le⟩
    · exact ⟨h,Or.inr rfl,he.le,le_rfl⟩
  let P := insert x A
  let Q := C.erase g
  let R := D.erase h
  have hxA : x ∉ A := by
    rcases hx with rfl | rfl
    · exact fun hm => disjoint_left.mp hAC hm hg
    · exact fun hm => disjoint_left.mp hAD hm hh
  have hxB : x ∉ B := by
    rcases hx with rfl | rfl
    · exact fun hm => disjoint_left.mp hBC hm hg
    · exact fun hm => disjoint_left.mp hBD hm hh
  have hxQ : x ∉ Q := by
    rcases hx with rfl | rfl
    · exact notMem_erase x C
    · exact fun hm => disjoint_left.mp hCD (erase_subset _ _ hm) hh
  have hxR : x ∉ R := by
    rcases hx with rfl | rfl
    · exact fun hm => disjoint_left.mp hCD hg (erase_subset _ _ hm)
    · exact notMem_erase x D
  have hdis : QuadDisjoint P B Q R :=
    quad_disjoint (disjoint_insert_left.mpr ⟨hxB,hAB⟩)
      (disjoint_insert_left.mpr ⟨hxQ,hAC.mono_right (erase_subset _ _)⟩)
      (disjoint_insert_left.mpr ⟨hxR,hAD.mono_right (erase_subset _ _)⟩)
      (hBC.mono_right (erase_subset _ _)) (hBD.mono_right (erase_subset _ _))
      (hCD.mono (erase_subset _ _) (erase_subset _ _))
  have hiV : trim 2 (v i) C + v i g ≤ value (v i) Q :=
    least_item_double_bound (hn i) hg hgmin (by omega)
  have hjV : trim 2 (v j) D + v j h ≤ value (v j) R :=
    least_item_double_bound (hn j) hh hhmin (by omega)
  have hPi : value (v i) P = v i x + value (v i) A := sum_insert hxA
  have hPj : value (v j) P = v j x + value (v j) A := sum_insert hxA
  have hPzero : value (v 0) P = v 0 x + value (v 0) A := sum_insert hxA
  have hPiQ : value (v i) P ≤ value (v i) Q := by linarith
  have hBiQ : value (v i) B ≤ value (v i) Q := by linarith [hn i g]
  have hRQi : trim 1 (v i) R ≤ value (v i) Q := by
    refine (trim_erase_le hh).trans (hIC.trans ?_)
    linarith [hn i g]
  have hPjR : value (v j) P ≤ value (v j) R := by linarith
  have hBjR : value (v j) B ≤ value (v j) R := by linarith [hn j h]
  have hQRj : trim 1 (v j) Q ≤ value (v j) R := by
    refine (trim_erase_le hg).trans (hJD.trans ?_)
    linarith [hn j h]
  have hsI : Supports 1 (v i) ![P,B,Q,R] 2 :=
    supports_four.mpr ⟨(trim_le_full (hn i) _).trans hPiQ,
      (trim_le_full (hn i) _).trans hBiQ,trim_le_full (hn i) _,hRQi⟩
  have hsJ : Supports 1 (v j) ![P,B,Q,R] 3 :=
    supports_four.mpr ⟨(trim_le_full (hn j) _).trans hPjR,
      (trim_le_full (hn j) _).trans hBjR,hQRj,trim_le_full (hn j) _⟩
  exact forbid_four_two ht hdis hi hj hij hsI hsJ (by linarith [pos x]) hb

end Construction
end


-- ThreeCase
section
namespace Construction

open Finset

variable {m : Nat}

private theorem score_from_one {v : Fin 3 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    {t : ℝ} (ht : dominantScore v t)
    {A B C : Finset (Fin m)} {i : Fin 3} (_hi : i ≠ 0)
    (hd : DisjointBundles ![A,B,C])
    (hA : value (v 0) A = t) (hB : t < value (v 0) B)
    (hC : Supports 1 (v i) ![A,B,C] 2)
    (pos : ∀ g, 0 < v 0 g) :
    ∃ B' C', PartitionOn ![A,B',C'] univ ∧ t < value (v 0) B' ∧
      Supports 1 (v 0) ![A,B',C'] 0 ∧ Supports 1 (v 0) ![A,B',C'] 1 ∧
      Supports 1 (v i) ![A,B',C'] 2 := by
  obtain ⟨B', hsub, hB', hminimal⟩ := minimal_above (v 0) B hB
  let C' := univ \ (A ∪ B')
  have hAB : Disjoint A B := hd 0 1 (by decide)
  have hAC : Disjoint A C := hd 0 2 (by decide)
  have hBC : Disjoint B C := hd 1 2 (by decide)
  have hAB' := hAB.mono_right hsub
  have hAC' : Disjoint A C' := disjoint_sdiff.mono_left subset_union_left
  have hBC' : Disjoint B' C' := disjoint_sdiff.mono_left subset_union_right
  have hCC' : C ⊆ C' := by
    intro g hg
    refine mem_sdiff.mpr ⟨mem_univ _, fun hb => ?_⟩
    rcases mem_union.mp hb with ha | hb
    · exact disjoint_left.mp hAC ha hg
    · exact disjoint_left.mp hBC (hsub hb) hg
  have hp := tuple_complete (tuple_disjoint hAB' hAC' hBC')
    (show A ∪ B' ∪ C' = univ from union_sdiff_of_subset (subset_univ _))
  have h0 := value_nonneg (hn 0) A
  have ht0 : 0 ≤ t := hA ▸ h0
  have htB : trim 1 (v 0) B' ≤ t := trim_one_le (hn 0) ht0 hminimal
  have htC : trim 1 (v 0) C' ≤ t := by
    by_contra! he
    obtain ⟨g,hg,hr⟩ := above_trim_one (hn 0) ht0 he
    have hgn : g ∉ A := fun h => disjoint_left.mp hAC' h hg
    have hgb : g ∉ B' := fun h => disjoint_left.mp hBC' h hg
    have hdis₁ : Disjoint (insert g A) B' := disjoint_insert_left.mpr ⟨hgb,hAB'⟩
    have hdis₂ := disjoint_insert_erase (g := g) hAC'
    have hdis₃ := hBC'.mono_right (erase_subset g C')
    have hVal : value (v 0) (insert g A) = v 0 g + value (v 0) A := sum_insert hgn
    exact forbid_unassigned ht (tuple_disjoint hdis₁ hdis₂ hdis₃)
      (by have hp := pos g; linarith) hB' hr
  have h0A : Supports 1 (v 0) ![A,B',C'] 0 :=
    supports_iff_tuple.mpr ⟨trim_le_full (hn 0) _, hA.symm ▸ htB, hA.symm ▸ htC⟩
  have h0B : Supports 1 (v 0) ![A,B',C'] 1 :=
    supports_iff_tuple.mpr ⟨(trim_le_full (hn 0) _).trans (hA.trans_lt hB').le,
      trim_le_full (hn 0) _, htC.trans hB'.le⟩
  have hC' : Supports 1 (v i) ![A,B',C'] 2 := by
    obtain ⟨ha,hb,_⟩ := supports_iff_tuple.mp hC
    refine support_self_tuple (hn i) (ha.trans (value_mono (hn i) hCC')) ?_
    exact (trim_mono hsub).trans (hb.trans (value_mono (hn i) hCC'))
  exact ⟨B', C', hp, hB', h0A, h0B, hC'⟩

private theorem remove_one_or_match {v : Fin 3 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    (pos : ∀ g, 0 < v 0 g) {t : ℝ} (ht : dominantScore v t)
    {A B C : Finset (Fin m)} {i : Fin 3} (hi : i ≠ 0)
    (hp : PartitionOn ![A,B,C] univ) (hA : value (v 0) A = t)
    (hB : t < value (v 0) B)
    (hbest : ∀ D : Fin 3, trim 1 (v i) (![A,B,C] D) ≤ trim 1 (v i) C)
    {g : Fin m} (hg : g ∈ C) (hv : value (v i) (C.erase g) = trim 1 (v i) C) :
    value (v i) (C.erase g) < value (v i) (insert g A) := by
  by_contra! he
  have hab : Disjoint A B := hp.2.2 0 1 (by decide)
  have hac : Disjoint A C := hp.2.2 0 2 (by decide)
  have hbc : Disjoint B C := hp.2.2 1 2 (by decide)
  have hgn : g ∉ A := fun h => disjoint_left.mp hac h hg
  have hgb : g ∉ B := fun h => disjoint_left.mp hbc h hg
  have hdis₁ : Disjoint (insert g A) B := disjoint_insert_left.mpr ⟨hgb,hab⟩
  have hdis₂ := disjoint_insert_erase (g := g) hac
  have hdis₃ := hbc.mono_right (erase_subset g C)
  have hVal : value (v 0) (insert g A) = v 0 g + value (v 0) A := sum_insert hgn
  have hsup : Supports 1 (v i) ![insert g A,B,C.erase g] 2 :=
    support_self_tuple (hn i) ((trim_le_full (hn i) _).trans he) (by rw [hv]; exact hbest 1)
  exact forbid_assigned ht hi (tuple_disjoint hdis₁ hdis₂ hdis₃)
    (by have hp := pos g; linarith) hB hsup

end Construction
end


-- ThreeShared
section
namespace Construction

open Finset

variable {m : Nat}

private theorem shared_best {v : Fin 3 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    (pos : ∀ i g, 0 < v i g) {t : ℝ} (ht : dominantScore v t)
    {A B C : Finset (Fin m)} {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hp : PartitionOn ![A,B,C] univ) (hA : value (v 0) A = t)
    (hB : t < value (v 0) B)
    (hbestI : ∀ D : Fin 3, trim 1 (v i) (![A,B,C] D) ≤ trim 1 (v i) C)
    (hbestJ : ∀ D : Fin 3, trim 1 (v j) (![A,B,C] D) ≤ trim 1 (v j) C) :
    ∃ P : Fin m → Fin 3, IsEFkX 1 v P := by
  have hab : Disjoint A B := hp.2.2 0 1 (by decide)
  have hac : Disjoint A C := hp.2.2 0 2 (by decide)
  have hbc : Disjoint B C := hp.2.2 1 2 (by decide)
  have cover : A ∪ B ∪ C = univ := by
    apply eq_univ_of_forall
    intro g
    obtain ⟨d, hd⟩ := hp.2.1 g (mem_univ _)
    fin_cases d
    · exact mem_union.mpr (Or.inl (mem_union_left _ hd))
    · exact mem_union.mpr (Or.inl (mem_union_right _ hd))
    · exact mem_union_right _ hd
  by_cases hc : C.Nonempty
  · obtain ⟨a, ha, hva⟩ := min_item (v i) (hn i) hc
    obtain ⟨b, hb, hvb⟩ := min_item (v j) (hn j) hc
    have hla := remove_one_or_match hn (pos 0) ht hi hp hA hB hbestI ha hva
    have hlb := remove_one_or_match hn (pos 0) ht hj hp hA hB hbestJ hb hvb
    let pool := A ∪ C
    have hpart (g : Fin m) (hg : g ∈ C) : pool \ (insert g A) = C.erase g := by
      ext x
      simp only [pool, mem_sdiff, mem_union, mem_insert, mem_erase]
      have h : x ∈ A → x ∉ C := fun he => disjoint_left.mp hac he
      tauto
    have hsubs (g : Fin m) (hg : g ∈ C) : insert g A ⊆ pool :=
      insert_subset (mem_union_right _ hg) subset_union_left
    have hsplitJ : value (v j) (insert b A) + value (v j) (C.erase b) = value (v j) pool :=
      split_value (by rw [← hpart b hb, union_sdiff_of_subset (hsubs b hb)])
        (disjoint_insert_erase hac)
    obtain ⟨P,Q,hU,hD,hM,hPI,hQJ⟩ := threshold_split pool (v i) (v j) (hn i) (hn j)
      (trim 1 (v i) C) (trim 1 (v j) C)
      ⟨insert a A,hsubs a ha,hva ▸ hla.le,by rw [hpart a ha,hva]⟩ (by linarith)
    have hBP : Disjoint B P := (disjoint_union_right.mpr ⟨hab.symm, hbc⟩).mono_right
      (by change P ⊆ pool; rw [← hU]; exact subset_union_left)
    have hBQ : Disjoint B Q := (disjoint_union_right.mpr ⟨hab.symm, hbc⟩).mono_right
      (by change Q ⊆ pool; rw [← hU]; exact subset_union_right)
    have hnewD := tuple_disjoint hBP hBQ hD
    have hpI : Supports 1 (v i) ![B,P,Q] 1 :=
      supports_iff_tuple.mpr ⟨(hbestI 1).trans hPI,trim_le_full (hn i) _,hM.1⟩
    have hpJ : Supports 1 (v j) ![B,P,Q] 2 :=
      support_self_tuple (hn j) ((hbestJ 1).trans hQJ) hM.2
    have h0 : Supports 1 (v 0) ![B,P,Q] 0 := by
      by_contra hbad
      rw [supports_iff_tuple] at hbad
      push Not at hbad
      have hBself := trim_le_full (k := 1) (hn 0) B
      by_cases hf : value (v 0) B < trim 1 (v 0) P
      · exact forbid_assigned ht hj hnewD hB (hB.trans (hf.trans_le (trim_le_full (hn 0) _))) hpJ
      · have hQ' : value (v 0) B < trim 1 (v 0) Q := hbad hBself (le_of_not_gt hf)
        have hc' : Supports 1 (v i) ![B,Q,P] 2 := by
          obtain ⟨h1,h2,h3⟩ := supports_iff_tuple.mp hpI
          exact supports_iff_tuple.mpr ⟨h1,h3,h2⟩
        exact forbid_assigned ht hi (tuple_disjoint hBQ hBP hD.symm) hB
          (hB.trans (hQ'.trans_le (trim_le_full (hn 0) _))) hc'
    have hUC : B ∪ P ∪ Q = univ := by
      calc
        B ∪ P ∪ Q = B ∪ (P ∪ Q) := union_assoc _ _ _
        _ = B ∪ (A ∪ C) := congrArg (B ∪ ·) hU
        _ = A ∪ B ∪ C := by ac_rfl
        _ = univ := cover
    exact three_pick hn hi hj hij (tuple_complete hnewD hUC) h0 hpI hpJ
  · have hc0 : C = ∅ := not_nonempty_iff_eq_empty.mp hc
    have zero_trim : trim 1 (v i) C = 0 := trim_small (by simp [hc0])
    have trim_all (D : Fin 3) : trim 1 (v i) (![A,B,C] D) ≤ 0 := by
      rw [← zero_trim]
      exact hbestI D
    have small (D : Fin 3) : (![A,B,C] D : Finset (Fin m)).card ≤ 1 := by
      by_contra! hh
      have hne : (![A,B,C] D : Finset (Fin m)).Nonempty := card_pos.mp (by omega)
      obtain ⟨g,hg⟩ := hne
      have hg' : ({g} : Finset (Fin m)) ⊆ ![A,B,C] D := singleton_subset_iff.mpr hg
      have h := value_le_trim (k := 1) (u := v i) hg' (by simp; omega)
      have hle := h.trans (trim_all D)
      have hgval : value (v i) ({g} : Finset (Fin m)) = v i g := by simp [value]
      exact (not_le.mpr (pos i g)) (hgval ▸ hle)
    have each (x : Fin 3) : Supports 1 (v x) ![A,B,C] x := by
      intro y
      rw [trim_small (small y)]
      exact value_nonneg (hn x) _
    exact three_pick hn (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) hp (each 0) (each 1) (each 2)

end Construction
end


-- ThreeFinal
section
namespace Construction

open Finset

variable {m : Nat}

private theorem tuple_cover_eq {A B C : Finset (Fin m)} (hp : PartitionOn ![A,B,C] univ) :
    A ∪ B ∪ C = univ := by
  apply eq_univ_of_forall
  intro g
  obtain ⟨d, hd⟩ := hp.2.1 g (mem_univ _)
  fin_cases d
  · exact mem_union.mpr (Or.inl (mem_union_left _ hd))
  · exact mem_union.mpr (Or.inl (mem_union_right _ hd))
  · exact mem_union_right _ hd

private theorem pick_available {v : Fin 3 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    {A B C : Finset (Fin m)} {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hp : PartitionOn ![A,B,C] univ)
    (h0A : Supports 1 (v 0) ![A,B,C] 0) (h0B : Supports 1 (v 0) ![A,B,C] 1)
    (hl : Supports 1 (v i) ![A,B,C] 0 ∨ Supports 1 (v i) ![A,B,C] 1)
    (hr : Supports 1 (v j) ![A,B,C] 2) :
    ∃ P : Fin m → Fin 3, IsEFkX 1 v P := by
  rcases hl with ha | hb
  · have hab : Disjoint A B := hp.2.2 0 1 (by decide)
    have hac : Disjoint A C := hp.2.2 0 2 (by decide)
    have hbc : Disjoint B C := hp.2.2 1 2 (by decide)
    have hu : B ∪ A ∪ C = univ := by rw [union_comm B A, tuple_cover_eq hp]
    have hswap := tuple_complete (tuple_disjoint hab.symm hbc hac) hu
    obtain ⟨h1,h2,h3⟩ := supports_iff_tuple.mp h0B
    obtain ⟨h4,h5,h6⟩ := supports_iff_tuple.mp hr
    exact three_pick hn hi hj hij hswap (supports_iff_tuple.mpr ⟨h2,h1,h3⟩)
      (exchange_bundles ha) (supports_iff_tuple.mpr ⟨h5,h4,h6⟩)
  · exact three_pick hn hi hj hij hp h0A hb hr

private theorem three_from_one {v : Fin 3 → Fin m → ℝ} (pos : ∀ i g, 0 < v i g)
    {t : ℝ} (ht : dominantScore v t)
    {A B C : Finset (Fin m)} {i : Fin 3} (hi : i ≠ 0)
    (hd : DisjointBundles ![A,B,C]) (hA : value (v 0) A = t)
    (hB : t < value (v 0) B) (hC : Supports 1 (v i) ![A,B,C] 2) :
    ∃ P : Fin m → Fin 3, IsEFkX 1 v P := by
  have hn (a g) : 0 ≤ v a g := (pos a g).le
  obtain ⟨B',C',hp,hB',h0A,h0B,hC'⟩ := score_from_one hn ht hi hd hA hB hC (pos 0)
  let j : Fin 3 := if i = 1 then 2 else 1
  have hj : j ≠ 0 := by
    dsimp [j]
    split <;> decide
  have hij : i ≠ j := by
    intro he
    by_cases hi₁ : i = 1
    · simp [j,hi₁] at he
    · simp [j,hi₁] at he
  obtain ⟨xu, hxu, hs⟩ := tuple_max_best (hn j) (![A,B',C'] : Fin 3 → Finset (Fin m))
  fin_cases xu
  · exact pick_available hn hj hi hij.symm hp h0A h0B (Or.inl hs) hC'
  · exact pick_available hn hj hi hij.symm hp h0A h0B (Or.inr hs) hC'
  · obtain ⟨xi,hxi,hs'⟩ := tuple_max_best (hn i) (![A,B',C'] : Fin 3 → Finset (Fin m))
    fin_cases xi
    · exact pick_available hn hi hj hij hp h0A h0B (Or.inl hs') hs
    · exact pick_available hn hi hj hij hp h0A h0B (Or.inr hs') hs
    · exact shared_best hn pos ht hi hj hij hp hA hB' hxi hxu

private theorem swap_ac {A B C : Finset (Fin m)} (h : DisjointBundles ![A,B,C]) :
    DisjointBundles ![C,A,B] := tuple_disjoint
      (h 2 0 (by decide)) (h 2 1 (by decide)) (h 0 1 (by decide))

private theorem rotate_support {A B C : Finset (Fin m)} {u : Fin m → ℝ}
    (hs : Supports 1 u ![A,B,C] 1) : Supports 1 u ![C,A,B] 2 := by
  obtain ⟨h1,h2,h3⟩ := supports_iff_tuple.mp hs
  exact supports_iff_tuple.mpr ⟨h3,h1,h2⟩

private theorem swap_disjoint {A B C : Finset (Fin m)} (h : DisjointBundles ![A,B,C]) :
    DisjointBundles ![B,A,C] := tuple_disjoint
      (h 1 0 (by decide)) (h 1 2 (by decide)) (h 0 2 (by decide))

private theorem one_with_order {v : Fin 3 → Fin m → ℝ} (pos : ∀ i g, 0 < v i g)
    (inj : Function.Injective (value (v 0))) {t : ℝ} (ht : dominantScore v t)
    {A B C : Finset (Fin m)} {i : Fin 3} (hi : i ≠ 0)
    (hd : DisjointBundles ![A,B,C]) (ht0 : 0 < t)
    (hmin : min (value (v 0) A) (value (v 0) B) = t)
    (hC : Supports 1 (v i) ![A,B,C] 2) :
    ∃ P : Fin m → Fin 3, IsEFkX 1 v P := by
  have hnot : value (v 0) A ≠ value (v 0) B := by
    intro e
    have he : A = B := inj e
    have hD : Disjoint A B := hd 0 1 (by decide)
    have h0 : A = ∅ := by simpa [← he] using hD
    rw [← he,h0] at hmin
    have ht' : t = 0 := by simpa [value] using hmin.symm
    linarith
  rcases lt_or_gt_of_ne hnot with h | h
  · have he := (min_eq_left h.le).symm.trans hmin
    exact three_from_one pos ht hi hd he (he ▸ h) hC
  · have he := (min_eq_right h.le).symm.trans hmin
    obtain ⟨h1,h2,h3⟩ := supports_iff_tuple.mp hC
    exact three_from_one pos ht hi (swap_disjoint hd) he (he ▸ h)
      (supports_iff_tuple.mpr ⟨h2,h1,h3⟩)

private theorem three_generic {v : Fin 3 → Fin m → ℝ} (pos : ∀ i g, 0 < v i g)
    (inj : Function.Injective (value (v 0))) (hm : 3 ≤ m) :
    ∃ P : Fin m → Fin 3, IsEFkX 1 v P := by
  obtain ⟨X,k,hC,hmax⟩ := config_exists_max v
  let t := three_score v X k
  have ht : dominantScore v t := hmax
  let f (i : Fin 3) : Fin m := ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  let start (i : Fin 3) : Finset (Fin m) := {f i}
  have hdStart : DisjointBundles start := by
    intro i j hij
    simp only [start,disjoint_singleton]
    exact fun h => hij (Fin.ext (by exact congrArg (fun x : Fin m => x.val) h))
  have hstart := ht start none ⟨hdStart,trivial⟩
  have hs0 (i : Fin 3) : 0 < value (v 0) (start i) := by
    simpa [start,value] using pos 0 (f i)
  change min (value (v 0) (start 0)) (min (value (v 0) (start 1)) (value (v 0) (start 2))) ≤ t at hstart
  have ht0 := (lt_min (hs0 0) (lt_min (hs0 1) (hs0 2))).trans_le hstart
  have hx : (![X 0,X 1,X 2] : Fin 3 → Finset (Fin m)) = X := by
    funext i
    fin_cases i <;> rfl
  cases k with
  | some i =>
    obtain ⟨hd,hi,hC⟩ := hC
    rw [← hx] at hd hC
    exact one_with_order pos inj ht hi hd ht0 rfl hC
  | none =>
    obtain ⟨d, _, hd⟩ := tuple_max_best (B := X) (show ∀ g, 0 ≤ v 1 g from fun g => (pos 1 g).le)
    have hf : t ≤ value (v 0) (X 0) ∧ t ≤ value (v 0) (X 1) ∧ t ≤ value (v 0) (X 2) := by
      dsimp [t,three_score]
      exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    fin_cases d
    · have hD : DisjointBundles ![X 1,X 2,X 0] := tuple_disjoint
        (hC.1 1 2 (by decide)) (hC.1 1 0 (by decide)) (hC.1 2 0 (by decide))
      have hs : Supports 1 (v 1) ![X 1,X 2,X 0] 2 :=
        supports_iff_tuple.mpr ⟨hd 1,hd 2,hd 0⟩
      have eq : min (value (v 0) (X 1)) (value (v 0) (X 2)) = t :=
        le_antisymm (ht _ (some 1) ⟨hD,by decide,hs⟩) (le_min hf.2.1 hf.2.2)
      exact one_with_order pos inj ht (by decide) hD ht0 eq hs
    · have hD : DisjointBundles ![X 0,X 2,X 1] := tuple_disjoint
        (hC.1 0 2 (by decide)) (hC.1 0 1 (by decide)) (hC.1 2 1 (by decide))
      have hs : Supports 1 (v 1) ![X 0,X 2,X 1] 2 :=
        supports_iff_tuple.mpr ⟨hd 0,hd 2,hd 1⟩
      have eq : min (value (v 0) (X 0)) (value (v 0) (X 2)) = t :=
        le_antisymm (ht _ (some 1) ⟨hD,by decide,hs⟩) (le_min hf.1 hf.2.2)
      exact one_with_order pos inj ht (by decide) hD ht0 eq hs
    · have hD : DisjointBundles ![X 0,X 1,X 2] := hx.symm ▸ hC.1
      have hs : Supports 1 (v 1) ![X 0,X 1,X 2] 2 := hx.symm ▸ hd
      have eq : min (value (v 0) (X 0)) (value (v 0) (X 1)) = t :=
        le_antisymm (ht X (some 1) ⟨hC.1,by decide,hd⟩) (le_min hf.1 hf.2.1)
      exact one_with_order pos inj ht (by decide) hD ht0 eq hs

end Construction
end


-- Assemble
section
namespace Construction

def HardCases : Prop :=
  ∀ n m : Nat, (n = 3 ∨ n = 4) → 2 * n + 2 < m →
    ∀ w : Fin n → Fin m → ℝ, (∀ i g, 0 < w i g) →
    (∀ i, Function.Injective (value (w i))) →
    ∃ A : Fin m → Fin n, IsEFkX 2 w A

private theorem exact_remaining : EF2XExistence ↔ HardCases := by
  constructor
  · intro h n m hn _ w hw _
    exact h n m (by omega) (by omega) w (fun i g => (hw i g).le)
  · intro h
    apply reduce_to_positive_nondegenerate.mpr
    intro n m hn h4 w hw hi
    have hw0 : ∀ i g, 0 ≤ w i g := fun i g => (hw i g).le
    by_cases hsize : m ≤ 2 * n + 2
    · exact small_goods hn hsize w hw0
    by_cases h1 : n = 1
    · subst n
      exact one_agent w hw0
    by_cases h2 : n = 2
    · subst n
      obtain ⟨A,hA⟩ := two_agents w hw0
      refine ⟨A, (frozen_iff hw0).mpr ?_⟩
      intro i j
      exact (trim_delete_antitone (by decide : 1 ≤ 2)).trans ((frozen_iff hw0).mp hA i j)
    exact h n m (by omega) (by omega) w hw hi

end Construction
end


-- ThreeSolution
section
namespace Construction

open Finset

private theorem three_agents_efx {m : Nat} (v : Fin 3 → Fin m → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : Fin m → Fin 3, IsEFkX 1 v A := by
  by_cases hm : 3 ≤ m
  · obtain ⟨w, wp, wi, hlt⟩ := positive_nondegenerate v hv
    obtain ⟨A,hA⟩ := three_generic wp (wi 0) hm
    refine ⟨A, fun i j D hd hD => ?_⟩
    by_contra! hV
    exact not_lt_of_ge (hA i j D hd hD)
      (hlt i (allocBundle A i) (allocBundle A j \ D) hV)
  · let A : Fin m → Fin 3 := fun g => ⟨g.val, by have h := g.isLt; omega⟩
    have ha (i : Fin 3) : (allocBundle A i).card ≤ 1 := by
      apply card_le_one.mpr
      intro a h₁ b h₂
      have h₁' : A a = i := (mem_filter.mp h₁).2
      have h₂' : A b = i := (mem_filter.mp h₂).2
      exact Fin.ext (congrArg (fun x : Fin 3 => x.val) (h₁'.trans h₂'.symm))
    refine ⟨A, (frozen_iff hv).mpr ?_⟩
    intro i j
    rw [trim_small (ha j)]
    exact value_nonneg (hv i) _

def OnlyFour : Prop :=
  ∀ m : Nat, 10 < m → ∀ w : Fin 4 → Fin m → ℝ, (∀ i g, 0 < w i g) →
    (∀ i, Function.Injective (value (w i))) → ∃ A : Fin m → Fin 4, IsEFkX 2 w A

private theorem reduced_to_four : EF2XExistence ↔ OnlyFour := by
  constructor
  · intro h m _ w hw _
    exact h 4 m (by decide) (by decide) w (fun i g => (hw i g).le)
  · intro h
    apply exact_remaining.mpr
    intro n m hn hm w hw hinj
    rcases hn with rfl | rfl
    · have hw' : ∀ i g, 0 ≤ w i g := fun i g => (hw i g).le
      obtain ⟨A,hA⟩ := three_agents_efx w hw'
      refine ⟨A, (frozen_iff hw').mpr ?_⟩
      intro i j
      exact (trim_delete_antitone (by decide : 1 ≤ 2)).trans ((frozen_iff hw').mp hA i j)
    · exact h m (by omega) w hw hinj

end Construction
end


-- Residual
section
namespace Construction

def CloseStageB : Prop :=
  ∀ m : Nat, 10 < m → ∀ v : Fin 4 → Fin m → ℝ,
    (∀ i g, 0 < v i g) → (∀ i, Function.Injective (value (v i))) →
    ∀ t A B C D i j, maximal_bound v t → StageB v t A B C D i j →
      ∃ P : Fin m → Fin 4, IsEFkX 2 v P

private theorem exact_stage_B : EF2XExistence ↔ CloseStageB := by
  constructor
  · intro h m _ v hp _ _ _ _ _ _ _ _ _ _
    exact h 4 m (by decide) (by decide) v (fun i g => (hp i g).le)
  · intro close
    apply reduced_to_four.mpr
    intro m hm v vp vi
    rcases first_stage vp (vi 0) (by omega : 4 ≤ m) with h | ⟨t,A,B,C,D,i,j,ht,hs⟩
    · exact h
    · exact close m hm v vp vi t A B C D i j ht hs

end Construction
end


-- StageStar
section
namespace Construction

open Finset

variable {m : Nat}

def StageStar (v : Fin 4 → Fin m → ℝ) (t : ℝ) (A B C D : Finset (Fin m)) (i j : Fin 4) : Prop :=
  StageB v t A B C D i j ∧
    (∀ s : Fin 4, trim 1 (v j) (![A,B,C,D] s) ≤ trim 1 (v j) D) ∧
    value (v j) A < trim 1 (v j) D ∧ value (v j) B < trim 1 (v j) D

theorem swap_last_partition {A B C D : Finset (Fin m)} (h : PartitionOn ![A,B,C,D] univ) :
    PartitionOn ![A,B,D,C] univ := by
  refine ⟨fun _ => subset_univ _, ?_, ?_⟩
  · intro g hg
    obtain ⟨r,hr⟩ := h.2.1 g hg
    fin_cases r
    · exact ⟨0,hr⟩
    · exact ⟨1,hr⟩
    · exact ⟨3,hr⟩
    · exact ⟨2,hr⟩
  · exact quad_disjoint (h.2.2 0 1 (by decide)) (h.2.2 0 3 (by decide))
      (h.2.2 0 2 (by decide)) (h.2.2 1 3 (by decide)) (h.2.2 1 2 (by decide))
      (h.2.2 3 2 (by decide))

private theorem orient_star {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    {t : ℝ} {A B C D : Finset (Fin m)} {i j : Fin 4}
    (hB : StageB v t A B C D i j)
    (noSol : ¬∃ P : Fin m → Fin 4, IsEFkX 2 v P) :
    ∃ (C' D' : Finset (Fin m)) (i' j' : Fin 4), StageStar v t A B C' D' i' j' := by
  obtain ⟨hi,hj,hij,hp,ha,hb,hA,hB',hC,hD⟩ := hB
  have others : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∃ u : Fin 4, u ≠ 0 ∧ i ≠ u ∧ j ≠ u := by decide +kernel
  obtain ⟨u,hu,hiu,hju⟩ := others i j hi hj hij
  have hB : StageB v t A B C D i j := ⟨hi,hj,hij,hp,ha,hb,hA,hB',hC,hD⟩
  obtain ⟨r,hr,hmax,hA',hB''⟩ := unmatched_best_large hn hB hu hiu hju noSol
  rcases hr with rfl | rfl
  · have split : ∀ s : Fin 4, trim 1 (v u) (![A,B,D,C] s) ≤ trim 1 (v u) C := by
      intro s
      fin_cases s
      · exact hmax 0
      · exact hmax 1
      · exact hmax 3
      · exact hmax 2
    have hs : Supports 1 (v u) ![A,B,D,C] 3 :=
      best_support 1 (v u) _ 3 (hn u) split
    refine ⟨D,C,j,u,⟨hj,hu,hju,swap_last_partition hp,ha,hb,?_,?_,?_,hs⟩,split,hA',hB''⟩
    · exact supports_four.mpr ⟨hA 0,hA 1,hA 3,hA 2⟩
    · exact supports_four.mpr ⟨hB' 0,hB' 1,hB' 3,hB' 2⟩
    · exact supports_four.mpr ⟨hD 0,hD 1,hD 3,hD 2⟩
  · have hs : Supports 1 (v u) ![A,B,C,D] 3 :=
      best_support 1 (v u) _ 3 (hn u) hmax
    exact ⟨C,D,i,u,⟨hi,hu,hiu,hp,ha,hb,hA,hB',hC,hs⟩,hmax,hA',hB''⟩

def CloseStageStar : Prop :=
  ∀ m : Nat, 10 < m → ∀ v : Fin 4 → Fin m → ℝ,
    (∀ i g, 0 < v i g) → (∀ i, Function.Injective (value (v i))) →
    ∀ t A B C D i j, maximal_bound v t → StageStar v t A B C D i j →
      ∃ P : Fin m → Fin 4, IsEFkX 2 v P

theorem exact_stage_star : EF2XExistence ↔ CloseStageStar := by
  constructor
  · intro h m _ v hp _ _ _ _ _ _ _ _ _ _
    exact h 4 m (by decide) (by decide) v (fun i g => (hp i g).le)
  · intro close
    apply exact_stage_B.mpr
    intro m hm v vp vi t A B C D i j ht hs
    by_cases h : ∃ P : Fin m → Fin 4, IsEFkX 2 v P
    · exact h
    · obtain ⟨C',D',i',j',s⟩ := orient_star (fun i g => (vp i g).le) hs h
      exact close m hm v vp vi t A B C' D' i' j' ht s

end Construction
end


-- StageNormalize
section
namespace Construction

open Finset

variable {m : Nat}

theorem normalize_star {v : Fin 4 → Fin m → ℝ} (pos : ∀ i g, 0 < v i g)
    {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (h : StageStar v t A B C D i j) :
    ∃ C' D', C' ∪ D' = C ∪ D ∧ PartitionOn ![A,B,C',D'] univ ∧
      Supports 1 (v i) ![A,B,C',D'] 2 ∧ Supports 1 (v j) ![A,B,C',D'] 3 ∧
      (∀ r : Fin 4, trim 1 (v j) (![A,B,C',D'] r) ≤ trim 1 (v j) D') ∧
      value (v j) A < trim 1 (v j) D' ∧ value (v j) B < trim 1 (v j) D' ∧
      (∀ c ∈ C', ∀ d ∈ D',
        (v i c < v i d → v j c < v j d) ∧ (v j d < v j c → v i d < v i c)) ∧
      (trim 1 (v i) C ≤ trim 1 (v i) C') ∧
      C'.card = C.card ∧
      trim 1 (v 0) C' ≤ t ∧
      (value (v i) A < trim 1 (v i) C' → trim 1 (v 0) D' ≤ t) := by
  have hn (i g) : 0 ≤ v i g := (pos i g).le
  obtain ⟨⟨hi0,hj0,_,hp,hA,hB,_,_,hi,hj⟩,hBest,hA',hB'⟩ := h
  obtain ⟨C',D',hU,hPart,hCard,hiC,hjD,hK,hNorm⟩ := normalized_supports hn hp i j hi hj
  have hjA : value (v j) A < trim 1 (v j) D' := hA'.trans_le (hK 1).2.2.1
  have hjB : value (v j) B < trim 1 (v j) D' := hB'.trans_le (hK 1).2.2.1
  have hjC : trim 1 (v j) C' ≤ trim 1 (v j) D' :=
    (hK 1).2.2.2.trans ((hBest 2).trans (hK 1).2.2.1)
  have hBest' (r : Fin 4) : trim 1 (v j) (![A,B,C',D'] r) ≤ trim 1 (v j) D' := by
    fin_cases r
    · exact (trim_le_full (hn j) _).trans hjA.le
    · exact (trim_le_full (hn j) _).trans hjB.le
    · exact hjC
    · exact le_rfl
  have hD : D'.Nonempty := by
    by_contra! hE
    rw [trim_small (by simp [hE])] at hjA
    exact not_lt_of_ge (value_nonneg (hn j) _) hjA
  have hjC' : trim 2 (v j) C' ≤ value (v j) D' :=
    (trim_delete_antitone (by decide : 1 ≤ 2)).trans (hjD 2)
  have hC' := first_transfer hn (pos 0) ht hPart.2.2 hj0 hA hB hD hjA.le (hjD 1) hjC'
  refine ⟨C',D',hU,hPart,hiC,hjD,hBest',hjA,hjB,normalized_order hNorm,
    (hK 1).1,hCard,hC',?_⟩
  · intro hs
    have hC : C'.Nonempty := by
      by_contra! hE
      rw [trim_small (by simp [hE])] at hs
      exact not_lt_of_ge (value_nonneg (hn i) _) hs
    have hiD' : trim 2 (v i) D' ≤ value (v i) C' :=
      (trim_delete_antitone (by decide : 1 ≤ 2)).trans (hiC 3)
    exact first_transfer hn (pos 0) ht (swap_last_partition hPart).2.2 hi0 hA hB hC
      hs.le (hiC 1) hiD'

end Construction
end

end D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo
