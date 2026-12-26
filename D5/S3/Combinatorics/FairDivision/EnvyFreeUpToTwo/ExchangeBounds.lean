/- GID: D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/ExchangeBounds
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/ExchangeBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Controlled exchanges exclude support failures with a small cheapest good. -/

import D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo.Reductions

/-!
# Envy-free allocation after deleting any two goods

Ashuri, Gkatzelis and Sgouritsa, arXiv:2412.00254v2, Theorem 3.1
and Section 4. The additive extremal argument follows AlyciaBHZ's
Lean4Human 9CBB discussion (CC BY 4.0):
https://github.com/lean4human/L4H-20261222-082522-9CBB-EnvyFreeUpToAnyTwoGoodsForAtMostFourAgents/issues/2#issuecomment-7944571671
The Lean formalization and proof decomposition were developed for 9CBB.
-/

namespace D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo

-- StageChoice
section
namespace Construction

open Finset

variable {m : Nat}

theorem reject_two_under {v : Fin 4 → Fin m → ℝ} {A B C D : Finset (Fin m)} (i : Fin 4)
    (hA : ¬Supports 2 (v i) ![A,B,C,D] 0) (hB : ¬Supports 2 (v i) ![A,B,C,D] 1)
    (hn : ∀ g, 0 ≤ v i g) :
    value (v i) A < max (trim 2 (v i) C) (trim 2 (v i) D) ∧
      value (v i) B < max (trim 2 (v i) C) (trim 2 (v i) D) := by
  let a := value (v i) A
  let b := value (v i) B
  let c := trim 2 (v i) C
  let d := trim 2 (v i) D
  by_cases h : a ≤ b
  · have h' : b < max c d := by
      by_contra! hno
      exact hB (supports_four.mpr ⟨(trim_le_full hn A).trans h, trim_le_full hn B,
        (le_max_left c d).trans hno,(le_max_right c d).trans hno⟩)
    exact ⟨h.trans_lt h',h'⟩
  · have h' : a < max c d := by
      by_contra! hno
      exact hA (supports_four.mpr ⟨trim_le_full hn A,(trim_le_full hn B).trans (le_of_not_ge h),
        (le_max_left c d).trans hno,(le_max_right c d).trans hno⟩)
    exact ⟨h',(le_of_not_ge h).trans_lt h'⟩

theorem separate_without_normalization {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    (pos : ∀ g, 0 < v 0 g) {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} (hd : QuadDisjoint A B C D)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hinj : Function.Injective (value (v i)))
    (hA : value (v 0) A = t) (hB : t < value (v 0) B)
    (hIA : value (v i) A < trim 2 (v i) C) (hIB : value (v i) B < trim 2 (v i) C)
    (hIC : trim 2 (v i) D ≤ trim 2 (v i) C)
    (hJA : value (v j) A < trim 2 (v j) D) (hJB : value (v j) B < trim 2 (v j) D)
    (hJD : trim 2 (v j) C ≤ trim 2 (v j) D) : False := by
  obtain ⟨U,V,hU,hUV,_,_,_,hk,hNorm⟩ :=
    normalized_pair (v i) (v j) C D (hd 2 3 (by decide))
  have hAU : Disjoint A (U ∪ V) := by
    rw [hU]
    exact disjoint_union_right.mpr ⟨hd 0 2 (by decide),hd 0 3 (by decide)⟩
  have hBU : Disjoint B (U ∪ V) := by
    rw [hU]
    exact disjoint_union_right.mpr ⟨hd 1 2 (by decide),hd 1 3 (by decide)⟩
  have hdis := quad_disjoint (hd 0 1 (by decide)) (disjoint_union_right.mp hAU).1
    (disjoint_union_right.mp hAU).2 (disjoint_union_right.mp hBU).1
    (disjoint_union_right.mp hBU).2 hUV
  have h1 := (hk 2).1
  have h2 := (hk 2).2.2.1
  exact two_separate_best_impossible hn pos ht hdis hi hj hij hinj hA hB
    (hIA.trans_le h1) (hIB.trans_le h1) ((hk 2).2.1.trans (hIC.trans h1))
    (hJA.trans_le h2) (hJB.trans_le h2) ((hk 2).2.2.2.trans (hJD.trans h2))
    (fun c hc d hd => (normalized_order hNorm c hc d hd).1)

private theorem two_best_align {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    (pos : ∀ g, 0 < v 0 g) (inj : ∀ i, Function.Injective (value (v i)))
    {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (hB : StageB v t A B C D i j)
    (hiA : ¬Supports 2 (v i) ![A,B,C,D] 0) (hiB : ¬Supports 2 (v i) ![A,B,C,D] 1)
    (hjA : ¬Supports 2 (v j) ![A,B,C,D] 0) (hjB : ¬Supports 2 (v j) ![A,B,C,D] 1) :
    (trim 2 (v i) D ≤ trim 2 (v i) C ∧ trim 2 (v j) D ≤ trim 2 (v j) C) ∨
      (trim 2 (v i) C ≤ trim 2 (v i) D ∧ trim 2 (v j) C ≤ trim 2 (v j) D) := by
  obtain ⟨hi0,hj0,hij,hp,hA,hB,_,_,_,_⟩ := hB
  have boundI := reject_two_under i hiA hiB (hn i)
  have boundJ := reject_two_under j hjA hjB (hn j)
  rcases le_total (trim 2 (v i) D) (trim 2 (v i) C) with hi | hi
  · rcases le_total (trim 2 (v j) D) (trim 2 (v j) C) with hj | hj
    · exact Or.inl ⟨hi,hj⟩
    · rw [max_eq_left hi] at boundI
      rw [max_eq_right hj] at boundJ
      exact False.elim (separate_without_normalization hn pos ht hp.2.2 hi0 hj0 hij (inj i)
        hA hB boundI.1 boundI.2 hi boundJ.1 boundJ.2 hj)
  · rcases le_total (trim 2 (v j) C) (trim 2 (v j) D) with hj | hj
    · exact Or.inr ⟨hi,hj⟩
    · rw [max_eq_right hi] at boundI
      rw [max_eq_left hj] at boundJ
      exact False.elim (separate_without_normalization hn pos ht hp.2.2
        hj0 hi0 hij.symm (inj j) hA hB boundJ.1 boundJ.2 hj boundI.1 boundI.2 hi)

end Construction
end


-- StageUnique
section
namespace Construction

open Finset
variable {m : Nat}

private theorem rejects_except_third {v : Fin 4 → Fin m → ℝ} (i : Fin 4)
    {A B C D : Finset (Fin m)}
    (hn : ∀ g, 0 ≤ v i g)
    (hA : ¬Supports 2 (v i) ![A,B,C,D] 0) (hB : ¬Supports 2 (v i) ![A,B,C,D] 1)
    (hD : ¬Supports 2 (v i) ![A,B,C,D] 3) :
    value (v i) A < trim 2 (v i) C ∧ value (v i) B < trim 2 (v i) C ∧
      value (v i) D < trim 2 (v i) C := by
  have hh := reject_two_under i hA hB hn
  have hc : trim 2 (v i) D ≤ trim 2 (v i) C := by
    by_contra! he
    rw [max_eq_right he.le] at hh
    exact hD (supports_four.mpr ⟨
      (trim_le_full hn _).trans (hh.1.le.trans (trim_le_full hn _)),
      (trim_le_full hn _).trans (hh.2.le.trans (trim_le_full hn _)),
      he.le.trans (trim_le_full hn _),trim_le_full hn _⟩)
  rw [max_eq_left hc] at hh
  refine ⟨hh.1,hh.2,?_⟩
  by_contra! he
  exact hD (supports_four.mpr ⟨(trim_le_full hn _).trans (hh.1.le.trans he),
    (trim_le_full hn _).trans (hh.2.le.trans he),he,trim_le_full hn _⟩)

private theorem one_support_cannot_be_unique {v : Fin 4 → Fin m → ℝ}
    (hn : ∀ i g, 0 ≤ v i g) (pos : ∀ g, 0 < v 0 g)
    {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j)
    (hp : QuadDisjoint A B C D)
    (ha : value (v 0) A = t) (hb : t < value (v 0) B)
    (hjA : value (v j) A ≤ trim 1 (v j) D) (hjB : trim 1 (v j) B ≤ value (v j) D)
    (hjC : trim 2 (v j) C ≤ value (v j) D)
    (hIA : ¬Supports 2 (v i) ![A,B,C,D] 0) (hIB : ¬Supports 2 (v i) ![A,B,C,D] 1)
    (hID : ¬Supports 2 (v i) ![A,B,C,D] 3)
    (hDne : D.Nonempty)
    (hNorm : ∀ c ∈ C, ∀ d ∈ D, v j d < v j c → v i d < v i c) : False := by
  obtain ⟨hAi,hBi,hDi⟩ := rejects_except_third i (hn i) hIA hIB hID
  have hCsz : 2 < C.card := by
    by_contra! hlo
    rw [trim_small hlo] at hAi
    exact not_lt_of_ge (value_nonneg (hn i) _) hAi
  obtain ⟨g,hg,hgMin⟩ := exists_min_image C (v i) (card_pos.mp (by omega))
  obtain ⟨h,hh,hEq⟩ := min_item (v j) (hn j) hDne
  have hAB : Disjoint A B := hp 0 1 (by decide)
  have hAC : Disjoint A C := hp 0 2 (by decide)
  have hAD : Disjoint A D := hp 0 3 (by decide)
  have hBC : Disjoint B C := hp 1 2 (by decide)
  have hBD : Disjoint B D := hp 1 3 (by decide)
  have hCD : Disjoint C D := hp 2 3 (by decide)
  have hgA : g ∉ A := fun he => disjoint_left.mp hAC he hg
  have hhA : h ∉ A := fun he => disjoint_left.mp hAD he hh
  have hgB : g ∉ B := fun he => disjoint_left.mp hBC he hg
  have hhB : h ∉ B := fun he => disjoint_left.mp hBD he hh
  have hgD : g ∉ D := fun he => disjoint_left.mp hCD hg he
  have hhC : h ∉ C := fun he => disjoint_left.mp hCD he hh
  have hgh : g ≠ h := fun e => hgD (e ▸ hh)
  have hCi :
      trim 2 (v i) C + v i g ≤ value (v i) (C.erase g) :=
    least_item_double_bound (hn i) hg hgMin (by omega)
  have check (x y : Fin m) (hxy : (x = g ∧ y = h) ∨ (x = h ∧ y = g))
      (hord : v j x ≤ v j y) (hInc : v j h ≤ v j y) (hxi : v i x ≤ v i g) : False := by
    have hxA : x ∉ A := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
    have hxB : x ∉ B := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
    have hyA : y ∉ A := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
    have hyB : y ∉ B := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
    have hxC : x ∉ C.erase g := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [hhC]
    have hxD : x ∉ D.erase h := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [hgD]
    have hyC : y ∉ C.erase g := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [hhC]
    have hyD : y ∉ D.erase h := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [hgD]
    have hdif : x ≠ y := by
      rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hgh
      · exact hgh.symm
    let P := insert x A
    let Q := C.erase g
    let R := insert y (D.erase h)
    have hdis : QuadDisjoint P B Q R := by
      apply quad_disjoint
      · exact disjoint_insert_left.mpr ⟨hxB,hAB⟩
      · exact disjoint_insert_left.mpr ⟨hxC,hAC.mono_right (erase_subset _ _)⟩
      · exact disjoint_insert_left.mpr ⟨by simp [R,hdif,hxD],
          disjoint_insert_right.mpr ⟨hyA,hAD.mono_right (erase_subset _ _)⟩⟩
      · exact hBC.mono_right (erase_subset _ _)
      · exact disjoint_insert_right.mpr ⟨hyB,hBD.mono_right (erase_subset _ _)⟩
      · exact disjoint_insert_right.mpr ⟨hyC,hCD.mono (erase_subset _ _) (erase_subset _ _)⟩
    have hPi : value (v i) P = v i x + value (v i) A := sum_insert hxA
    have hPj : value (v j) P = v j x + value (v j) A := sum_insert hxA
    have hP0 : value (v 0) P = v 0 x + value (v 0) A := sum_insert hxA
    have hRj : value (v j) R = v j y + trim 1 (v j) D := by
      have he : value (v j) R = v j y + value (v j) (D.erase h) := sum_insert hyD
      rw [he,hEq]
    have hDr : value (v j) (D.erase h) + v j h = value (v j) D :=
      sum_erase_add D (v j) hh
    have hRge : value (v j) D ≤ value (v j) R := by linarith
    have hRi : value (v i) R ≤ value (v i) D + v i g := by
      have hRi' : value (v i) R = v i y + value (v i) (D.erase h) := sum_insert hyD
      have hsum := sum_erase_add D (v i) hh
      change value (v i) (D.erase h) + v i h = value (v i) D at hsum
      rcases hxy with ⟨_,he⟩ | ⟨_,he⟩
      · rw [he] at hRi'
        linarith [hn i g]
      · rw [he] at hRi'
        linarith [hn i h]
    have hPiQ : value (v i) P ≤ value (v i) Q := by dsimp [Q]; linarith
    have hBiQ : value (v i) B ≤ value (v i) Q := by dsimp [Q]; linarith [hn i g]
    have hRiQ : value (v i) R ≤ value (v i) Q := by dsimp [Q]; linarith
    have hPjR : value (v j) P ≤ value (v j) R := by linarith
    have hsI : Supports 1 (v i) ![P,B,Q,R] 2 :=
      supports_four.mpr ⟨(trim_le_full (hn i) _).trans hPiQ,
        (trim_le_full (hn i) _).trans hBiQ,trim_le_full (hn i) _,
        (trim_le_full (hn i) _).trans hRiQ⟩
    have hsJ : Supports 1 (v j) ![P,B,Q,R] 3 :=
      supports_four.mpr ⟨(trim_le_full (hn j) _).trans hPjR,hjB.trans hRge,
        (trim_erase_le hg).trans (hjC.trans hRge),trim_le_full (hn j) _⟩
    exact forbid_four_two ht hdis hi0 hj0 hij hsI hsJ (by linarith [pos x]) hb
  by_cases he : v j g ≤ v j h
  · exact check g h (Or.inl ⟨rfl,rfl⟩) he le_rfl le_rfl
  · have hlt := lt_of_not_ge he
    exact check h g (Or.inr ⟨rfl,rfl⟩) hlt.le hlt.le (hNorm g hg h hh hlt).le

end Construction
end


-- StageHigh
section
namespace Construction

open Finset

variable {m : Nat}

private theorem high_support_choices {v : Fin 4 → Fin m → ℝ} (pos : ∀ i g, 0 < v i g)
    (inj : ∀ i, Function.Injective (value (v i)))
    {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (hs : StageStar v t A B C D i j)
    (hiA : value (v i) A < trim 1 (v i) C)
    (hNorm : ∀ c ∈ C, ∀ d ∈ D,
      (v i c < v i d → v j c < v j d) ∧ (v j d < v j c → v i d < v i c))
    (noSol : ¬ ∃ P : Fin m → Fin 4, IsEFkX 2 v P) :
    (value (v i) A < max (trim 2 (v i) C) (trim 2 (v i) D) ∧
      value (v i) B < max (trim 2 (v i) C) (trim 2 (v i) D)) ∧
    (value (v j) A < max (trim 2 (v j) C) (trim 2 (v j) D) ∧
      value (v j) B < max (trim 2 (v j) C) (trim 2 (v j) D)) ∧
    ((trim 2 (v i) D ≤ trim 2 (v i) C ∧ trim 2 (v j) D ≤ trim 2 (v j) C) ∨
     (trim 2 (v i) C ≤ trim 2 (v i) D ∧ trim 2 (v j) C ≤ trim 2 (v j) D)) := by
  classical
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  obtain ⟨hstage, _, hjA, _⟩ := hs
  obtain ⟨hi0,hj0,hij,hp,hA,hB,ha,hb,hi,hj⟩ := hstage
  have hstage : StageB v t A B C D i j := ⟨hi0,hj0,hij,hp,hA,hB,ha,hb,hi,hj⟩
  have hCne : C.Nonempty := by
    by_contra! h
    rw [trim_small (by simp [h])] at hiA
    exact (not_lt_of_ge (value_nonneg (hn i) _)) hiA
  have hDne : D.Nonempty := by
    by_contra! h
    rw [trim_small (by simp [h])] at hjA
    exact (not_lt_of_ge (value_nonneg (hn j) _)) hjA
  have hIoke : ∃ r : Fin 4, r ≠ 2 ∧ Supports 2 (v i) ![A,B,C,D] r := by
    by_contra! h
    exact one_support_cannot_be_unique hn (pos 0) ht hi0 hj0 hij hp.2.2 hA hB
      hjA.le (hj 1) ((trim_delete_antitone (by decide : 1 ≤ 2)).trans (hj 2))
      (h 0 (by decide)) (h 1 (by decide)) (h 3 (by decide)) hDne
      (fun c hc d hd => (hNorm c hc d hd).2)
  have hJoke : ∃ r : Fin 4, r ≠ 3 ∧ Supports 2 (v j) ![A,B,C,D] r := by
    by_contra! h
    have hN (c : Fin m) (hc : c ∈ D) (d : Fin m) (hd : d ∈ C)
        (he : v i d < v i c) : v j d < v j c := (hNorm d hd c hc).1 he
    have hnA : ¬ Supports 2 (v j) ![A,B,D,C] 0 := by
      intro h'
      apply h 0 (by decide)
      exact supports_four.mpr ⟨h' 0,h' 1,h' 3,h' 2⟩
    have hnB : ¬ Supports 2 (v j) ![A,B,D,C] 1 := by
      intro h'
      apply h 1 (by decide)
      exact supports_four.mpr ⟨h' 0,h' 1,h' 3,h' 2⟩
    have hnC : ¬ Supports 2 (v j) ![A,B,D,C] 3 := by
      intro h'
      apply h 2 (by decide)
      exact supports_four.mpr ⟨h' 0,h' 1,h' 3,h' 2⟩
    exact one_support_cannot_be_unique hn (pos 0) ht hj0 hi0 hij.symm
      (swap_last_partition hp).2.2 hA hB
      hiA.le (hi 1) ((trim_delete_antitone (by decide : 1 ≤ 2)).trans (hi 3))
      hnA hnB hnC hCne hN
  have two (a : Fin 4) (s : Fin 4) (hOwn : Supports 2 (v a) ![A,B,C,D] s)
      (hOther : ∃ r : Fin 4, r ≠ s ∧ Supports 2 (v a) ![A,B,C,D] r) :
      2 ≤ (univ.filter (fun r => Supports 2 (v a) ![A,B,C,D] r)).card := by
    obtain ⟨r,hr,hrS⟩ := hOther
    have hSub : ({r,s} : Finset (Fin 4)) ⊆
        univ.filter (fun r => Supports 2 (v a) ![A,B,C,D] r) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _,hrS⟩
      · exact mem_filter.mpr ⟨mem_univ _,hOwn⟩
    simpa [hr] using card_le_card hSub
  have rejects : ¬ (Supports 2 (v i) ![A,B,C,D] 0 ∨ Supports 2 (v i) ![A,B,C,D] 1 ∨
      Supports 2 (v j) ![A,B,C,D] 0 ∨ Supports 2 (v j) ![A,B,C,D] 1) :=
    fun h => noSol (stageB_match hn hstage (two i 2 (support_weaken hi) hIoke)
      (two j 3 (support_weaken hj) hJoke) h)
  have hi0' h := rejects (Or.inl h)
  have hi1' h := rejects (Or.inr (Or.inl h))
  have hj0' h := rejects (Or.inr (Or.inr (Or.inl h)))
  have hj1' h := rejects (Or.inr (Or.inr (Or.inr h)))
  exact ⟨reject_two_under i hi0' hi1' (hn i), reject_two_under j hj0' hj1' (hn j),
    two_best_align hn (pos 0) inj ht hstage hi0' hi1' hj0' hj1'⟩

end Construction
end


-- StageSplit
section
namespace Construction

open Finset

variable {m : Nat}

private theorem selected_from_two {v : Fin 4 → Fin m → ℝ} {i j : Fin 4}
    {C D : Finset (Fin m)} {g h : Fin m} (hg : g ∈ C) (hh : h ∈ D)
    (ord : ∀ c ∈ C, ∀ d ∈ D, v i c < v i d → v j c < v j d) :
    ∃ x, (x = g ∨ x = h) ∧ v i x ≤ v i g ∧ v j x ≤ v j h := by
  by_cases hlt : v i g < v i h
  · exact ⟨g,Or.inl rfl,le_rfl,(ord g hg h hh hlt).le⟩
  · exact ⟨h,Or.inr rfl,le_of_not_gt hlt,le_rfl⟩

private theorem erase_pair_disjoint {A B C D : Finset (Fin m)} (hd : QuadDisjoint A B C D)
    {g h x : Fin m} (hg : g ∈ C) (hh : h ∈ D) (hx : x = g ∨ x = h) :
    x ∉ A ∧ QuadDisjoint (insert x A) B (C.erase g) (D.erase h) := by
  have hAB := hd 0 1 (by decide)
  have hAC : Disjoint A C := hd 0 2 (by decide)
  have hAD : Disjoint A D := hd 0 3 (by decide)
  have hBC : Disjoint B C := hd 1 2 (by decide)
  have hBD : Disjoint B D := hd 1 3 (by decide)
  have hCD : Disjoint C D := hd 2 3 (by decide)
  have hxA : x ∉ A := by
    rcases hx with rfl | rfl
    · exact fun hm => disjoint_left.mp hAC hm hg
    · exact fun hm => disjoint_left.mp hAD hm hh
  have hxB : x ∉ B := by
    rcases hx with rfl | rfl
    · exact fun hm => disjoint_left.mp hBC hm hg
    · exact fun hm => disjoint_left.mp hBD hm hh
  have hxC : x ∉ C.erase g := by
    rcases hx with rfl | rfl
    · exact notMem_erase _ _
    · exact fun hm => disjoint_left.mp hCD (erase_subset _ _ hm) hh
  have hxD : x ∉ D.erase h := by
    rcases hx with rfl | rfl
    · exact fun hm => disjoint_left.mp hCD hg (erase_subset _ _ hm)
    · exact notMem_erase _ _
  exact ⟨hxA,quad_disjoint (disjoint_insert_left.mpr ⟨hxB,hAB⟩)
    (disjoint_insert_left.mpr ⟨hxC,hAC.mono_right (erase_subset _ _)⟩)
    (disjoint_insert_left.mpr ⟨hxD,hAD.mono_right (erase_subset _ _)⟩)
    (hBC.mono_right (erase_subset _ _)) (hBD.mono_right (erase_subset _ _))
    (hCD.mono (erase_subset _ _) (erase_subset _ _))⟩

theorem trim_one_erase_value {u : Fin m → ℝ} (hn : ∀ g, 0 ≤ u g)
    {S : Finset (Fin m)} {h : Fin m} (hh : h ∈ S) (hmin : ∀ g ∈ S, u h ≤ u g) :
    trim 1 u S = value u (S.erase h) := by
  rw [← trim_erase_min (k := 0) hh hmin]
  exact le_antisymm (trim_le_full hn _) (value_le_trim Subset.rfl (by simp))

private theorem common_third_large_gap {v : Fin 4 → Fin m → ℝ} (hn : ∀ r g, 0 ≤ v r g)
    (pos : ∀ g, 0 < v 0 g) {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (hd : QuadDisjoint A B C D)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hA : value (v 0) A = t) (hB : t < value (v 0) B)
    (hiA : value (v i) A < trim 2 (v i) C)
    (hiB : value (v i) B < trim 2 (v i) C)
    (hiD : trim 2 (v i) D ≤ trim 2 (v i) C)
    (hjC : trim 1 (v j) C ≤ trim 1 (v j) D)
    (ord : ∀ c ∈ C, ∀ d ∈ D, v i c < v i d → v j c < v j d)
    {h : Fin m} (hh : h ∈ D) (hhmin : ∀ d ∈ D, v j h ≤ v j d)
    (hjA : value (v j) A + v j h ≤ trim 1 (v j) D)
    (hjB : value (v j) B ≤ trim 1 (v j) D) : False := by
  have hCsz : 2 < C.card := by
    by_contra! hle
    rw [trim_small hle] at hiA
    exact not_lt_of_ge (value_nonneg (hn i) _) hiA
  obtain ⟨g,hg,hgmin⟩ := exists_min_image C (v i) (card_pos.mp (by omega))
  obtain ⟨x,hx,hxi,hxj⟩ := selected_from_two hg hh ord
  obtain ⟨hxA,hdis⟩ := erase_pair_disjoint hd hg hh hx
  have hiValue := least_item_double_bound (hn i) hg hgmin (by omega)
  have hjValue := trim_one_erase_value (hn j) hh hhmin
  have hiInsert : value (v i) (insert x A) = v i x + value (v i) A := sum_insert hxA
  have hjInsert : value (v j) (insert x A) = v j x + value (v j) A := sum_insert hxA
  have h0Insert : value (v 0) (insert x A) = v 0 x + value (v 0) A := sum_insert hxA
  have hiNew : Supports 1 (v i) ![insert x A,B,C.erase g,D.erase h] 2 := by
    apply supports_four.mpr
    change trim 1 (v i) (insert x A) ≤ value (v i) (C.erase g) ∧
      trim 1 (v i) B ≤ value (v i) (C.erase g) ∧
      trim 1 (v i) (C.erase g) ≤ value (v i) (C.erase g) ∧
      trim 1 (v i) (D.erase h) ≤ value (v i) (C.erase g)
    exact ⟨(trim_le_full (hn i) _).trans (by linarith),
      (trim_le_full (hn i) _).trans (by linarith [hn i g]),trim_le_full (hn i) _,
      (trim_erase_le hh).trans (hiD.trans (by linarith [hn i g]))⟩
  have hjNew : Supports 1 (v j) ![insert x A,B,C.erase g,D.erase h] 3 := by
    apply supports_four.mpr
    change trim 1 (v j) (insert x A) ≤ value (v j) (D.erase h) ∧
      trim 1 (v j) B ≤ value (v j) (D.erase h) ∧
      trim 1 (v j) (C.erase g) ≤ value (v j) (D.erase h) ∧
      trim 1 (v j) (D.erase h) ≤ value (v j) (D.erase h)
    exact ⟨(trim_le_full (hn j) _).trans (by linarith),
      (trim_le_full (hn j) _).trans (hjB.trans_eq hjValue),
      (trim_mono (erase_subset g C)).trans (hjC.trans_eq hjValue),trim_le_full (hn j) _⟩
  exact forbid_four_two ht hdis hi hj hij hiNew hjNew (by linarith [pos x]) hB

end Construction
end


-- StageCross
section
namespace Construction

open Finset

variable {m : Nat}

theorem trim_erase_value_le {u : Fin m → ℝ} {S : Finset (Fin m)} {g : Fin m}
    (hg : g ∈ S) : value u (S.erase g) ≤ trim 1 u S :=
  value_le_trim (erase_subset _ _) (card_erase_of_mem hg).le

private theorem forbid_crossed_supports {v : Fin 4 → Fin m → ℝ} (hn : ∀ r g, 0 ≤ v r g)
    {t : ℝ} (ht : maximal_bound v t) {A B U V : Finset (Fin m)}
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hd : QuadDisjoint A B U V) (hA : t < value (v 0) A) (hB : t < value (v 0) B)
    (hiA : value (v i) A ≤ value (v i) V) (hiB : value (v i) B ≤ value (v i) V)
    (hjA : value (v j) A ≤ value (v j) U) (hjB : value (v j) B ≤ value (v j) U)
    (hjV : trim 1 (v j) V ≤ value (v j) U)
    (hsum : max (value (v j) A) (value (v j) B) + max (value (v j) A) (value (v j) B)
      ≤ value (v j) U + value (v j) V) : False := by
  have hAB : Disjoint A B := hd 0 1 (by decide)
  have hAU : Disjoint A U := hd 0 2 (by decide)
  have hAV : Disjoint A V := hd 0 3 (by decide)
  have hBU : Disjoint B U := hd 1 2 (by decide)
  have hBV : Disjoint B V := hd 1 3 (by decide)
  have hUV : Disjoint U V := hd 2 3 (by decide)
  by_cases hiU : trim 1 (v i) U ≤ value (v i) V
  · exact forbid_four_two ht hd hj hi hij.symm
      (supports_four.mpr ⟨(trim_le_full (hn j) _).trans hjA,
        (trim_le_full (hn j) _).trans hjB,trim_le_full (hn j) _,hjV⟩)
      (supports_four.mpr ⟨(trim_le_full (hn i) _).trans hiA,
        (trim_le_full (hn i) _).trans hiB,hiU,trim_le_full (hn i) _⟩) hA hB
  let pool := U ∪ V
  have hs : pool \ V = U := by
    ext g
    have huv : g ∈ U → g ∉ V := fun hg => disjoint_left.mp hUV hg
    simp [pool,mem_sdiff,mem_union]
    tauto
  have hiU' := (lt_of_not_ge hiU).le.trans (trim_le_full (hn i) U)
  have htj : value (v j) U + value (v j) V = value (v j) pool := split_value rfl hUV
  obtain ⟨P,Q,hPQ,hDis,hMut,hP,hQ⟩ := threshold_split pool (v i) (v j) (hn i) (hn j)
    (value (v i) V) (max (value (v j) A) (value (v j) B))
    ⟨V,subset_union_right,le_rfl,hs.symm ▸ hiU'⟩ (hsum.trans_eq htj)
  have hPsub : P ⊆ pool := hPQ ▸ subset_union_left
  have hQsub : Q ⊆ pool := hPQ ▸ subset_union_right
  have hAD : Disjoint A pool := disjoint_union_right.mpr ⟨hAU,hAV⟩
  have hBD : Disjoint B pool := disjoint_union_right.mpr ⟨hBU,hBV⟩
  have hQuad := quad_disjoint hAB (hAD.mono_right hPsub) (hAD.mono_right hQsub)
    (hBD.mono_right hPsub) (hBD.mono_right hQsub) hDis
  exact forbid_four_two ht hQuad hi hj hij
    (supports_four.mpr ⟨(trim_le_full (hn i) _).trans (hiA.trans hP),
      (trim_le_full (hn i) _).trans (hiB.trans hP),trim_le_full (hn i) _,hMut.1⟩)
    (supports_four.mpr ⟨(trim_le_full (hn j) _).trans ((le_max_left _ _).trans hQ),
      (trim_le_full (hn j) _).trans ((le_max_right _ _).trans hQ),
      hMut.2,trim_le_full (hn j) _⟩) hA hB

private theorem common_third_small_gap {v : Fin 4 → Fin m → ℝ} (hn : ∀ r g, 0 ≤ v r g)
    (pos : ∀ g, 0 < v 0 g) {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (hd : QuadDisjoint A B C D)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hA : value (v 0) A = t) (hB : t < value (v 0) B)
    (hiA : value (v i) A < trim 1 (v i) D) (hiB : value (v i) B < trim 1 (v i) D)
    (hjA : value (v j) A < trim 2 (v j) C) (hjB : value (v j) B < trim 2 (v j) C)
    (hjC : trim 1 (v j) C ≤ trim 1 (v j) D)
    {h : Fin m} (hh : h ∈ D) (hhmin : ∀ d ∈ D, v j h ≤ v j d)
    (gap : trim 1 (v j) D < max (value (v j) A) (value (v j) B) + v j h) : False := by
  have hAB : Disjoint A B := hd 0 1 (by decide)
  have hAC : Disjoint A C := hd 0 2 (by decide)
  have hAD : Disjoint A D := hd 0 3 (by decide)
  have hBC : Disjoint B C := hd 1 2 (by decide)
  have hBD : Disjoint B D := hd 1 3 (by decide)
  have hCD : Disjoint C D := hd 2 3 (by decide)
  have hCsz : 2 < C.card := by
    by_contra! hsmall
    rw [trim_small hsmall] at hjA
    exact (not_lt_of_ge (value_nonneg (hn j) _)) hjA
  obtain ⟨a,ha,hamin⟩ := exists_min_image C (v j) (card_pos.mp (by omega))
  have haSize := card_erase_of_mem ha
  obtain ⟨b,hb,hbmin⟩ :=
    exists_min_image (C.erase a) (v j) (card_pos.mp (by omega))
  obtain ⟨k,hk,hkmin⟩ := exists_min_image D (v i) ⟨h,hh⟩
  let W := (C.erase a).erase b
  have hWC : W ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
  have hWa : a ∉ W := fun hmem => (mem_erase.mp (erase_subset _ _ hmem)).1 rfl
  have hWb : b ∉ W := notMem_erase _ _
  have hbc : b ∈ C := erase_subset _ _ hb
  have hba : b ≠ a := (mem_erase.mp hb).1
  have hWval : trim 2 (v j) C = value (v j) W := by
    rw [← trim_erase_min (k := 1) ha hamin]
    exact trim_one_erase_value (hn j) hb hbmin
  have hCtrim : trim 1 (v j) C = value (v j) W + v j b := by
    rw [trim_one_erase_value (hn j) ha hamin]
    exact (sum_erase_add (C.erase a) (v j) hb).symm
  have hDtrim : trim 1 (v j) D = value (v j) (D.erase h) :=
    trim_one_erase_value (hn j) hh hhmin
  have hDtotal : value (v j) (D.erase h) + v j h = value (v j) D :=
    sum_erase_add D (v j) hh
  have hJmax : max (value (v j) A) (value (v j) B) < value (v j) W := by
    rw [← hWval]
    exact max_lt hjA hjB
  have hbh : v j b < v j h := by linarith
  obtain ⟨x,y,hxy,hOrd⟩ : ∃ x y, ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧ v i x ≤ v i y := by
    rcases le_total (v i a) (v i b) with h' | h'
    · exact ⟨a,b,Or.inl ⟨rfl,rfl⟩,h'⟩
    · exact ⟨b,a,Or.inr ⟨rfl,rfl⟩,h'⟩
  have hxC : x ∈ C := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
  have hyC : y ∈ C := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
  have hxW : x ∉ W := by rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
  have hyW : y ∉ W := by rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
  have hne : x ≠ y := by
    rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hba.symm
    · exact hba
  have hxj : v j x ≤ v j b := by
    rcases hxy with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hamin b hbc
    · rfl
  have hyj : v j y ≤ v j b := by
    rcases hxy with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · rfl
    · exact hamin b hbc
  have hxA : x ∉ A := fun hx => disjoint_left.mp hAC hx hxC
  have hxB : x ∉ B := fun hx => disjoint_left.mp hBC hx hxC
  have hxD : x ∉ D := disjoint_left.mp hCD hxC
  have hyA : y ∉ A := fun hy => disjoint_left.mp hAC hy hyC
  have hyB : y ∉ B := fun hy => disjoint_left.mp hBC hy hyC
  have hyD : y ∉ D := disjoint_left.mp hCD hyC
  have hkA : k ∉ A := fun hm => disjoint_left.mp hAD hm hk
  have hkB : k ∉ B := fun hm => disjoint_left.mp hBD hm hk
  have hkC : k ∉ C := fun hm => disjoint_left.mp hCD hm hk
  have hxk : x ≠ k := fun he => hxD (he.symm ▸ hk)
  have hky : k ≠ y := fun he => hyD (he ▸ hk)
  let P := insert x A
  let U := insert k W
  let V := insert y (D.erase k)
  have hquad : QuadDisjoint P B U V := by
    apply quad_disjoint
    · exact disjoint_insert_left.mpr ⟨hxB,hAB⟩
    · exact disjoint_insert_left.mpr ⟨by simp [U,hxk,hxW],
        disjoint_insert_right.mpr ⟨hkA,hAC.mono_right hWC⟩⟩
    · exact disjoint_insert_left.mpr ⟨by simp [V,hne,hxD],
        disjoint_insert_right.mpr ⟨hyA,hAD.mono_right (erase_subset _ _)⟩⟩
    · exact disjoint_insert_right.mpr ⟨hkB,hBC.mono_right hWC⟩
    · exact disjoint_insert_right.mpr ⟨hyB,hBD.mono_right (erase_subset _ _)⟩
    · exact disjoint_insert_left.mpr ⟨by simp [V,hky],
        disjoint_insert_right.mpr ⟨hyW,hCD.mono hWC (erase_subset _ _)⟩⟩
  have hp (r : Fin 4) : value (v r) P = v r x + value (v r) A := sum_insert hxA
  have hu : value (v j) U = v j k + value (v j) W := sum_insert (fun hm => hkC (hWC hm))
  have hv (r : Fin 4) : value (v r) V = v r y + value (v r) (D.erase k) :=
    sum_insert (fun hm => hyD (erase_subset _ _ hm))
  have hiVal := trim_one_erase_value (hn i) hk hkmin
  have hVmin : ∀ d ∈ V, v j y ≤ v j d := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · exact le_rfl
    · exact (hyj.trans hbh.le).trans (hhmin _ (erase_subset _ _ hd))
  have hVtrim : trim 1 (v j) V = value (v j) (D.erase k) := by
    rw [trim_one_erase_value (hn j) (mem_insert_self _ _) hVmin]
    simp [hyD]
  have hVbound := trim_erase_value_le (u := v j) hk
  have hkminj := hhmin k hk
  have hjSumK : value (v j) (D.erase k) + v j k = value (v j) D :=
    sum_erase_add D (v j) hk
  have hmaxP : max (value (v j) P) (value (v j) B) ≤
      max (value (v j) A) (value (v j) B) + v j x := by
    rw [hp]
    apply max_le
    · linarith [le_max_left (value (v j) A) (value (v j) B)]
    · linarith [le_max_right (value (v j) A) (value (v j) B),hn j x]
  refine forbid_crossed_supports hn ht hi hj hij hquad (by linarith [hp 0,pos x]) hB
    (by linarith [hp i,hv i]) (by linarith [hv i,hn i y]) ?_ ?_ ?_ ?_
  · linarith [hp j,le_max_left (value (v j) A) (value (v j) B)]
  · linarith [hn j k,le_max_right (value (v j) A) (value (v j) B)]
  · linarith
  · linarith [hv j,hn j y]

end Construction
end


-- StageOrient
section
namespace Construction

open Finset
variable {m : Nat}

def OrderedAcross (v : Fin 4 → Fin m → ℝ) (C D : Finset (Fin m)) (i j : Fin 4) : Prop :=
  ∀ c ∈ C, ∀ d ∈ D,
    (v i c < v i d → v j c < v j d) ∧ (v j d < v j c → v i d < v i c)

def CommonLast (v : Fin 4 → Fin m → ℝ) (C D : Finset (Fin m)) (i j : Fin 4) : Prop :=
  trim 2 (v i) C ≤ trim 2 (v i) D ∧ trim 2 (v j) C ≤ trim 2 (v j) D

theorem swap_stageB {v : Fin 4 → Fin m → ℝ} {t : ℝ} {A B C D : Finset (Fin m)}
    {i j : Fin 4} (h : StageB v t A B C D i j) : StageB v t A B D C j i := by
  obtain ⟨hi,hj,hij,hp,ha,hb,h0A,h0B,hI,hJ⟩ := h
  exact ⟨hj,hi,hij.symm,swap_last_partition hp,ha,hb,
    supports_four.mpr ⟨h0A 0,h0A 1,h0A 3,h0A 2⟩,
    supports_four.mpr ⟨h0B 0,h0B 1,h0B 3,h0B 2⟩,
    supports_four.mpr ⟨hJ 0,hJ 1,hJ 3,hJ 2⟩,
    supports_four.mpr ⟨hI 0,hI 1,hI 3,hI 2⟩⟩

theorem high_support_oriented {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    (inj : ∀ r, Function.Injective (value (v r)))
    {t : ℝ} (ht : maximal_bound v t) {A B C D : Finset (Fin m)} {i j : Fin 4}
    (hs : StageStar v t A B C D i j) (hiA : value (v i) A < trim 1 (v i) C)
    (ord : OrderedAcross v C D i j) (noSol : ¬ ∃ P : Fin m → Fin 4, IsEFkX 2 v P) :
    ∃ C' D' i' j',
      StageStar v t A B C' D' i' j' ∧ OrderedAcross v C' D' i' j' ∧
      value (v i') A < trim 1 (v i') C' ∧ CommonLast v C' D' i' j' ∧
      value (v i') A < trim 2 (v i') D' ∧ value (v i') B < trim 2 (v i') D' ∧
      value (v j') A < trim 2 (v j') D' ∧ value (v j') B < trim 2 (v j') D' := by
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  obtain ⟨bI,bJ,hTogether⟩ := high_support_choices pos inj ht hs hiA ord noSol
  rcases hTogether with ⟨hiQ,hjQ⟩ | ⟨hiQ,hjQ⟩
  · rw [max_eq_left hiQ] at bI
    rw [max_eq_left hjQ] at bJ
    obtain ⟨hstage,hjBest,hjA,_⟩ := hs
    have hiB := bI.2.trans_le (trim_delete_antitone (by decide : 1 ≤ 2))
    by_cases hiBest : trim 1 (v i) D ≤ trim 1 (v i) C
    · have hBest (r : Fin 4) : trim 1 (v i) (![A,B,D,C] r) ≤ trim 1 (v i) C := by
        fin_cases r
        · exact (trim_le_full (hn i) A).trans hiA.le
        · exact (trim_le_full (hn i) B).trans hiB.le
        · exact hiBest
        · exact le_rfl
      have hOrd : OrderedAcross v D C j i :=
        fun d hd c hc => ⟨(ord c hc d hd).2,(ord c hc d hd).1⟩
      exact ⟨D,C,j,i,⟨swap_stageB hstage,hBest,hiA,hiB⟩,hOrd,hjA,⟨hjQ,hiQ⟩,
        bJ.1,bJ.2,bI.1,bI.2⟩
    · obtain ⟨hi0,hj0,hij,hp,hA,hB,_,_,_,_⟩ := hstage
      have hDne : D.Nonempty := by
        by_contra! h
        rw [trim_small (by simp [h])] at hjA
        exact not_lt_of_ge (value_nonneg (hn j) _) hjA
      obtain ⟨h,hh,hhmin⟩ := exists_min_image D (v j) hDne
      by_cases hgap : max (value (v j) A) (value (v j) B) + v j h ≤ trim 1 (v j) D
      · exact False.elim (common_third_large_gap hn (pos 0) ht hp.2.2 hi0 hj0 hij hA hB
          bI.1 bI.2 hiQ (hjBest 2) (fun c hc d hd => (ord c hc d hd).1)
          hh hhmin (by linarith [le_max_left (value (v j) A) (value (v j) B)])
          (by linarith [le_max_right (value (v j) A) (value (v j) B),hn j h]))
      · have hID := (lt_of_not_ge hiBest).le
        exact False.elim (common_third_small_gap hn (pos 0) ht hp.2.2 hi0 hj0 hij hA hB
          (hiA.trans_le hID) (hiB.trans_le hID) bJ.1 bJ.2 (hjBest 2) hh hhmin
          (lt_of_not_ge hgap))
  · rw [max_eq_right hiQ] at bI
    rw [max_eq_right hjQ] at bJ
    exact ⟨C,D,i,j,hs,ord,hiA,⟨hiQ,hjQ⟩,bI.1,bI.2,bJ.1,bJ.2⟩

end Construction
end


-- StageLastMoves
section
namespace Construction

open Finset

variable {m : Nat}

structure LastStage (v : Fin 4 → Fin m → ℝ) (t : ℝ) (A B C D : Finset (Fin m))
    (i j : Fin 4) : Prop where
  stage : StageStar v t A B C D i j
  order : OrderedAcross v C D i j
  common : CommonLast v C D i j
  iA : value (v i) A < trim 2 (v i) D
  iB : value (v i) B < trim 2 (v i) D
  jA : value (v j) A < trim 2 (v j) D
  jB : value (v j) B < trim 2 (v j) D

theorem quad_repartition_after_pick {A B C D U V : Finset (Fin m)}
    (hd : QuadDisjoint A B C D) {x : Fin m} (hx : x ∈ C ∪ D)
    (hU : U ⊆ (C ∪ D).erase x) (hV : V ⊆ (C ∪ D).erase x) (hUV : Disjoint U V) :
    x ∉ A ∧ QuadDisjoint (insert x A) B U V := by
  have hAB : Disjoint A B := hd 0 1 (by decide)
  have hAPool : Disjoint A (C ∪ D) :=
    disjoint_union_right.mpr ⟨hd 0 2 (by decide),hd 0 3 (by decide)⟩
  have hBPool : Disjoint B (C ∪ D) :=
    disjoint_union_right.mpr ⟨hd 1 2 (by decide),hd 1 3 (by decide)⟩
  have hxA : x ∉ A := fun he => disjoint_left.mp hAPool he hx
  have hxB : x ∉ B := fun he => disjoint_left.mp hBPool he hx
  have hU' := hU.trans (erase_subset _ _)
  have hV' := hV.trans (erase_subset _ _)
  have hxU : x ∉ U := fun he => (mem_erase.mp (hU he)).1 rfl
  have hxV : x ∉ V := fun he => (mem_erase.mp (hV he)).1 rfl
  exact ⟨hxA,quad_disjoint (disjoint_insert_left.mpr ⟨hxB,hAB⟩)
    (disjoint_insert_left.mpr ⟨hxU,hAPool.mono_right hU'⟩)
    (disjoint_insert_left.mpr ⟨hxV,hAPool.mono_right hV'⟩)
    (hBPool.mono_right hU') (hBPool.mono_right hV') hUV⟩

private theorem quad_move_into_third {A B C D : Finset (Fin m)} (hd : QuadDisjoint A B C D)
    {g h : Fin m} (hg : g ∈ C) (hh : h ∈ D) :
    g ∉ A ∧ QuadDisjoint (insert g A) B (swapPiece C h g) (D.erase h) := by
  have hCD : Disjoint C D := hd 2 3 (by decide)
  have hgD : g ∉ D := disjoint_left.mp hCD hg
  have hne : h ≠ g := fun e => hgD (e ▸ hh)
  have hU : swapPiece C h g ⊆ (C ∪ D).erase g := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_erase.mpr ⟨hne,mem_union_right _ hh⟩
    · exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_union_left _ (erase_subset _ _ hx)⟩
  have hV : D.erase h ⊆ (C ∪ D).erase g := by
    intro x hx
    have hxD := erase_subset _ _ hx
    exact mem_erase.mpr ⟨fun e => hgD (e ▸ hxD),mem_union_right _ hxD⟩
  have hUV : Disjoint (swapPiece C h g) (D.erase h) :=
    disjoint_insert_left.mpr ⟨notMem_erase _ _,
      hCD.mono (erase_subset _ _) (erase_subset _ _)⟩
  exact quad_repartition_after_pick hd (mem_union_left _ hg) hU hV hUV

theorem last_stage_margin {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (st : LastStage v t A B C D i j)
    {h : Fin m} (hh : h ∈ D) (hmin : ∀ d ∈ D, v j h ≤ v j d) :
    value (v i) C < value (v i) A + v i h := by
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  obtain ⟨⟨⟨hi,hj,hij,hp,ha,hb,_,_,hI,_⟩,hJBest,_,_⟩,_,_,_,_,hjA,hjB⟩ := st
  have hDsize : 2 < D.card := by
    by_contra! hsmall
    rw [trim_small hsmall] at hjA
    exact not_lt_of_ge (value_nonneg (hn j) _) hjA
  have hDjV := least_item_double_bound (hn j) hh hmin (by omega)
  have hDjTrim := trim_one_erase_value (hn j) hh hmin
  have hCD : Disjoint C D := hp.2.2 2 3 (by decide)
  have hU : C ⊆ (C ∪ D).erase h := by
    intro c hc
    exact mem_erase.mpr ⟨fun e => disjoint_left.mp hCD hc (e.symm ▸ hh),
      mem_union_left _ hc⟩
  have hV : D.erase h ⊆ (C ∪ D).erase h := erase_subset_erase _ subset_union_right
  obtain ⟨hhA,hdis⟩ := quad_repartition_after_pick hp.2.2 (mem_union_right C hh) hU hV
    (hCD.mono_right (erase_subset _ _))
  have hv (r : Fin 4) : value (v r) (insert h A) = v r h + value (v r) A := sum_insert hhA
  by_contra! hiLarge
  have hiS : Supports 1 (v i) ![insert h A,B,C,D.erase h] 2 :=
    supports_four.mpr ⟨(trim_le_full (hn i) _).trans (by rw [hv,add_comm]; exact hiLarge),
      hI 1,hI 2,(trim_mono (erase_subset _ _)).trans (hI 3)⟩
  have hjS : Supports 1 (v j) ![insert h A,B,C,D.erase h] 3 := by
    apply supports_four.mpr
    change trim 1 (v j) (insert h A) ≤ value (v j) (D.erase h) ∧
      trim 1 (v j) B ≤ value (v j) (D.erase h) ∧
      trim 1 (v j) C ≤ value (v j) (D.erase h) ∧
      trim 1 (v j) (D.erase h) ≤ value (v j) (D.erase h)
    exact ⟨(trim_le_full (hn j) _).trans (by linarith [hv j]),
      (trim_le_full (hn j) _).trans (by linarith [hn j h]),
      (hJBest 2).trans_eq hDjTrim,trim_le_full (hn j) _⟩
  exact forbid_four_two ht hdis hi hj hij hiS hjS (by linarith [hv 0,pos 0 h]) hb

theorem last_stage_replacement_rises {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (st : LastStage v t A B C D i j)
    {g h : Fin m} (hg : g ∈ C) (hh : h ∈ D) (hmin : ∀ d ∈ D, v j h ≤ v j d)
    (hiRoom : value (v i) A + v i g ≤ value (v i) C) :
    trim 1 (v j) D < trim 1 (v j) (swapPiece C h g) := by
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  have hiGrow : v i g < v i h := by linarith [last_stage_margin pos ht st hh hmin]
  have hjGrow := (st.order g hg h hh).1 hiGrow
  obtain ⟨⟨⟨hi,hj,hij,hp,ha,hb,_,_,hI,_⟩,_,_,_⟩,_,_,_,_,hjA,hjB⟩ := st
  have hDsize : 2 < D.card := by
    by_contra! hsmall
    rw [trim_small hsmall] at hjA
    exact not_lt_of_ge (value_nonneg (hn j) _) hjA
  have hDjV := least_item_double_bound (hn j) hh hmin (by omega)
  have hDjTrim := trim_one_erase_value (hn j) hh hmin
  have hhC : h ∉ C := fun he => disjoint_left.mp (hp.2.2 2 3 (by decide)) he hh
  obtain ⟨hgA,hdis⟩ := quad_move_into_third hp.2.2 hg hh
  let W := swapPiece C h g
  have hWi := value_swap (u := v i) hg hhC
  have hGain : value (v i) C ≤ value (v i) W := by change value (v i) C ≤ value (v i) (swapPiece C h g); linarith
  have hv (r : Fin 4) : value (v r) (insert g A) = v r g + value (v r) A := sum_insert hgA
  by_contra! hbad
  have hiS : Supports 1 (v i) ![insert g A,B,W,D.erase h] 2 :=
    supports_four.mpr ⟨(trim_le_full (hn i) _).trans (by rw [hv,add_comm]; exact hiRoom.trans hGain),
      (hI 1).trans hGain,trim_le_full (hn i) _,
      ((trim_mono (erase_subset _ _)).trans (hI 3)).trans hGain⟩
  have hjS : Supports 1 (v j) ![insert g A,B,W,D.erase h] 3 := by
    apply supports_four.mpr
    change trim 1 (v j) (insert g A) ≤ value (v j) (D.erase h) ∧
      trim 1 (v j) B ≤ value (v j) (D.erase h) ∧
      trim 1 (v j) W ≤ value (v j) (D.erase h) ∧
      trim 1 (v j) (D.erase h) ≤ value (v j) (D.erase h)
    exact ⟨(trim_le_full (hn j) _).trans (by linarith [hv j]),
      (trim_le_full (hn j) _).trans (by linarith [hn j h]),
      hbad.trans_eq hDjTrim,trim_le_full (hn j) _⟩
  exact forbid_four_two ht hdis hi hj hij hiS hjS (by linarith [hv 0,pos 0 g]) hb

end Construction
end


-- StageLastSmall
section
namespace Construction

open Finset

variable {m : Nat}

theorem trim_one_eq_two_add_second {u : Fin m → ℝ} (hn : ∀ g, 0 ≤ u g)
    {D : Finset (Fin m)} {k K : Fin m}
    (hk : k ∈ D) (hkmin : ∀ d ∈ D, u k ≤ u d)
    (hK : K ∈ D.erase k) (hKmin : ∀ d ∈ D.erase k, u K ≤ u d) :
    trim 1 u D = trim 2 u D + u K := by
  rw [← trim_erase_min (k := 1) hk hkmin,trim_one_erase_value hn hk hkmin,
    trim_one_erase_value hn hK hKmin]
  exact (sum_erase_add (D.erase k) u hK).symm

theorem last_stage_small_minimum {v : Fin 4 → Fin m → ℝ} (pos : ∀ r g, 0 < v r g)
    {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (st : LastStage v t A B C D i j)
    {g h k K : Fin m} (hg : g ∈ C) (hgmin : ∀ c ∈ C, v i g ≤ v i c)
    (hh : h ∈ D) (hhmin : ∀ d ∈ D, v j h ≤ v j d)
    (hk : k ∈ D) (hkmin : ∀ d ∈ D, v i k ≤ v i d)
    (hK : K ∈ D.erase k) (hKmin : ∀ d ∈ D.erase k, v i K ≤ v i d)
    (hiRoom : value (v i) A + v i g ≤ value (v i) C) (hsmall : v i g ≤ v i K) :
    False := by
  have hn (r g) : 0 ≤ v r g := (pos r g).le
  have hRise := last_stage_replacement_rises pos ht st hg hh hhmin hiRoom
  have hgHi : v i g < v i h := by linarith [last_stage_margin pos ht st hh hhmin]
  have hgHj := (st.order g hg h hh).1 hgHi
  obtain ⟨⟨⟨hi,hj,hij,hp,ha,hb,_,_,_,_⟩,hjBest,_,_⟩,_,⟨hiQ,_⟩,hiA,hiB,hjA,hjB⟩ := st
  have hhC : h ∉ C := fun he => disjoint_left.mp (hp.2.2 2 3 (by decide)) he hh
  have hkC : k ∉ C := fun he => disjoint_left.mp (hp.2.2 2 3 (by decide)) he hk
  have hItrim := trim_one_eq_two_add_second (hn i) hk hkmin hK hKmin
  have hIC := trim_one_erase_value (hn i) hg hgmin
  have hDsize : 2 < D.card := by
    by_contra! h
    rw [trim_small h] at hjA
    exact not_lt_of_ge (value_nonneg (hn j) _) hjA
  have hjVal := least_item_double_bound (hn j) hh hhmin (by omega)
  by_cases hiBest : trim 1 (v i) C ≤ trim 1 (v i) D
  · obtain ⟨hgA,hdis⟩ := quad_move_into_third hp.2.2 hg hk
    have hA (r : Fin 4) : value (v r) (insert g A) = v r g + value (v r) A :=
      sum_insert hgA
    have hJ' : trim 1 (v j) D < value (v j) (swapPiece C k g) := by
      have h1 := value_swap (u := v j) hg hhC
      have h2 := value_swap (u := v j) hg hkC
      have h3 := hRise.trans_le (trim_le_full (hn j) (swapPiece C h g))
      linarith [hhmin k hk]
    have hK' : v i k ≤ v i K := hkmin K (erase_subset _ _ hK)
    have hIswap : trim 1 (v i) (swapPiece C k g) ≤ trim 1 (v i) D := by
      change trim 1 (v i) (insert k (C.erase g)) ≤ trim 1 (v i) D
      have hBound := trim_insert_le (u := v i) (k := 0) (S := C.erase g) (fun h => hkC (erase_subset _ _ h))
      refine hBound.trans (max_le ?_ ?_)
      · exact (trim_le_full (hn i) _).trans (hIC.symm.trans_le hiBest)
      · have hc := trim_erase_le (u := v i) (k := 1) hg
        linarith
    have hJ : Supports 1 (v j) ![insert g A,B,swapPiece C k g,D.erase k] 2 := by
      have htJ := trim_one_erase_value (hn j) hh hhmin
      have hRoom : value (v j) (insert g A) ≤ value (v j) (swapPiece C k g) := by
        linarith [hA j]
      exact supports_four.mpr ⟨(trim_le_full (hn j) _).trans hRoom,
        (trim_le_full (hn j) _).trans (by change value (v j) B ≤ value (v j) (swapPiece C k g); linarith [hn j h]),
        trim_le_full (hn j) _,
        (trim_le_full (hn j) _).trans ((trim_erase_value_le hk).trans hJ'.le)⟩
    have hI : Supports 1 (v i) ![insert g A,B,swapPiece C k g,D.erase k] 3 := by
      have htI := trim_one_erase_value (hn i) hk hkmin
      have hRoom : value (v i) (insert g A) ≤ value (v i) (D.erase k) := by linarith [hA i]
      have hRoomB : value (v i) B ≤ value (v i) (D.erase k) := by linarith [hn i K]
      exact supports_four.mpr ⟨(trim_le_full (hn i) _).trans hRoom,
        (trim_le_full (hn i) _).trans hRoomB,hIswap.trans_eq htI,trim_le_full (hn i) _⟩
    exact forbid_four_two ht hdis hj hi hij.symm hJ hI (by linarith [hA 0,pos 0 g]) hb
  · obtain ⟨hgA,hdis⟩ := erase_pair_disjoint hp.2.2 hg hh (Or.inl rfl)
    have hA (r : Fin 4) : value (v r) (insert g A) = v r g + value (v r) A :=
      sum_insert hgA
    have hIlarge := lt_of_not_ge hiBest
    have hI : Supports 1 (v i) ![insert g A,B,C.erase g,D.erase h] 2 := by
      have hRoom : value (v i) (insert g A) ≤ value (v i) (C.erase g) := by linarith [hA i]
      have hRoomB : value (v i) B ≤ value (v i) (C.erase g) := by linarith [hn i K]
      exact supports_four.mpr ⟨(trim_le_full (hn i) _).trans hRoom,
        (trim_le_full (hn i) _).trans hRoomB,trim_le_full (hn i) _,
        (trim_mono (erase_subset _ _)).trans (hIlarge.le.trans_eq hIC)⟩
    have hJ : Supports 1 (v j) ![insert g A,B,C.erase g,D.erase h] 3 := by
      have htJ := trim_one_erase_value (hn j) hh hhmin
      have hRoom : value (v j) (insert g A) ≤ value (v j) (D.erase h) := by linarith [hA j]
      have hRoomB : value (v j) B ≤ value (v j) (D.erase h) := by linarith [hn j h]
      exact supports_four.mpr ⟨(trim_le_full (hn j) _).trans hRoom,
        (trim_le_full (hn j) _).trans hRoomB,
        (trim_mono (erase_subset _ _)).trans ((hjBest 2).trans_eq htJ),trim_le_full (hn j) _⟩
    exact forbid_four_two ht hdis hi hj hij hI hJ (by linarith [hA 0,pos 0 g]) hb

end Construction
end

end D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo
