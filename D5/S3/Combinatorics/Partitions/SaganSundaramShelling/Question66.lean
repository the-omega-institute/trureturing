/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramShelling/Question66
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/SaganSundaramShelling/Question66
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The remainder-one ordered partition poset is pure shellable for every positive modulus. -/
import D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneOrdering
import D5.S3.Combinatorics.Poset.ProperOrderComplexShelling

noncomputable section

namespace Rossi.RemainderOne

open RecursiveAtomShelling AtomOrdering

local instance (α : Type*) : DecidableEq α := Classical.decEq α

/-- The order complex on the source after removing its bottom and any genuine greatest element. -/
def question66Complex (d n : ℕ) : PreAbstractSimplicialComplex (PaperPoset d n) :=
  chainComplex {v | ⊥ < v ∧ ¬ IsTop v}

/-- Facet cardinality, including zero for the complex consisting of the empty face. -/
def question66Rank (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => k/d + if k+1 ≡ 1 [MOD d] then 0 else 1

private theorem question66Complex_genuine {d k : ℕ} (h : k+1 ≡ 1 [MOD d]) :
    let _ := genuineBoundedOrder h
    question66Complex d (k+1) = properOrderComplex (PaperPoset d (k+1)) := by
  let _ := genuineBoundedOrder h
  change question66Complex d (k+1) = properOrderComplex (PaperPoset d (k+1))
  rw [properOrderComplex_eq_chainComplex]
  unfold question66Complex
  congr 1
  ext v
  change (⊥ < v ∧ ¬ IsTop v) ↔ (⊥ < v ∧ v < ⊤)
  have htop : IsTop v ↔ v = ⊤ := by
    constructor
    · intro h
      exact le_top.antisymm (h ⊤)
    · rintro rfl
      exact fun _ => le_top
  rw [htop, (show v < (⊤ : PaperPoset d (k+1)) ↔ v ≠ ⊤ from
    ⟨LT.lt.ne, fun hv => lt_of_le_of_ne le_top hv⟩)]

private theorem no_paper_top {d k : ℕ} (h : ¬ k+1 ≡ 1 [MOD d])
    (v : PaperPoset d (k+1)) : ¬ IsTop v := by
  cases v using WithBot.recBotCoe with
  | bot =>
    intro htop
    exact not_le_of_gt (WithBot.bot_lt_coe (permPartition d (Equiv.refl (Fin (k+1))))) (htop _)
  | coe p =>
    intro htop
    exact no_greatest_when_not_modEq h ⟨p, fun q => WithBot.coe_le_coe.mp (htop q)⟩

private def paperIntoCompleted (d n : ℕ) : PaperPoset d n ↪o CompletedPoset d n where
  toFun := WithBot.recBotCoe ⊥ fun p => ((p : WithTop (Partition d n)) : CompletedPoset d n)
  inj' := by
    intro p q h
    cases p using WithBot.recBotCoe <;> cases q using WithBot.recBotCoe
    · rfl
    · exact (WithBot.coe_ne_bot h.symm).elim
    · exact (WithBot.coe_ne_bot h).elim
    · exact congrArg _ (WithTop.coe_injective (WithBot.coe_injective h))
  map_rel_iff' := by
    intro p q
    cases p using WithBot.recBotCoe <;> cases q using WithBot.recBotCoe
    · exact iff_of_true bot_le bot_le
    · exact iff_of_true bot_le bot_le
    · exact iff_of_false (WithBot.not_coe_le_bot _) (WithBot.not_coe_le_bot _)
    · exact WithBot.coe_le_coe.trans (WithTop.coe_le_coe.trans WithBot.coe_le_coe.symm)

private theorem paperIntoCompleted_image {d k : ℕ} (h : ¬ k+1 ≡ 1 [MOD d]) :
    paperIntoCompleted d (k+1) '' {v : PaperPoset d (k+1) | ⊥ < v ∧ ¬ IsTop v} =
      {w : CompletedPoset d (k+1) | ⊥ < w ∧ w < ⊤} := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨p, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hv.1)
    exact ⟨WithBot.bot_lt_coe _, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩
  · intro hw
    let p := completedProper.symm ⟨w, hw⟩
    refine ⟨(p : PaperPoset d (k+1)), ⟨WithBot.bot_lt_coe _, no_paper_top h _⟩, ?_⟩
    exact congrArg Subtype.val (completedProper.apply_symm_apply ⟨w, hw⟩)

private theorem question66Complex_faces_empty_of_rank_max_one {d k : ℕ}
    (hd : 0 < d) (h : k+1 ≡ 1 [MOD d]) (hk : k/d = 0) :
    (question66Complex d (k+1)).faces = ∅ := by
  let _ := genuineBoundedOrder h
  rw [question66Complex_genuine h]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro F hF
  obtain ⟨v, hv⟩ := hF.1
  obtain ⟨hbot, htop⟩ := hF.2.2 v hv
  have strict := rank_strictMono (rank := paperRank d)
    (fun {_ _} hxy => (paperRank_is_grading (d := d) (k := k) hd).2.1 hxy)
  have h₁ := strict hbot
  have h₂ := strict htop
  have ht := paperRank_genuine_top h
  change paperRank d (⊤ : PaperPoset d (k+1)) = k/d+1 at ht
  change 0 < paperRank d v at h₁
  omega

private theorem question66_zero_faces (d : ℕ) : (question66Complex d 0).faces = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro F hF
  obtain ⟨v, hv⟩ := hF.1
  exact (hF.2.2 v hv).1.ne (zero_paper_bottom v).symm

theorem question66_rank_zero_faces {d n : ℕ} (hd : 0 < d) (hr : question66Rank d n = 0) :
    (question66Complex d n).faces = ∅ := by
  cases n with
  | zero => exact question66_zero_faces d
  | succ k =>
    by_cases h : k+1 ≡ 1 [MOD d]
    · apply question66Complex_faces_empty_of_rank_max_one hd h
      simpa [question66Rank, h] using hr
    · simp [question66Rank, h] at hr

theorem question66_nonempty_shelling {d n : ℕ} (hd : 0 < d)
    (hr : 0 < question66Rank d n) :
    FacetShelling (question66Complex d n).faces (question66Rank d n) := by
  cases n with
  | zero => cases hr
  | succ k =>
    by_cases h : k+1 ≡ 1 [MOD d]
    · let _ := genuineBoundedOrder h
      have hr' : 0 < k/d := by simpa [question66Rank, h] using hr
      have hheight : paperRank d (⊥ : PaperPoset d (k+1)) + 2 ≤ paperRank d (⊤ : PaperPoset d (k+1)) := by
        rw [paperRank_genuine_top h]
        change 0+2 ≤ k/d+1
        omega
      obtain ⟨order, hrao, _⟩ := exists_rooted_cover_order (paper_lex_recursive (n := k) hd)
      have hs := properOrderComplex_shelling_of_rao
        (fun {x y} (hxy : x ⋖ y) => (paperRank_is_grading (k := k) hd).2.1 hxy)
        hheight order hrao
      rw [question66Complex_genuine h]
      have hf : question66Rank d (k+1) =
          paperRank d (⊤ : PaperPoset d (k+1)) - paperRank d (⊥ : PaperPoset d (k+1)) - 1 := by
        rw [paperRank_genuine_top h]
        change k/d + (if k+1 ≡ 1 [MOD d] then 0 else 1) = k/d+1-0-1
        rw [ite_eq_left h]
        omega
      rw [hf]
      exact hs
    · have hheight : completedRank d (⊥ : CompletedPoset d (k+1)) + 2 ≤ completedRank d (⊤ : CompletedPoset d (k+1)) := by
        change 0 + 2 ≤ k/d + 2
        exact Nat.add_le_add_right (Nat.zero_le _) _
      obtain ⟨order, hrao, _⟩ := exists_rooted_cover_order (completed_lex_recursive (n := k) hd)
      have hs := properOrderComplex_shelling_of_rao (fun {_ _} => completedRank_cover hd)
        hheight order hrao
      rw [properOrderComplex_eq_chainComplex] at hs
      have ht := chainComplex_shellable_of_image (paperIntoCompleted d (k+1))
        (paperIntoCompleted_image h) hs
      have hf : question66Rank d (k+1) =
          completedRank d (⊤ : CompletedPoset d (k+1)) -
            completedRank d (⊥ : CompletedPoset d (k+1)) - 1 := by
        change k/d + (if k+1 ≡ 1 [MOD d] then 0 else 1) = k/d+2-0-1
        rw [ite_eq_right h]
        simp
      rw [hf]
      exact ht

/-- The reduced complex has no nonempty faces exactly at rank zero. -/
theorem question66_rank_zero_faces_iff {d n : ℕ} (hd : 0 < d) :
    (question66Complex d n).faces = ∅ ↔ question66Rank d n = 0 := by
  refine ⟨fun he => ?_, question66_rank_zero_faces hd⟩
  by_contra hr
  exact no_facet_shelling_of_no_nonempty_faces he _
    (question66_nonempty_shelling hd (Nat.pos_of_ne_zero hr))

/-- Question 6.6, with the usual empty-face convention, for every positive modulus. -/
theorem question66_pure_shellable (d n : ℕ) (hd : 0 < d) :
    PureShellableWithEmptyFace (question66Complex d n) (question66Rank d n) := by
  by_cases hr : question66Rank d n = 0
  · rw [hr]
    exact shellableWithEmptyFace_of_no_nonempty_faces ((question66_rank_zero_faces_iff hd).2 hr)
  · exact shellableWithEmptyFace_of_shellable
      (question66_nonempty_shelling hd (Nat.pos_of_ne_zero hr))

theorem question66_rank_zero_iff (d n : ℕ) :
    question66Rank d n = 0 ↔ n ≤ 1 := by
  cases n with
  | zero => simp [question66Rank]
  | succ k =>
    by_cases h : k + 1 ≡ 1 [MOD d]
    · constructor
      · intro hz
        have hdiv : k / d = 0 := by simpa [question66Rank, h] using hz
        have hmod := Nat.ModEq.add_right_cancel' 1 (show k + 1 ≡ 0 + 1 [MOD d] from h)
        have hrem : k % d = 0 := by simpa [Nat.ModEq] using hmod
        have hdecomp := Nat.mod_add_div k d
        simp [hdiv, hrem] at hdecomp
        omega
      · intro hn
        have hk : k = 0 := by omega
        simp [hk, question66Rank, Nat.ModEq]
    · constructor
      · simp [question66Rank, h]
      · intro hn
        have hk : k = 0 := by omega
        exact (h (by simpa only [hk, Nat.zero_add] using (Nat.ModEq.rfl : 1 ≡ 1 [MOD d]))).elim

/-- Shellability of the nonempty-face presentation holds exactly for ground size above one. -/
theorem question66_nonempty_shelling_iff (d n : ℕ) (hd : 0 < d) :
    FacetShelling (question66Complex d n).faces (question66Rank d n) ↔ 1 < n := by
  constructor
  · intro hs
    by_contra! hn
    exact no_facet_shelling_of_no_nonempty_faces
      (question66_rank_zero_faces hd ((question66_rank_zero_iff d n).mpr hn)) _ hs
  · intro hn
    apply question66_nonempty_shelling hd
    exact Nat.pos_of_ne_zero (fun hz => (not_le_of_gt hn) ((question66_rank_zero_iff d n).mp hz))

private theorem completeFace {α : Type*} [PartialOrder α] (s : Set α) (F : Finset α) :
    F ∈ insert ∅ (chainComplex s).faces ↔
      IsChain (· ≤ ·) (↑F : Set α) ∧ (↑F : Set α) ⊆ s := by
  by_cases e : F = ∅
  · subst F
    simp
  · simp [chainComplex, e, Finset.nonempty_iff_ne_empty, Set.subset_def]

private theorem extendShelling {α : Type*} [PartialOrder α] [DecidableEq α]
    {s : Set α} {v : α} {r : ℕ} (hv : v ∉ s)
    (compare : ∀ x ∈ s, v ≤ x ∨ x ≤ v)
    (h : PureShellableWithEmptyFace (chainComplex s) r) :
    PureShellableWithEmptyFace (chainComplex (insert v s)) (r + 1) := by
  let small := insert ∅ (chainComplex s).faces
  let big := insert ∅ (chainComplex (insert v s)).faces
  have omitV {F : Finset α} (hF : F ∈ small) : v ∉ F :=
    fun hmem => hv ((completeFace s F).mp hF |>.2 hmem)
  have add {F : Finset α} (hF : F ∈ small) : insert v F ∈ big := by
    have hs := (completeFace s F).mp hF
    apply (completeFace (insert v s) (insert v F)).mpr
    rw [Finset.coe_insert]
    exact ⟨hs.1.insert (fun x hx _ => compare x (hs.2 hx)),
      Set.insert_subset_insert hs.2⟩
  have del {G : Finset α} (hG : G ∈ big) : G.erase v ∈ small := by
    have hg := (completeFace (insert v s) G).mp hG
    apply (completeFace s (G.erase v)).mpr
    refine ⟨hg.1.mono (Finset.erase_subset _ _), ?_⟩
    intro x hx
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
    exact (Set.mem_insert_iff.mp (hg.2 hmem)).resolve_left hne
  have addDel {G : Finset α} (hG : G ∈ big) (hMax : Maximal (· ∈ big) G) :
      insert v (G.erase v) = G :=
    (hMax.2 (add (del hG)) (Finset.insert_erase_subset _ _)).antisymm
      (Finset.insert_erase_subset _ _)
  let toBig (F : {F : Finset α // Maximal (· ∈ small) F}) :
      {G : Finset α // Maximal (· ∈ big) G} :=
    ⟨insert v F.val, add F.property.1, by
      intro G hG hsub
      have hF : F.val ⊆ G.erase v := fun x hx => Finset.mem_erase.mpr
        ⟨fun he => omitV F.property.1 (he ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩
      have hBack := F.property.2 (del hG) hF
      have hV := hsub (Finset.mem_insert_self v F.val)
      rw [← Finset.insert_erase hV]
      exact Finset.insert_subset_insert v hBack⟩
  have surj : Function.Surjective toBig := by
    intro G
    have hMax : Maximal (· ∈ small) (G.val.erase v) := by
      refine ⟨del G.property.1, ?_⟩
      intro F hF hsub
      have hLarger := Finset.insert_subset_insert v hsub
      rw [addDel G.property.1 G.property] at hLarger
      have hBack := G.property.2 (add hF) hLarger
      have hErase := Finset.erase_subset_erase v hBack
      rwa [Finset.erase_insert (omitV hF)] at hErase
    exact ⟨⟨G.val.erase v, hMax⟩, Subtype.ext (addDel G.property.1 G.property)⟩
  have inj : Function.Injective toBig := by
    intro F G he
    apply Subtype.ext
    have hErase := congrArg (fun H => (Subtype.val H : Finset α).erase v) he
    change (insert v F.val).erase v = (insert v G.val).erase v at hErase
    rwa [Finset.erase_insert (omitV F.property.1), Finset.erase_insert (omitV G.property.1)] at hErase
  obtain ⟨m, facets, hm, hcard, hexchange⟩ := h
  let e := Equiv.ofBijective toBig ⟨inj, surj⟩
  have diff (F G : Finset α) (hF : v ∉ F) :
      insert v F \ insert v G = F \ G := by
    ext x
    by_cases hx : x = v
    · subst x
      simp [hF]
    · simp [hx]
  refine ⟨m, facets.trans e, hm, ?_, ?_⟩
  · intro i
    change (insert v (facets i).val).card = r + 1
    rw [Finset.card_insert_of_notMem (omitV (facets i).property.1), hcard]
  · intro i j hij
    obtain ⟨k, hkj, w, hw, hdiff⟩ := hexchange hij
    refine ⟨k, hkj, w, ?_, ?_⟩
    · change w ∈ insert v (facets j).val \ insert v (facets i).val
      rwa [diff _ _ (omitV (facets j).property.1)]
    · change insert v (facets j).val \ insert v (facets k).val = {w}
      rwa [diff _ _ (omitV (facets j).property.1)]

open scoped Classical in
private theorem fullOrderComplex (d n : ℕ) (hd : 0 < d) :
    PureShellableWithEmptyFace (chainComplex (Set.univ : Set (PaperPoset d n)))
      (question66Rank d n + 1 + if ∃ v : PaperPoset d n, IsTop v ∧ v ≠ ⊥ then 1 else 0) := by
  classical
  let s : Set (PaperPoset d n) := { v | ⊥ < v ∧ ¬ IsTop v }
  have hs : PureShellableWithEmptyFace (chainComplex s) (question66Rank d n) :=
    question66_pure_shellable d n hd
  by_cases h : ∃ v : PaperPoset d n, IsTop v ∧ v ≠ ⊥
  · have hex := h
    obtain ⟨v, htop, hne⟩ := hex
    have hv : v ∉ s := fun hv => hv.2 htop
    have htopCone := extendShelling hv (fun x _ => Or.inr (htop x)) hs
    have hbot : (⊥ : PaperPoset d n) ∉ insert v s := by
      intro hb
      rcases Set.mem_insert_iff.mp hb with he | hb
      · exact hne he.symm
      · exact (lt_irrefl _ hb.1)
    have hbCone := extendShelling hbot (fun x _ => Or.inl (bot_le (a := x))) htopCone
    have huniv : insert (⊥ : PaperPoset d n) (insert v s) = Set.univ := by
      ext x
      refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
      by_cases hb : x = ⊥
      · exact Set.mem_insert_iff.mpr (Or.inl hb)
      by_cases ht : x = v
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl ht))
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        ⟨bot_lt_iff_ne_bot.mpr hb, fun hx => ht (le_antisymm (htop x) (hx v))⟩)
    simpa only [ite_eq_left h, huniv] using hbCone
  · have hbot : (⊥ : PaperPoset d n) ∉ s := fun hb => lt_irrefl _ hb.1
    have hbCone := extendShelling hbot (fun x _ => Or.inl (bot_le (a := x))) hs
    have huniv : insert (⊥ : PaperPoset d n) s = Set.univ := by
      ext x
      refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
      by_cases hb : x = ⊥
      · exact Set.mem_insert_iff.mpr (Or.inl hb)
      exact Set.mem_insert_of_mem _ ⟨bot_lt_iff_ne_bot.mpr hb, fun ht => h ⟨x, ht, hb⟩⟩
    simpa only [ite_eq_right h, Nat.add_zero, huniv] using hbCone

private theorem fullZero (d : ℕ) (hd : 0 < d) :
    PureShellableWithEmptyFace (chainComplex (Set.univ : Set (PaperPoset d 0))) 1 := by
  classical
  have h : ¬ ∃ v : PaperPoset d 0, IsTop v ∧ v ≠ ⊥ :=
    fun ⟨v, _, hne⟩ => hne (zero_paper_bottom v)
  simpa only [ite_eq_right h, question66Rank, Nat.add_zero, Nat.zero_add] using
    fullOrderComplex d 0 hd

private theorem properTopExists (d k : ℕ) :
    (∃ v : PaperPoset d (k + 1), IsTop v ∧ v ≠ ⊥) ↔ k + 1 ≡ 1 [MOD d] := by
  constructor
  · rintro ⟨v, hv, hne⟩
    by_contra h
    obtain ⟨p, rfl⟩ := WithBot.ne_bot_iff_exists.mp hne
    exact no_greatest_when_not_modEq h ⟨p, fun q => WithBot.coe_le_coe.mp (hv ↑q)⟩
  · intro h
    let p := genuineTop (Nat.zero_lt_succ k) h
    refine ⟨↑p, ?_, WithBot.coe_ne_bot⟩
    intro v
    cases v using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe q => exact WithBot.coe_le_coe.mpr (le_genuineTop q _ _)

private theorem fullSucc (d k : ℕ) (hd : 0 < d) :
    PureShellableWithEmptyFace (chainComplex (Set.univ : Set (PaperPoset d (k + 1))))
      (k / d + 2) := by
  have h := fullOrderComplex d (k + 1) hd
  rw [properTopExists] at h
  by_cases hm : k + 1 ≡ 1 [MOD d] <;> simpa [question66Rank, hm, Nat.add_assoc] using h

/-- The full native order complex, with bottom and any genuine top restored by coning.
For positive ground size `k + 1` every facet has `k / d + 2` vertices.
For ground size zero the fresh bottom is the only vertex. -/
theorem question66_full_pure_shellable (d n : ℕ) (hd : 0 < d) :
    PureShellableWithEmptyFace (chainComplex (Set.univ : Set (PaperPoset d n)))
      (match n with | 0 => 1 | k+1 => k / d + 2) := by
  cases n with
  | zero => exact fullZero d hd
  | succ k => exact fullSucc d k hd

end Rossi.RemainderOne
