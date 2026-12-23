/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1212Moves
   mirror-E: none(waiver:evidence - not - specified - by - formal - manifest)
   anchors: []
   utility: none
   digest: A first occupied gap or a single split determines each primitive 1212-avoider. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.Song1212Minimum

/-!
# The gap and split moves for primitive 1212-avoiders

A reduced word without a flat gives a gap move. Otherwise the only flat is
at the first occupied gap, and collapsing its right copy gives a split move.
-/

public section

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1212

/-- A gap move chooses the first gap and distinct later gaps with weak bounds.
The increasing gap list records the selected gaps exactly once. -/
@[expose] def GapMove (p s : ℕ) (a : Fin s) (d : ℕ → ℕ) :=
  {m : Mask p s // StrictMono (gaps m) ∧
    ∀ b : Fin s, a < b → d (gaps m b).val ≤ (gaps m a).val}

/-- A split move marks the letter to duplicate and chooses later gaps with strict
bounds. A gap after the two copies has old index one less than its doubled index. -/
@[expose] def SplitMove (p s : ℕ) (a : Fin s) (d : ℕ → ℕ) :=
  Σ t : Fin p, {m : Mask (p + 1) s // StrictMono (gaps m) ∧
    (gaps m a).val = t.val + 1 ∧ ∀ b : Fin s, a < b →
      t.val + 1 ≤ (gaps m b).val - 1 ∧ d ((gaps m b).val - 1) < t.val + 1}

private theorem duplicate_flat {p k : ℕ} (w : Fin p → Fin k) (t : Fin p) :
    (w ∘ duplicateIndex t) t.castSucc = (w ∘ duplicateIndex t) t.succ := by
  apply congrArg w
  apply Fin.ext
  simp [duplicateIndex]

private theorem flat_cover {p : ℕ} (t : Fin p) : t.castSucc ⋖ t.succ :=
  (Fin.covBy_iff.trans Nat.covBy_iff_add_one_eq).2 rfl

private theorem atOrAfterStart {s : ℕ} (a b : Fin s) (ha : a.val = 0) :
    a = b ∨ a < b := by
  exact eq_or_lt_of_le (show a.val ≤ b.val by omega : a ≤ b)

/-- Apply an ordinary move using only the initial profile. -/
noncomputable def gapTransition {p s : ℕ} {a : Fin s} {d : ℕ → ℕ}
    (m : GapMove p s a d) : ℕ → ℕ :=
  insertProfile m.val d

/-- Apply a split move using only the initial profile. -/
noncomputable def splitTransition {p s : ℕ} {a : Fin s} {d : ℕ → ℕ}
    (m : SplitMove p s a d) : ℕ → ℕ :=
  insertProfile m.2.val (duplicateProfile d (m.1.val + 1))

/-- Build the reduced data for a gap move. -/
noncomputable def gapReduced {p s k : ℕ} (a : Fin s) (ha : a.val = 0)
    (w : Augmented p k) (m : GapMove p s a (profile w.val.val)) : Reduced p s k a :=
  ⟨(m.val, w.val), w.prop.1, m.prop.1, fun b =>
    (atOrAfterStart a b ha).elim (fun h => h ▸ profile_le_gap _ _) (m.prop.2 b),
    fun _ _ h he => (w.prop.2 h he).elim⟩

/-- Build the reduced data for a split move. -/
noncomputable def splitReduced {p s k : ℕ} (a : Fin s) (ha : a.val = 0)
    (w : Augmented p k) (m : SplitMove p s a (profile w.val.val)) : Reduced (p + 1) s k a := by
  let v := w.val.val ∘ duplicateIndex m.1
  refine ⟨(m.2.val, ⟨v, w.val.prop.comp (duplicateIndex_surj m.1)⟩),
    (avoids_comp_iff _ _ (duplicateIndex_mono m.1) (duplicateIndex_surj m.1)).2 w.prop.1,
    m.2.prop.1, ?_, ?_⟩
  · intro b
    rcases atOrAfterStart a b ha with h | h
    · subst b
      exact profile_le_gap _ _
    · obtain ⟨hgap, hbound⟩ := m.2.prop.2.2 b h
      have he : (gaps m.2.val b).val - 1 + 1 = (gaps m.2.val b).val := by omega
      rw [m.2.prop.2.1, ← he]
      exact (duplicate_eligible _ _ hgap).2 hbound
  · intro i j h hEq
    rw [m.2.prop.2.1]
    exact (no_other_flat_iff w.val.val m.1).2 w.prop.2 i j h hEq

private theorem flatFree_of_reduced_zero {s k : ℕ} {a : Fin s} (x : Reduced 0 s k a) :
    NoFlats x.val.2.val := fun {i} => Fin.elim0 i

private def decodeGap {p s k : ℕ} {a : Fin s}
    (x : Reduced p s k a) (h : NoFlats x.val.2.val) :
    Σ w : Augmented p k, GapMove p s a (profile w.val.val) :=
  ⟨⟨x.val.2, x.prop.1, h⟩, ⟨x.val.1, x.prop.2.1, fun b _ => x.prop.2.2.1 b⟩⟩

private theorem decodeGap_right {p s k : ℕ} (a : Fin s) (ha : a.val = 0)
    (x : Reduced p s k a) (h : NoFlats x.val.2.val) :
    gapReduced a ha (decodeGap x h).1 (decodeGap x h).2 = x := by
  apply Subtype.ext
  rfl

private theorem decodeGap_left {p s k : ℕ} (a : Fin s) (ha : a.val = 0)
    (x : Σ w : Augmented p k, GapMove p s a (profile w.val.val)) :
    decodeGap (gapReduced a ha x.1 x.2) x.1.prop.2 = x := by
  cases x
  rfl

private theorem exists_split {p s k : ℕ} {a : Fin s} (x : Reduced (p + 1) s k a)
    (h : ¬ NoFlats x.val.2.val) :
    ∃ t : Fin p, (gaps x.val.1 a).val = t.val + 1 ∧
      x.val.2.val t.castSucc = x.val.2.val t.succ := by
  classical
  unfold NoFlats at h
  push Not at h
  obtain ⟨i, j, hij, he⟩ := h
  have hgap := x.prop.2.2.2 i j hij he
  have hadj := (Fin.covBy_iff.trans Nat.covBy_iff_add_one_eq).1 hij
  let t : Fin p := ⟨i.val, by have := j.isLt; omega⟩
  have hi : t.castSucc = i := Fin.ext rfl
  have hj : t.succ = j := Fin.ext hadj
  exact ⟨t, by rw [← hgap, ← hj]; rfl, hi ▸ hj ▸ he⟩

private noncomputable def decodeSplit {p s k : ℕ} {a : Fin s} (x : Reduced (p + 1) s k a)
    (h : ¬ NoFlats x.val.2.val) :
    Σ w : Augmented p k, SplitMove p s a (profile w.val.val) := by
  let t := (exists_split x h).choose
  have ht := (exists_split x h).choose_spec
  let v := collapseCopy x.val.2.val t
  have hv : v ∘ duplicateIndex t = x.val.2.val := duplicate_collapse _ t ht.2
  have he : (gaps x.val.1 a).val = t.val + 1 := ht.1
  refine ⟨⟨⟨v, ?_⟩, ?_, ?_⟩, ⟨t, x.val.1, x.prop.2.1, he, ?_⟩⟩
  · intro y
    obtain ⟨i, hi⟩ := x.val.2.prop y
    exact ⟨duplicateIndex t i, (congrFun hv i).trans hi⟩
  · apply (avoids_comp_iff _ _ (duplicateIndex_mono t) (duplicateIndex_surj t)).1
    exact hv.symm ▸ x.prop.1
  · apply (no_other_flat_iff v t).1
    intro i j hij hEq
    rw [← he]
    have hi := congrFun hv i
    have hj := congrFun hv j
    exact x.prop.2.2.2 i j hij (hi.symm.trans (hEq.trans hj))
  · intro b hb
    have hgt := x.prop.2.1 hb
    change (gaps x.val.1 a).val < (gaps x.val.1 b).val at hgt
    have hgap : t.val + 1 ≤ (gaps x.val.1 b).val - 1 := by omega
    refine ⟨hgap, (duplicate_eligible v t hgap).1 ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ (gaps x.val.1 b).val), hv, ← he]
    exact x.prop.2.2.1 b

private theorem decodeSplit_right {p s k : ℕ} {a : Fin s} (ha : a.val = 0)
    (x : Reduced (p + 1) s k a) (h : ¬ NoFlats x.val.2.val) :
    splitReduced a ha (decodeSplit x h).1 (decodeSplit x h).2 = x := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact duplicate_collapse _ _ (exists_split x h).choose_spec.2

private theorem not_flatFree_split {p s k : ℕ} {a : Fin s} (ha : a.val = 0)
    (w : Augmented p k) (m : SplitMove p s a (profile w.val.val)) :
    ¬ NoFlats (splitReduced a ha w m).val.2.val :=
  fun h => h (flat_cover m.1) (duplicate_flat w.val.val m.1)

private theorem splitData_ext {p s k : ℕ} {a : Fin s}
    (x y : Σ w : Augmented p k, SplitMove p s a (profile w.val.val))
    (hw : x.1 = y.1) (ht : x.2.1 = y.2.1) (hm : x.2.2.val = y.2.2.val) :
    x = y := by
  rcases x with ⟨w, t, m, h⟩
  rcases y with ⟨w', t', m', h'⟩
  dsimp only at hw ht hm
  subst w'
  subst t'
  subst m'
  rfl

private theorem decodeSplit_left {p s k : ℕ} (a : Fin s) (ha : a.val = 0)
    (x : Σ w : Augmented p k, SplitMove p s a (profile w.val.val)) :
    decodeSplit (splitReduced a ha x.1 x.2) (not_flatFree_split ha x.1 x.2) = x := by
  let y := splitReduced a ha x.1 x.2
  have h := not_flatFree_split ha x.1 x.2
  have ht := (exists_split y h).choose_spec.1
  have ht' : (gaps y.val.1 a).val = x.2.1.val + 1 := x.2.2.prop.2.1
  have hte : (exists_split y h).choose = x.2.1 := Fin.ext (by omega)
  have hw : (decodeSplit y h).1 = x.1 := by
    apply Subtype.ext
    apply Subtype.ext
    change collapseCopy (x.1.val.val ∘ duplicateIndex x.2.1) (exists_split y h).choose = x.1.val.val
    rw [hte, collapse_duplicate]
  exact splitData_ext _ _ hw hte rfl

/-- If the old chain is empty the gap case is the entire decomposition. -/
noncomputable def reducedEmptyEquiv {s k : ℕ} (a : Fin s) (ha : a.val = 0) :
    Reduced 0 s k a ≃ (Σ w : Augmented 0 k, GapMove 0 s a (profile w.val.val)) where
  toFun x := decodeGap x (flatFree_of_reduced_zero x)
  invFun x := gapReduced a ha x.1 x.2
  left_inv x := decodeGap_right a ha x _
  right_inv x := decodeGap_left a ha x

/-- The two mutually exclusive reduced cases, with both reconstruction laws. -/
noncomputable def reducedCasesEquiv {p s k : ℕ} (a : Fin s) (ha : a.val = 0) :
    Reduced (p + 1) s k a ≃
      (Σ w : Augmented (p + 1) k, GapMove (p + 1) s a (profile w.val.val)) ⊕
        (Σ w : Augmented p k, SplitMove p s a (profile w.val.val)) := by
  classical
  refine {
    toFun := fun x =>
      if h : NoFlats x.val.2.val then .inl (decodeGap x h) else .inr (decodeSplit x h)
    invFun := Sum.elim (fun x => gapReduced a ha x.1 x.2) (fun x => splitReduced a ha x.1 x.2)
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    dsimp only
    split
    · exact decodeGap_right a ha x _
    · exact decodeSplit_right ha x _
  · intro x
    cases x with
    | inl x =>
      have h : NoFlats (gapReduced a ha x.1 x.2).val.2.val := x.1.prop.2
      simp only [Sum.elim_inl, dite_eq_left h, decodeGap_left]
    | inr x =>
      simp only [Sum.elim_inr, dite_eq_right (not_flatFree_split ha x.1 x.2), decodeSplit_left]

end D5.S3.Combinatorics.Permutation.Cayley.Song1212
