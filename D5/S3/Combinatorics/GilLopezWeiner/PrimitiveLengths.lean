/- GID: D5/S3/Combinatorics/GilLopezWeiner/PrimitiveLengths
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unmarked normalized slots and primitive length fibres. -/

import D5.S3.Combinatorics.GilLopezWeiner.FiniteSlots
import D5.S3.Combinatorics.GilLopezWeiner.Recomposition

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner

private abbrev WeightedLists {α : Type*} (weight : α → ℕ) (r d : ℕ) :=
  {xs : List α // xs.length = r ∧ (xs.map weight).sum = d}

private def weightedListsZero {α : Type*} (weight : α → ℕ) (d : ℕ) :
    WeightedLists weight 0 d ≃ PLift (d = 0) where
  toFun xs := ⟨by
    have h := List.length_eq_zero_iff.mp xs.property.1
    simpa [h] using xs.property.2.symm⟩
  invFun h := ⟨[], rfl, h.down.symm⟩
  left_inv xs := Subtype.ext (List.length_eq_zero_iff.mp xs.property.1).symm
  right_inv _ := Subsingleton.elim _ _

private def weightedListsSucc {α : Type*} (weight : α → ℕ) (r d : ℕ) :
    WeightedLists weight (r + 1) d ≃
      Σ i : Fin (d + 1), {x : α // weight x = i.val} × WeightedLists weight r (d - i.val) where
  toFun xs := by
    obtain ⟨l, hl, hd⟩ := xs
    cases l with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.map_cons, List.sum_cons] at hl hd
      exact ⟨⟨weight x, by omega⟩, ⟨x, rfl⟩, ⟨xs, hl, by change (xs.map weight).sum = d - weight x; omega⟩⟩
  invFun z := by
    obtain ⟨i, ⟨x, hx⟩, ⟨xs, hl, hs⟩⟩ := z
    exact ⟨x :: xs, by simp [hl], by simp only [List.map_cons, List.sum_cons, hx, hs]; omega⟩
  left_inv := by
    rintro ⟨l, hl, _⟩
    cases l with
    | nil => simp at hl
    | cons x xs => rfl
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨x, hx⟩, ⟨xs, hl, hs⟩⟩
    change weight x = i at hx
    subst i
    rfl

/-- A primitive with its original paper normalization. -/
abbrev NormalizedPrimitive := {p : Frame // p.Primitive ∧ p.lo = 1}

def NormalizedPrimitive.span (p : NormalizedPrimitive) : ℕ := p.val.hi - 1

private theorem primitive_word_mem (p : NormalizedPrimitive) (d : ℕ)
    (hd : p.span = d) : p.val.word ∈ separatedWords 1 1 (d + 1) := by
  obtain ⟨p, ⟨hp, hm⟩, hlo⟩ := p
  change p.hi - 1 = d at hd
  have hpgt := hp.1
  have hhi : p.hi = d + 1 := by omega
  have hpw := hp.2.1
  rw [hlo, hhi, Nat.add_sub_cancel] at hpw
  have hav : ¬ MarkedSuffix.Has1324 p.word := by
    rintro ⟨a, b, c, e, hs, hac, hcb, hbe, _⟩
    exact hp.2.2 hac hcb hbe hs
  have hnd := hpw.nodup_iff.mpr List.nodup_range'
  have hmin : p.lo ∉ p.left := by
    rw [Frame.word] at hnd
    exact fun h => (List.nodup_append.mp hnd).2.2 _ h _ (by simp) rfl
  have hmax : p.hi ∉ p.left := by
    rw [Frame.word] at hnd
    exact fun h => (List.nodup_append.mp hnd).2.2 _ h _ (by simp) rfl
  have hidx : p.word.idxOf p.hi = p.word.idxOf p.lo + 1 := by
    simp [Frame.word, hm, List.idxOf_append_of_notMem, hmin, hmax,
      List.idxOf_cons_ne, Nat.ne_of_lt hpgt]
  apply mem_separatedWords.mpr
  refine ⟨hpw, hav, le_rfl, by omega, ?_, fun b hb hb' => by omega⟩
  simpa only [hlo, hhi] using hidx

private theorem primitive_word_injective (d : ℕ) :
    Function.Injective (fun p : {p : NormalizedPrimitive // p.span = d} => p.val.val.word) := by
  rintro ⟨⟨⟨l, h, pre, mid, suf⟩, ⟨hv, hm⟩, hl⟩, hd⟩
    ⟨⟨⟨l', h', pre', mid', suf'⟩, ⟨hv', hm'⟩, hl'⟩, hd'⟩ he
  dsimp [NormalizedPrimitive.span] at hl hl' hm hm' hd hd' he
  subst l l' mid mid'
  have hlt := hv.1
  have hlt' := hv'.1
  change 1 < h at hlt
  change 1 < h' at hlt'
  have hh : h' = h := by omega
  subst h'
  have hn := hv.2.1.nodup_iff.mpr List.nodup_range'
  have hn' := hv'.2.1.nodup_iff.mpr List.nodup_range'
  change (pre ++ 1 :: h :: suf).Nodup at hn
  change (pre' ++ 1 :: h :: suf').Nodup at hn'
  have hp : 1 ∉ pre := fun hx => (List.nodup_append.mp hn).2.2 1 hx 1 (by simp) rfl
  have hp' : 1 ∉ pre' := fun hx => (List.nodup_append.mp hn').2.2 1 hx 1 (by simp) rfl
  change pre ++ 1 :: h :: suf = pre' ++ 1 :: h :: suf' at he
  have hlen := congrArg (List.idxOf 1) he
  simp only [List.idxOf_append_of_notMem hp, List.idxOf_append_of_notMem hp',
    List.idxOf_cons_self, Nat.add_zero] at hlen
  have hpre := congrArg (List.take pre.length) he
  rw [List.take_left, hlen, List.take_left] at hpre
  subst pre'
  have hs := (List.cons.inj (List.cons.inj (List.append_cancel_left he)).2).2
  subst suf'
  rfl

private theorem primitive_word_surjective (d : ℕ) (w : (separatedWords 1 1 (d + 1) : Type)) :
    ∃ p : {p : NormalizedPrimitive // p.span = d}, p.val.val.word = w.val := by
  obtain ⟨hp, hav, _, hlt, hidx, _⟩ := mem_separatedWords.mp w.property
  have havoid : Avoids1324 w.val := by
    intro a b c e hac hcb hbe hs
    exact hav ⟨a, b, c, e, hs, hac, hcb, hbe, by omega⟩
  obtain ⟨p, hv, hlo, hhi, hw⟩ :=
    frame_of_word hlt (by simpa using hp) havoid (by omega)
  have hdiff := distance_eq_index_difference hv
  rw [hlo, hhi, hw, hidx, Nat.add_sub_cancel_left] at hdiff
  have hm : p.middle = [] := by
    apply List.length_eq_zero_iff.mp
    unfold Frame.distance at hdiff
    omega
  exact ⟨⟨⟨p, ⟨hv, hm⟩, hlo⟩, by simp [NormalizedPrimitive.span, hhi]⟩, hw⟩

/-- Primitives at added length d are the exact finite word class used in f. -/
noncomputable def primitiveWordEquiv (d : ℕ) :
    {p : NormalizedPrimitive // p.span = d} ≃ (separatedWords 1 1 (d + 1) : Type) :=
  Equiv.ofBijective (fun p => ⟨p.val.val.word, primitive_word_mem p.val d p.property⟩)
    ⟨fun _ _ h => primitive_word_injective d (congrArg Subtype.val h),
      fun w => by
        obtain ⟨p, hp⟩ := primitive_word_surjective d w
        exact ⟨p, Subtype.ext hp⟩⟩

/-- The sum of the added lengths is the degree used by the existing finite tuple type. -/
noncomputable def primitiveTupleEquiv (r d : ℕ) :
    {ps : List NormalizedPrimitive // ps.length = r ∧ (ps.map NormalizedPrimitive.span).sum = d} ≃
      PrimitiveTuple r d :=
  match r with
  | 0 => weightedListsZero _ d
  | r + 1 => (weightedListsSucc _ r d).trans <|
      Equiv.sigmaCongrRight fun i =>
        (primitiveWordEquiv i.val).prodCongr (primitiveTupleEquiv r (d - i.val))


end GilLopezWeiner
