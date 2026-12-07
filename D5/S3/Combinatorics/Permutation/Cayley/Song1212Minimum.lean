/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1212Minimum
   mirror-E: none(waiver:evidence - not - specified - by - formal - manifest)
   anchors: []
   utility: none
   digest: Minimum insertion in a 1212-avoiding word is governed by its crossing thresholds. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.Song1212Profile
public import D5.S3.Combinatorics.Permutation.Cayley.Song1015
public import Mathlib.Order.Hom.PowersetCard

/-!
# Minimum insertion for 1212 avoidance

Deleting the minimum preserves exact support and avoidance. The possible
new occurrences upon insertion are those with both smaller letters among the
inserted minima. Their exclusion is a crossing-threshold condition.
-/

public section

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1212

open D5.S3.Combinatorics.Permutation.Cayley.Song1015

private theorem fin_cover {n : ℕ} (i j : Fin n) : i ⋖ j ↔ i.val + 1 = j.val := by
  rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]

/-- A mask picks the positions of the new minimum. -/
abbrev Mask (p s : ℕ) := Set.powersetCard (Fin (p + s)) s

/-- The old-position count at each minimum, in increasing order of minima. -/
noncomputable def gaps {p s : ℕ} (m : Mask p s) : Fin s →o Fin (p + 1) :=
  (maskEquiv p s).symm m

/-- The minimum and old position maps are determined by the mask. -/
@[expose] noncomputable def oldPos {p s : ℕ} (m : Mask p s) : Fin p ↪o Fin (p + s) := keptPos m

@[expose] noncomputable def newPos {p s : ℕ} (m : Mask p s) : Fin s ↪o Fin (p + s) := minPos m

/-- Attach minima according to a mask and increment the old alphabet. -/
@[expose] noncomputable def insertMin {p s k : ℕ} (m : Mask p s) (v : Fin p → Fin k) :
    Fin (p + s) → Fin (k + 1) :=
  assemble m v

theorem old_lt_new {p s : ℕ} (m : Mask p s) (i : Fin p) (a : Fin s) :
    oldPos m i < newPos m a ↔ i.val < (gaps m a).val := kept_lt_min_iff m i a

theorem new_lt_old {p s : ℕ} (m : Mask p s) (a : Fin s) (i : Fin p) :
    newPos m a < oldPos m i ↔ (gaps m a).val ≤ i.val := by
  have hn : oldPos m i ≠ newPos m a :=
    fun h => keptPos_not_mem m i (h ▸ minPos_mem m a)
  exact (lt_iff_not_ge.trans (by rw [le_iff_lt_or_eq, or_iff_left hn, old_lt_new]; omega))

theorem insertMin_new {p s k : ℕ} (m : Mask p s) (v : Fin p → Fin k) (i : Fin s) :
    insertMin m v (newPos m i) = 0 := assemble_min m v (minPos_mem m i)

theorem insertMin_old {p s k : ℕ} (m : Mask p s) (v : Fin p → Fin k) (i : Fin p) :
    insertMin m v (oldPos m i) = (v i).succ := assemble_kept m v i

theorem pos_cases {p s : ℕ} (m : Mask p s) (x : Fin (p + s)) :
    (∃ i, newPos m i = x) ∨ ∃ i, oldPos m i = x := by
  by_cases h : x ∈ m.val
  · exact Or.inl (exists_minPos m h)
  · exact Or.inr (exists_keptPos m h)

private theorem avoidViaOld {p s k : ℕ} (m : Mask p s) (v : Fin p → Fin k)
    (h : Avoids (insertMin m v)) : Avoids v := by
  rintro ⟨i, j, r, t, hij, hjr, hrt, h1, h2, h3⟩
  apply h
  refine ⟨oldPos m i, oldPos m j, oldPos m r, oldPos m t,
    (oldPos m).strictMono hij, (oldPos m).strictMono hjr, (oldPos m).strictMono hrt, ?_, ?_, ?_⟩
  · simp [insertMin_old, h1]
  · simp [insertMin_old, h2]
  · simpa only [insertMin_old, Fin.succ_lt_succ_iff] using h3

/-- The first occupied gap bounds every crossing threshold at an occupied gap.
These conditions account for all new occurrences of 1212. -/
theorem avoids_insertMin_iff {p s k : ℕ} (m : Mask p s) (v : Fin p → Fin k) (a : Fin s)
    (ha : a.val = 0) :
    Avoids (insertMin m v) ↔ Avoids v ∧
      ∀ b : Fin s, profile v (gaps m b).val ≤ (gaps m a).val := by
  constructor
  · intro h
    refine ⟨avoidViaOld m v h, fun b => (profile_le_iff _ _ _).2 ?_⟩
    intro i j hi hj he
    by_contra! hn
    apply h
    refine ⟨newPos m a, oldPos m i, newPos m b, oldPos m j,
      (new_lt_old m a i).2 (by omega), (old_lt_new m i b).2 hi,
      (new_lt_old m b j).2 hj, by simp [insertMin_new],
      by simp [insertMin_old, he], by simp [insertMin_new, insertMin_old]⟩
  · rintro ⟨hv, hbound⟩ ⟨i, j, r, t, hij, hjr, hrt, h1, h2, h3⟩
    rcases pos_cases m j with ⟨b, rfl⟩ | ⟨j, rfl⟩
    · rw [insertMin_new] at h3
      exact (Fin.not_lt_zero _ h3)
    rcases pos_cases m t with ⟨b, rfl⟩ | ⟨t, rfl⟩
    · simp [insertMin_old, insertMin_new] at h2
    have he : v j = v t := Fin.succ_injective _ (by simpa only [insertMin_old] using h2)
    rcases pos_cases m i with ⟨a', rfl⟩ | ⟨i, rfl⟩
    · rcases pos_cases m r with ⟨b, rfl⟩ | ⟨r, rfl⟩
      · have hg := (gaps m).monotone (show a ≤ a' by change a.val ≤ a'.val; omega)
        have hm := (profile_le_iff v (gaps m b).val (gaps m a).val).1
          (hbound b) j t ((old_lt_new m j b).1 hjr) ((new_lt_old m b t).1 hrt) he
        have hl := (new_lt_old m a' j).1 hij
        change (gaps m a).val ≤ (gaps m a').val at hg
        omega
      · exact Fin.succ_ne_zero (v r) (by simpa only [insertMin_new, insertMin_old] using h1.symm)
    · rcases pos_cases m r with ⟨b, rfl⟩ | ⟨r, rfl⟩
      · simp [insertMin_old, insertMin_new] at h1
      · exact hv ⟨i, j, r, t, (oldPos m).lt_iff_lt.mp hij, (oldPos m).lt_iff_lt.mp hjr,
          (oldPos m).lt_iff_lt.mp hrt,
          Fin.succ_injective _ (by simpa only [insertMin_old] using h1),
          he, by simpa only [insertMin_old, Fin.succ_lt_succ_iff] using h3⟩

private theorem newPos_val {p s : ℕ} (m : Mask p s) (a : Fin s) :
    (newPos m a).val = a.val + (gaps m a).val := by
  have hm : positionsOfGaps (gaps m) = minPos m :=
    (gapPositionsEquiv p s).apply_symm_apply (minPos m)
  exact congrArg (fun f : Fin s ↪o Fin (p + s) => (f a).val) hm.symm

private theorem old_cover_iff {p s : ℕ} (m : Mask p s) (i j : Fin p) :
    (oldPos m i) ⋖ (oldPos m j) ↔
      i ⋖ j ∧ ∀ a : Fin s, (gaps m a).val ≠ j.val := by
  constructor
  · intro h
    have hlt := (oldPos m).lt_iff_lt.mp h.lt
    refine ⟨⟨hlt, fun _ hi hj => h.2 ((oldPos m).strictMono hi) ((oldPos m).strictMono hj)⟩, ?_⟩
    intro a ha
    exact h.2 ((old_lt_new m i a).2 (by simpa [ha] using hlt))
      ((new_lt_old m a j).2 ha.le)
  · rintro ⟨h, ha⟩
    refine ⟨(oldPos m).strictMono h.lt, ?_⟩
    intro x hi hj
    rcases pos_cases m x with ⟨a, rfl⟩ | ⟨i', rfl⟩
    · have h₁ := (old_lt_new m i a).1 hi
      have h₂ := (new_lt_old m a j).1 hj
      have hh := (fin_cover i j).1 h
      exact ha a (by omega)
    · exact h.2 ((oldPos m).lt_iff_lt.mp hi) ((oldPos m).lt_iff_lt.mp hj)

private theorem noFlats_insertMin_iff {p s k : ℕ} (m : Mask p s) (v : Fin p → Fin k) :
    NoFlats (insertMin m v) ↔ StrictMono (gaps m) ∧
      ∀ i j : Fin p, i ⋖ j → v i = v j → ∃ a : Fin s, (gaps m a).val = j.val := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · cases s with
      | zero => exact fun i => Fin.elim0 i
      | succ s =>
        apply Fin.strictMono_iff_lt_succ.2
        intro a
        have hle := (gaps m).monotone (show a.castSucc < a.succ from Fin.castSucc_lt_succ).le
        apply lt_of_le_of_ne hle
        intro he
        have hp : (newPos m a.castSucc) ⋖ (newPos m a.succ) := by
          rw [fin_cover, newPos_val, newPos_val, he]
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega
        exact h hp (by rw [insertMin_new, insertMin_new])
    · intro i j hij he
      by_contra! hn
      exact h ((old_cover_iff m i j).2 ⟨hij, hn⟩) (by rw [insertMin_old, insertMin_old, he])
  · rintro ⟨hg, hoff⟩ i j hij he
    rcases pos_cases m i with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · rcases pos_cases m j with ⟨b, rfl⟩ | ⟨j, rfl⟩
      · have hab := hg ((newPos m).lt_iff_lt.mp hij.lt)
        have hab' := (newPos m).lt_iff_lt.mp hij.lt
        have h := (fin_cover _ _).1 hij
        rw [newPos_val, newPos_val] at h
        change a.val < b.val at hab'
        change (gaps m a).val < (gaps m b).val at hab
        omega
      · exact Fin.succ_ne_zero (v j) (by simpa only [insertMin_new, insertMin_old] using he.symm)
    · rcases pos_cases m j with ⟨b, rfl⟩ | ⟨j, rfl⟩
      · exact Fin.succ_ne_zero (v i) (by simpa only [insertMin_new, insertMin_old] using he)
      · obtain ⟨hij', hh⟩ := (old_cover_iff m i j).1 hij
        obtain ⟨a, ha⟩ := hoff i j hij'
          (Fin.succ_injective _ (by simpa only [insertMin_old] using he))
        exact hh a ha

/-- In a primitive insertion, the reduced word has no flat except possibly
at the first occupied gap. The array test and this condition are sufficient. -/
theorem primitive_insertMin_iff {p s k : ℕ} (m : Mask p s) (v : Fin p → Fin k)
    (a : Fin s) (ha : a.val = 0) :
    (Avoids (insertMin m v) ∧ NoFlats (insertMin m v)) ↔
      Avoids v ∧ StrictMono (gaps m) ∧
        (∀ b : Fin s, profile v (gaps m b).val ≤ (gaps m a).val) ∧
        ∀ i j : Fin p, i ⋖ j → v i = v j → j.val = (gaps m a).val := by
  rw [avoids_insertMin_iff m v a ha, noFlats_insertMin_iff]
  constructor
  · rintro ⟨⟨hv, hb⟩, hg, hf⟩
    refine ⟨hv, hg, hb, fun i j hij he => ?_⟩
    obtain ⟨b, hgap⟩ := hf i j hij he
    have hle := (gaps m).monotone (show a ≤ b by change a.val ≤ b.val; omega)
    have hh := hb b
    rw [hgap, profile_flat _ i j ((fin_cover _ _).1 hij) he] at hh
    exact le_antisymm hh (by simpa [← hgap] using hle)
  · rintro ⟨hv, hg, hb, hf⟩
    exact ⟨⟨hv, hb⟩, hg, fun i j hij he => ⟨a, (hf i j hij he).symm⟩⟩

/-- Each cut pulls back to the number of old positions at or before it. -/
@[expose] noncomputable def oldCut {p s : ℕ} (m : Mask p s) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin p => (oldPos m i).val < c).card

theorem oldCut_iff {p s : ℕ} (m : Mask p s) (c : ℕ) (i : Fin p) :
    i.val < oldCut m c ↔ (oldPos m i).val < c :=
  Fin.lt_card_filter_univ_iff_apply_of_imp _ fun _ _ h₁ h₂ =>
    lt_of_le_of_lt ((oldPos m).monotone h₁) h₂

/-- Move a positive old position to its new position. The sentinel is fixed. -/
@[expose] noncomputable def relocate {p s : ℕ} (m : Mask p s) (x : ℕ) : ℕ :=
  if h : 0 < x ∧ x ≤ p then (oldPos m ⟨x - 1, by omega⟩).val + 1 else 0

theorem relocate_pos {p s : ℕ} (m : Mask p s) (i : Fin p) :
    relocate m (i.val + 1) = (oldPos m i).val + 1 := by
  have hi := i.isLt
  unfold relocate
  rw [dite_eq_left (by omega : 0 < i.val + 1 ∧ i.val + 1 ≤ p)]
  congr

/-- The contribution from the inserted minima is the last one on the left,
provided there is also one on the right. -/
noncomputable def minContribution {p s : ℕ} (m : Mask p s) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin s => (newPos m i).val < c ∧
    ∃ j : Fin s, c ≤ (newPos m j).val).sup fun i => (newPos m i).val + 1

/-- The insertion transition acts on the old numerical profile and the mask. -/
noncomputable def insertProfile {p s : ℕ} (m : Mask p s) (d : ℕ → ℕ) (c : ℕ) : ℕ :=
  max (relocate m (d (oldCut m c))) (minContribution m c)

/-- The two contributions to the updated profile account for all crossing pairs. -/
theorem profile_insertMin {p s k : ℕ} (m : Mask p s) (v : Fin p → Fin k) (c : ℕ) :
    profile (insertMin m v) c = insertProfile m (profile v) c := by
  apply le_antisymm
  · apply (profile_le_iff _ _ _).2
    intro i j hi hj he
    rcases pos_cases m i with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rcases pos_cases m j with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · apply le_trans _ (le_max_right _ _)
        unfold minContribution
        apply Finset.le_sup (f := fun i : Fin s => (newPos m i).val + 1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hi, b, hj⟩
      · exfalso
        exact Fin.succ_ne_zero (v b) (by simpa only [insertMin_new, insertMin_old] using he.symm)
    · rcases pos_cases m j with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact (Fin.succ_ne_zero (v a) (by simpa only [insertMin_new, insertMin_old] using he)).elim
      · have ha := (oldCut_iff m c a).2 hi
        have hb := not_lt.mp (fun h => Nat.not_lt_of_ge hj ((oldCut_iff m c b).1 h))
        have hv := Fin.succ_injective _ (by simpa only [insertMin_old] using he)
        have hle := (profile_le_iff v (oldCut m c) _).1 le_rfl a b ha hb hv
        obtain ⟨i, j, _, _, _, h⟩ :=
          profile_attained v (oldCut m c) (by omega)
        have hai : a ≤ i := by change a.val ≤ i.val; omega
        have hh : (oldPos m a).val ≤ (oldPos m i).val := (oldPos m).monotone hai
        apply le_trans _ (le_max_left _ _)
        rw [← h, relocate_pos]
        omega
  · apply max_le
    · by_cases h : profile v (oldCut m c) = 0
      · simp [h, relocate]
      · obtain ⟨i, j, hi, hj, he, hval⟩ := profile_attained v (oldCut m c) (by omega)
        rw [← hval, relocate_pos]
        exact (profile_le_iff _ _ _).1 le_rfl (oldPos m i) (oldPos m j)
          ((oldCut_iff m c i).1 hi)
          (not_lt.mp fun hl => Nat.not_lt_of_ge hj ((oldCut_iff m c j).2 hl))
          (by simp [insertMin_old, he])
    · apply Finset.sup_le
      intro i hi
      obtain ⟨hil, j, hj⟩ := (Finset.mem_filter.mp hi).2
      exact (profile_le_iff _ _ _).1 le_rfl (newPos m i) (newPos m j)
        hil hj (by simp [insertMin_new])


/-- Words at fixed exact alphabet size. The subtype uses the same surjective
carrier as `CayPrim.Cut.SurjWord`. -/
abbrev Augmented (n k : ℕ) :=
  {w : {f : Fin n → Fin k // Function.Surjective f} // Avoids w.val ∧ NoFlats w.val}

/-- The parameter of the minimum-position fiber. -/
@[expose] noncomputable def minSlots {n k : ℕ} (w : Fin n → Fin (k + 1)) : Finset (Fin n) :=
  minimumPositions w

/-- Reduced words with their minimum-position mask. A flat, if any, must be
at the first occupied gap. -/
@[expose] def Reduced (p s k : ℕ) (a : Fin s) :=
  {x : Mask p s × {f : Fin p → Fin k // Function.Surjective f} //
    Avoids x.2.val ∧ StrictMono (gaps x.1) ∧
      (∀ b : Fin s, profile x.2.val (gaps x.1 b).val ≤ (gaps x.1 a).val) ∧
      ∀ i j : Fin p, i ⋖ j → x.2.val i = x.2.val j → j.val = (gaps x.1 a).val}

/-- Deletion of all minima and reinsertion are inverse on the exact-size fiber. -/
@[expose] noncomputable def minimumEquiv {p s k : ℕ} (a : Fin s) (ha : a.val = 0) :
    {w : Augmented (p + s) (k + 1) // (minSlots w.val.val).card = s} ≃ Reduced p s k a where
  toFun w := by
    let m : Mask p s := ⟨minSlots w.val.val.val, w.prop⟩
    let v := readKept m w.val.val.val rfl
    have he : insertMin m v = w.val.val.val := assemble_readKept m _ rfl
    have hs : 0 < s := Nat.zero_lt_of_lt a.isLt
    have hsurj : Function.Surjective (insertMin m v) := he.symm ▸ w.val.val.prop
    exact ⟨(m, ⟨v, (assemble_surj_iff hs m v).mp hsurj⟩),
      (primitive_insertMin_iff m v a ha).mp (he.symm ▸ w.val.prop)⟩
  invFun x := by
    let m := x.val.1
    let v := x.val.2.val
    have hs : 0 < s := Nat.zero_lt_of_lt a.isLt
    exact ⟨⟨⟨insertMin m v, (assemble_surj_iff hs m v).mpr x.val.2.prop⟩,
      (primitive_insertMin_iff m v a ha).mpr x.prop⟩,
      (congrArg Finset.card (minimumPositions_assemble m v)).trans m.prop⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    let m : Mask p s := ⟨minSlots w.val.val.val, w.prop⟩
    exact assemble_readKept m _ rfl
  right_inv x := by
    rcases x with ⟨⟨m, v⟩, hx⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact minimumPositions_assemble m v.val
    · apply Subtype.ext
      have hr (q : Mask p s) (hq : minimumPositions (assemble m v.val) = q.val) :
          readKept q (assemble m v.val) hq = v.val := by
        have he : q = m := Subtype.ext (hq.symm.trans (minimumPositions_assemble m v.val))
        subst q
        exact readKept_assemble m v.val
      exact hr ⟨minimumPositions (assemble m v.val),
        (congrArg Finset.card (minimumPositions_assemble m v.val)).trans m.prop⟩ rfl


theorem minSlots_pos {n k : ℕ} (w : Fin n → Fin (k + 1)) (hw : Function.Surjective w) :
    0 < (minSlots w).card := by
  obtain ⟨i, hi⟩ := hw 0
  exact Finset.card_pos.2 ⟨i, (mem_minimumPositions w i).2 hi⟩

theorem minSlots_le {n k : ℕ} (w : Fin n → Fin (k + 1)) :
    (minSlots w).card ≤ n := by
  simpa using Finset.card_le_univ (minSlots w)

end D5.S3.Combinatorics.Permutation.Cayley.Song1212
