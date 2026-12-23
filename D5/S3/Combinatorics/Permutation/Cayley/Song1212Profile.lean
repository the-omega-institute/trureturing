/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1212Profile
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1212Profile
   mirror-E: none(waiver:evidence - not - specified - by - formal - manifest)
   anchors: []
   utility: none
   digest: Crossing thresholds under repetition of an adjacent letter. -/


module

public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Data.Fintype.Fin

public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max

/-!
# Crossing thresholds for Cayley words

At a gap of a word, record the largest positive position on the left that
has an equal letter on the right. Zero records the absence of such a pair.
Duplicating one letter changes this profile by an index shift and adds a cut
between the copies.
-/


@[expose] public section

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1212

variable {X Y A : Type*}

/-- The scattered pattern with alternating smaller and larger ranks. -/
def Avoids [LT X] [LT A] (w : X → A) : Prop :=
  ¬ ∃ i j r s, i < j ∧ j < r ∧ r < s ∧ w i = w r ∧ w j = w s ∧ w i < w j

/-- The augmented primitive convention, including the unique empty ranked word. -/
def NoFlats [Preorder X] (w : X → A) : Prop :=
  ∀ ⦃i j⦄, i ⋖ j → w i ≠ w j


/-- The profile of an ordered word on a finite ordinal. -/
noncomputable def profile {n : ℕ} (w : Fin n → A) (b : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n =>
    i.val < b ∧ ∃ j : Fin n, b ≤ j.val ∧ w i = w j).sup fun i => i.val + 1

theorem profile_le_iff {n : ℕ} (w : Fin n → A) (b a : ℕ) :
    profile w b ≤ a ↔
      ∀ i j : Fin n, i.val < b → b ≤ j.val → w i = w j → i.val + 1 ≤ a := by
  classical
  unfold profile
  simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i j hi hj he => h i ⟨hi, j, hj, he⟩,
    fun h i ⟨hi, j, hj, he⟩ => h i j hi hj he⟩

theorem profile_le_gap {n : ℕ} (w : Fin n → A) (b : ℕ) : profile w b ≤ b :=
  (profile_le_iff _ _ _).2 fun _ _ h _ _ => h

theorem profile_flat {n : ℕ} (w : Fin n → A) (i j : Fin n)
    (hadj : i.val + 1 = j.val) (h : w i = w j) : profile w j.val = j.val := by
  apply le_antisymm (profile_le_gap _ _)
  have h' := (profile_le_iff w j.val (profile w j.val)).1 le_rfl i j (by omega) le_rfl h
  omega

theorem profile_attained {n : ℕ} (w : Fin n → A) (b : ℕ) (h : 0 < profile w b) :
    ∃ i j : Fin n, i.val < b ∧ b ≤ j.val ∧ w i = w j ∧ i.val + 1 = profile w b := by
  classical
  by_contra! hn
  have hl := (profile_le_iff w b (profile w b - 1)).2 fun i j hi hj he => by
    have hu := (profile_le_iff w b (profile w b)).1 le_rfl i j hi hj he
    have hne := hn i j hi hj he
    omega
  omega

/-- Original index of a position after duplicating the letter in positive position
`t.val + 1`. Both copies map to `t`. -/
def duplicateIndex {n : ℕ} (t : Fin n) (i : Fin (n + 1)) : Fin n :=
  ⟨if i.val ≤ t.val then i.val else i.val - 1, by
    split <;> have := i.isLt <;> have := t.isLt <;> omega⟩

/-- A positive position is shifted if it is at or to the right of the copied letter. -/
def rightShift (t x : ℕ) : ℕ := if t ≤ x then x + 1 else x

/-- Compute the profile after duplication, with no reference to the old letters. -/
def duplicateProfile (d : ℕ → ℕ) (t b : ℕ) : ℕ :=
  if b < t then d b else if b = t then t else rightShift t (d (b - 1))

def leftCopy {n : ℕ} (t i : Fin n) : Fin (n + 1) :=
  ⟨if i.val ≤ t.val then i.val else i.val + 1, by split <;> have := i.isLt <;> omega⟩

private def rightCopy {n : ℕ} (t i : Fin n) : Fin (n + 1) :=
  ⟨if i.val < t.val then i.val else i.val + 1, by split <;> have := i.isLt <;> omega⟩

private theorem duplicate_left {n : ℕ} (t i : Fin n) :
    duplicateIndex t (leftCopy t i) = i := by
  apply Fin.ext
  simp only [duplicateIndex, leftCopy]
  split
  · rfl
  · split <;> omega

private theorem duplicate_right {n : ℕ} (t i : Fin n) :
    duplicateIndex t (rightCopy t i) = i := by
  apply Fin.ext
  simp only [duplicateIndex, rightCopy]
  split <;> split <;> omega

private theorem rightCopy_pos {n : ℕ} (t i : Fin n) :
    (rightCopy t i).val + 1 = rightShift (t.val + 1) (i.val + 1) := by
  simp only [rightCopy, rightShift]
  split <;> split <;> omega

private theorem shift_mono (t : ℕ) : Monotone (rightShift t) := by
  intro i j hij
  simp only [rightShift]
  split <;> split <;> omega

private theorem duplicate_before {n : ℕ} (t : Fin n) {b : ℕ} (hb : b ≤ t.val)
    (i : Fin (n + 1)) : (duplicateIndex t i).val < b ↔ i.val < b := by
  simp only [duplicateIndex]
  split <;> omega

private theorem duplicate_after {n : ℕ} (t : Fin n) {b : ℕ} (hb : t.val + 1 < b)
    (i : Fin (n + 1)) : (duplicateIndex t i).val < b - 1 ↔ i.val < b := by
  simp only [duplicateIndex]
  split <;> omega

/-- Crossing pairs before the copied position retain their left endpoint. The new
internal cut has the copy as its largest left endpoint. Beyond both copies, each
old left endpoint lifts as far right as the right copy. -/
theorem profile_duplicate {n : ℕ} (w : Fin n → A) (t : Fin n) (b : ℕ) :
    profile (w ∘ duplicateIndex t) b = duplicateProfile (profile w) (t.val + 1) b := by
  unfold duplicateProfile
  split
  · rename_i hb
    have hbt : b ≤ t.val := by omega
    apply le_antisymm
    · apply (profile_le_iff _ _ _).2
      intro i j hi hj he
      have hdi := (duplicate_before t hbt i).2 hi
      have hdj := not_lt.mp (fun h => (Nat.not_lt_of_ge hj) ((duplicate_before t hbt j).1 h))
      have hq := (profile_le_iff w b (profile w b)).1 le_rfl _ _ hdi hdj he
      have hval : (duplicateIndex t i).val = i.val := by
        simp [duplicateIndex, show i.val ≤ t.val by omega]
      omega
    · apply (profile_le_iff _ _ _).2
      intro i j hi hj he
      have hli : (leftCopy t i).val = i.val := by
        simp [leftCopy, show i.val ≤ t.val by omega]
      have hlj : b ≤ (leftCopy t j).val := by
        simp only [leftCopy]
        split <;> omega
      have hh := (profile_le_iff (w ∘ duplicateIndex t) b
        (profile (w ∘ duplicateIndex t) b)).1 le_rfl (leftCopy t i) (leftCopy t j)
        (by omega) hlj (by simpa only [Function.comp_apply, duplicate_left] using he)
      omega
  · rename_i hb
    split
    · rename_i h
      let i : Fin (n + 1) := t.castSucc
      let j : Fin (n + 1) := t.succ
      have hj : j.val = b := h.symm
      have hsame : duplicateIndex t i = duplicateIndex t j := by
        apply Fin.ext
        simp [duplicateIndex, i, j]
      rw [← hj]
      exact profile_flat _ i j rfl (congrArg w hsame)
    · rename_i hne
      have hbt : t.val + 1 < b := by omega
      apply le_antisymm
      · apply (profile_le_iff _ _ _).2
        intro i j hi hj he
        have hdi := (duplicate_after t hbt i).2 hi
        have hdj := not_lt.mp (fun h => (Nat.not_lt_of_ge hj) ((duplicate_after t hbt j).1 h))
        have hq := (profile_le_iff w (b - 1) (profile w (b - 1))).1 le_rfl _ _ hdi hdj he
        apply le_trans _ (shift_mono _ hq)
        simp only [duplicateIndex, rightShift]
        split <;> split <;> omega
      · by_cases hz : profile w (b - 1) = 0
        · simp [hz, rightShift]
        · obtain ⟨i, j, hi, hj, he, hv⟩ := profile_attained w (b - 1) (by omega)
          have hli : (rightCopy t i).val < b := (duplicate_after t hbt _).1 (by
            rwa [duplicate_right])
          have hlj : b ≤ (rightCopy t j).val := not_lt.mp fun h =>
            (Nat.not_lt_of_ge hj)
              (by simpa only [duplicate_right] using (duplicate_after t hbt _).2 h)
          have hh := (profile_le_iff (w ∘ duplicateIndex t) b
            (profile (w ∘ duplicateIndex t) b)).1 le_rfl (rightCopy t i) (rightCopy t j)
            hli hlj (by simpa only [Function.comp_apply, duplicate_right] using he)
          rwa [rightCopy_pos, hv] at hh

/-- For a gap after both copies, the weak bound on the new profile is precisely the
strict bound on the old profile. This includes the gap immediately after the copy. -/
theorem duplicate_eligible {n : ℕ} (w : Fin n → A) (t : Fin n) {b : ℕ}
    (hb : t.val + 1 ≤ b) :
    profile (w ∘ duplicateIndex t) (b + 1) ≤ t.val + 1 ↔ profile w b < t.val + 1 := by
  rw [profile_duplicate]
  simp only [duplicateProfile, ite_eq_right (by omega : ¬ b + 1 < t.val + 1),
    ite_eq_right (by omega : b + 1 ≠ t.val + 1), Nat.add_sub_cancel]
  unfold rightShift
  split <;> omega


/-- Repeating letters along a monotone surjection preserves 1212 avoidance.
This applies to duplication and to expansion by arbitrary positive runs. -/
theorem avoids_comp_iff [LinearOrder X] [LinearOrder Y] [Preorder A]
    (w : X → A) (f : Y → X) (hm : Monotone f) (hs : Function.Surjective f) :
    Avoids (w ∘ f) ↔ Avoids w := by
  constructor
  · rintro h ⟨i, j, r, s, hij, hjr, hrs, h₁, h₂, h₃⟩
    obtain ⟨i', rfl⟩ := hs i
    obtain ⟨j', rfl⟩ := hs j
    obtain ⟨r', rfl⟩ := hs r
    obtain ⟨s', rfl⟩ := hs s
    have liftLt {a b : Y} (h : f a < f b) : a < b :=
      lt_of_not_ge fun hab => h.not_ge (hm hab)
    exact h ⟨i', j', r', s', liftLt hij, liftLt hjr, liftLt hrs, h₁, h₂, h₃⟩
  · rintro h ⟨i, j, r, s, hij, hjr, hrs, h₁, h₂, h₃⟩
    change w (f i) = w (f r) at h₁
    change w (f j) = w (f s) at h₂
    change w (f i) < w (f j) at h₃
    have dropLt {a b : Y} (hab : a < b) (hn : w (f a) ≠ w (f b)) :
        f a < f b := lt_of_le_of_ne (hm hab.le) (fun ha => hn (congrArg w ha))
    exact h ⟨f i, f j, f r, f s, dropLt hij h₃.ne, dropLt hjr (by rw [← h₁]; exact h₃.ne'),
      dropLt hrs (by rw [← h₁, ← h₂]; exact h₃.ne), h₁, h₂, h₃⟩

theorem duplicateIndex_mono {n : ℕ} (t : Fin n) : Monotone (duplicateIndex t) := by
  intro i j h
  change i.val ≤ j.val at h
  change (duplicateIndex t i).val ≤ (duplicateIndex t j).val
  simp only [duplicateIndex]
  split <;> split <;> omega

theorem duplicateIndex_surj {n : ℕ} (t : Fin n) : Function.Surjective (duplicateIndex t) :=
  fun i => ⟨leftCopy t i, duplicate_left t i⟩

private theorem duplicate_adjacent {n : ℕ} (t : Fin n) (i j : Fin (n + 1))
    (h : i.val + 1 = j.val) :
    ((duplicateIndex t i).val + 1 = (duplicateIndex t j).val ∧ j.val ≠ t.val + 1) ∨
      (duplicateIndex t i = duplicateIndex t j ∧ j.val = t.val + 1) := by
  simp only [duplicateIndex, Fin.mk.injEq]
  split <;> split <;> omega

/-- Between the two copies there is a flat, and any other flat comes from the old word. -/
theorem no_other_flat_iff {n : ℕ} (w : Fin n → A) (t : Fin n) :
    (∀ i j : Fin (n + 1), i ⋖ j → w (duplicateIndex t i) = w (duplicateIndex t j) →
      j.val = t.val + 1) ↔ NoFlats w := by
  constructor
  · intro h i j hij he
    have hu : i.val + 1 = j.val := (Fin.covBy_iff.trans Nat.covBy_iff_add_one_eq).1 hij
    let l := rightCopy t i
    let r := leftCopy t j
    have hl : l.val + 1 = r.val := by
      dsimp [l, r, rightCopy, leftCopy]
      split <;> split <;> omega
    have hr : r.val ≠ t.val + 1 := by
      dsimp [r, leftCopy]
      split <;> omega
    exact hr (h l r ((Fin.covBy_iff.trans Nat.covBy_iff_add_one_eq).2 hl)
      (by simpa only [l, r, duplicate_right, duplicate_left] using he))
  · intro h i j hij he
    have hadj := (Fin.covBy_iff.trans Nat.covBy_iff_add_one_eq).1 hij
    rcases duplicate_adjacent t i j hadj with hh | hh
    · exact (h ((Fin.covBy_iff.trans Nat.covBy_iff_add_one_eq).2 hh.1) he).elim
    · exact hh.2

/-- Collapse the right copy. This is an inverse to duplicating the marked letter. -/
def collapseCopy {n : ℕ} (w : Fin (n + 1) → A) (t : Fin n) : Fin n → A :=
  w ∘ leftCopy t

theorem collapse_duplicate {n : ℕ} (w : Fin n → A) (t : Fin n) :
    collapseCopy (w ∘ duplicateIndex t) t = w := by
  funext i
  simp only [collapseCopy, Function.comp_apply, duplicate_left]

theorem duplicate_collapse {n : ℕ} (w : Fin (n + 1) → A) (t : Fin n)
    (he : w t.castSucc = w t.succ) :
    collapseCopy w t ∘ duplicateIndex t = w := by
  funext i
  by_cases h : i = t.succ
  · subst i
    have hh : leftCopy t (duplicateIndex t t.succ) = t.castSucc := by
      apply Fin.ext
      simp [duplicateIndex, leftCopy]
    simpa only [Function.comp_apply, collapseCopy, hh] using he
  · have h' : leftCopy t (duplicateIndex t i) = i := by
      have hval : i.val ≠ t.val + 1 := fun hv => h (Fin.ext hv)
      apply Fin.ext
      simp only [duplicateIndex, leftCopy]
      split
      · rfl
      · split <;> omega
    simp only [Function.comp_apply, collapseCopy, h']

end D5.S3.Combinatorics.Permutation.Cayley.Song1212
