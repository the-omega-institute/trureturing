/- GID: D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/AtlasThickness/WordOrder
   mirror-E: none(waiver:symbolic-word-order-proof)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Prod, mathlib/module/Mathlib.Logic.Equiv.Fin.Basic]
   utility: none
   digest: Three finite ranks realize the lexicographic powers of the standard example. -/

module

public import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Word orders for atlas thickness

The lexicographic powers of the six-element standard example admit three
linear extensions whose intersection is the word order.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Poset.AtlasThickness

/-- Words on the six letters of the standard example. The Boolean is false on the
lower letters and true on the upper letters. -/
@[expose] def Word : ℕ → Type
  | 0 => Unit
  | m + 1 => (Fin 3 × Bool) × Word m

/-- At the first differing letter, a lower letter is below an upper letter
exactly when their indices differ. -/
@[expose] def wordLE : (m : ℕ) → Word m → Word m → Prop
  | 0, _, _ => True
  | m + 1, x, y =>
      (x.1.2 = false ∧ y.1.2 = true ∧ x.1.1 ≠ y.1.1) ∨
        (x.1 = y.1 ∧ wordLE m x.2 y.2)

instance instFintypeWord : (m : ℕ) → Fintype (Word m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 =>
      letI := instFintypeWord m
      inferInstanceAs (Fintype ((Fin 3 × Bool) × Word m))

instance instDecidableEqWord : (m : ℕ) → DecidableEq (Word m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m + 1 =>
      letI := instDecidableEqWord m
      inferInstanceAs (DecidableEq ((Fin 3 × Bool) × Word m))

instance instDecidableWordLE : (m : ℕ) → DecidableRel (wordLE m)
  | 0, _, _ => isTrue trivial
  | m + 1, x, y =>
      letI := instDecidableWordLE m x.2 y.2
      inferInstanceAs
        (Decidable ((x.1.2 = false ∧ y.1.2 = true ∧ x.1.1 ≠ y.1.1) ∨
          (x.1 = y.1 ∧ wordLE m x.2 y.2)))

/-- A realizer with `d` entries consists of `d` injective natural-number ranks whose
orders intersect in the word order. An injective rank gives a linear extension
by pulling back the natural-number order. Conversely, enumerating the words
from least to greatest in a finite linear extension assigns such a rank.
These conversions preserve every pairwise comparison and hence the intersection
condition. Entries may repeat, allowing any nonempty shorter realizer to be
padded to length `d`. -/
@[expose] def HasRealizer (m d : ℕ) : Prop :=
  ∃ r : Fin d → Word m → ℕ, (∀ i, Function.Injective (r i)) ∧
    ∀ x y, wordLE m x y ↔ ∀ i, r i x ≤ r i y

/-- Extension `i` lists the other lower letters first, then the upper and lower
letters of index `i`, then the other upper letters. Within each pair of other
letters it uses cyclic index order starting at `i + 1`. -/
private def letterRank (i : Fin 3) (a : Fin 3 × Bool) : Fin 6 :=
  if a.1 = i then
    if a.2 then 2 else 3
  else if a.1 = i + 1 then
    if a.2 then 4 else 0
  else
    if a.2 then 5 else 1

private theorem letterRank_injective :
    ∀ (i : Fin 3) (a b : Fin 3 × Bool), letterRank i a = letterRank i b → a = b := by
  decide

private theorem letterRank_intersection :
    ∀ (a b : Fin 3 × Bool), (a.2 = false ∧ b.2 = true ∧ a.1 ≠ b.1) ↔
      ∀ i : Fin 3, letterRank i a < letterRank i b := by
  decide

/-- The first letter is the most significant base-six digit. -/
private def wordRank : (m : ℕ) → Fin 3 → Word m → Fin (6 ^ m)
  | 0, _, _ => 0
  | m + 1, i, x =>
      (finProdFinEquiv (letterRank i x.1, wordRank m i x.2)).cast
        (by rw [Nat.pow_succ, Nat.mul_comm])

private theorem wordRank_injective (m : ℕ) (i : Fin 3) :
    Function.Injective (wordRank m i) := by
  induction m with
  | zero =>
      intro x y _
      change Unit at x y
      exact Subsingleton.elim x y
  | succ m ih =>
      intro x y h
      have hval := congrArg Fin.val h
      have hpair : (letterRank i x.1, wordRank m i x.2) =
          (letterRank i y.1, wordRank m i y.2) :=
        finProdFinEquiv.injective (Fin.ext hval)
      exact Prod.ext (letterRank_injective i _ _ (congrArg Prod.fst hpair))
        (ih (congrArg Prod.snd hpair))

private theorem wordRank_succ_le (m : ℕ) (i : Fin 3) (x y : Word (m + 1)) :
    wordRank (m + 1) i x ≤ wordRank (m + 1) i y ↔
      letterRank i x.1 < letterRank i y.1 ∨
        (x.1 = y.1 ∧ wordRank m i x.2 ≤ wordRank m i y.2) := by
  change (wordRank m i x.2).val + 6 ^ m * (letterRank i x.1).val ≤
      (wordRank m i y.2).val + 6 ^ m * (letterRank i y.1).val ↔ _
  have block_lt (a b : Fin 6) (s t : Fin (6 ^ m)) (h : a < b) :
      s.val + 6 ^ m * a.val < t.val + 6 ^ m * b.val := by
    have hmul := Nat.mul_le_mul_left (6 ^ m) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hmul
    have hs := s.isLt
    omega
  rcases lt_trichotomy (letterRank i x.1) (letterRank i y.1) with h | h | h
  · exact iff_of_true (Nat.le_of_lt (block_lt _ _ _ _ h)) (Or.inl h)
  · have hhead := letterRank_injective i _ _ h
    simp only [hhead, lt_irrefl, true_and, false_or, Nat.add_le_add_iff_right]
    rfl
  · refine iff_of_false (Nat.not_le_of_lt (block_lt _ _ _ _ h)) ?_
    rintro (hlt | ⟨hhead, _⟩)
    · exact (not_lt_of_gt h) hlt
    · rw [hhead] at h
      exact (lt_irrefl _) h

private theorem wordLE_iff_ranks (m : ℕ) (x y : Word m) :
    wordLE m x y ↔ ∀ i : Fin 3, wordRank m i x ≤ wordRank m i y := by
  induction m with
  | zero =>
      change True ↔ ∀ _ : Fin 3, (0 : Fin 1) ≤ 0
      simp
  | succ m ih =>
      change (Fin 3 × Bool) × Word m at x y
      simp only [wordLE]
      refine Iff.trans ?_ (forall_congr' fun i => (wordRank_succ_le m i x y).symm)
      by_cases h : x.1 = y.1
      · simpa [h] using ih x.2 y.2
      · simpa only [h, false_and, or_false] using letterRank_intersection x.1 y.1

/-- The three base-six ranks realize the order for every word length. Their
first-letter orders differ at positive lengths. The empty word has rank zero
in all three orders. -/
theorem three_realizer (m : ℕ) : HasRealizer m 3 := by
  refine ⟨fun i x => (wordRank m i x).val, ?_, wordLE_iff_ranks m⟩
  intro i x y h
  exact wordRank_injective m i (Fin.ext h)

instance instPartialOrderWord (m : ℕ) : PartialOrder (Word m) where
  le := wordLE m
  le_refl x := by
    exact (wordLE_iff_ranks m x x).2 fun _ => le_rfl
  le_trans x y z hxy hyz := by
    exact (wordLE_iff_ranks m x z).2 fun i =>
      le_trans ((wordLE_iff_ranks m x y).1 hxy i) ((wordLE_iff_ranks m y z).1 hyz i)
  le_antisymm x y hxy hyx := by
    exact wordRank_injective m 0
      (le_antisymm ((wordLE_iff_ranks m x y).1 hxy 0) ((wordLE_iff_ranks m y x).1 hyx 0))

instance instDecidableLEWord (m : ℕ) : DecidableRel ((· ≤ ·) : Word m → Word m → Prop) :=
  instDecidableWordLE m

end D5.S3.Combinatorics.Poset.AtlasThickness
