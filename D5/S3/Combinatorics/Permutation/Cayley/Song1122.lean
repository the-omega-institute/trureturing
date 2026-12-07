/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1122
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1122
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Maximum deletion and an all-length counting recurrence for 1122 avoidance. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation
import all D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Maximum deletion for 1122-avoiding Cayley words

The 1122 component of Sebastian Song's Problem 10.2, arXiv:2612.04388v1.
A set of surviving positions determines the insertion gaps and their multiplicities.
-/

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1122

open MaximumAvoidanceRefutation
open scoped BigOperators
set_option autoImplicit false

private theorem contains_iff {n k : ℕ} (w : Fin n → Fin k) :
    Contains p1122.2.1 w ↔
      ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a = w b ∧ w b < w c ∧ w c = w d := by
  constructor
  · rintro ⟨pos, hpos, h⟩
    exact ⟨pos 0, pos 1, pos 2, pos 3, hpos (by decide), hpos (by decide),
      hpos (by decide), (h 0 1 (by decide)).2.mpr rfl,
      (h 1 2 (by decide)).1.mpr (by decide), (h 2 3 (by decide)).2.mpr rfl⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, he, hl, hf⟩
    refine ⟨![a, b, c, d], ?_, ?_⟩
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j <;> (simp [p1122] at *; all_goals grind)

private def HasRepeat {n k : ℕ} (w : Fin n → Fin k) (b : ℕ) : Prop :=
  ∃ i j : Fin n, i < j ∧ (j : ℕ) < b ∧ w i = w j

/-- Index of the first repeat, with the length as sentinel on distinct words. -/
public noncomputable def distinctPrefix {n k : ℕ} (w : Fin n → Fin k) : ℕ := by
  classical
  exact Nat.find (show ∃ d, d = n ∨ ∃ i j : Fin n, i < j ∧ (j : ℕ) = d ∧ w i = w j
    from ⟨n, Or.inl rfl⟩)

private theorem distinctPrefix_le {n k : ℕ} (w : Fin n → Fin k) : distinctPrefix w ≤ n := by
  classical
  unfold distinctPrefix
  exact Nat.find_min' _ (Or.inl rfl)

private theorem repeat_iff {n k b : ℕ} (w : Fin n → Fin k) (hb : b ≤ n) :
    HasRepeat w b ↔ distinctPrefix w < b := by
  classical
  unfold distinctPrefix
  constructor
  · rintro ⟨i, j, hij, hj, he⟩
    exact lt_of_le_of_lt (Nat.find_min' _ (Or.inr ⟨i, j, hij, rfl, he⟩)) hj
  · intro h
    rcases Nat.find_spec (show ∃ d, d = n ∨ ∃ i j : Fin n, i < j ∧ (j : ℕ) = d ∧ w i = w j
        from ⟨n, Or.inl rfl⟩) with hn | ⟨i, j, hij, hj, he⟩
    · omega
    · exact ⟨i, j, hij, by omega, he⟩

/-- The increasing enumeration of the positions not occupied by the maximum. -/
private noncomputable def oldOrder {n : ℕ} (s : Finset (Fin n)) : Fin s.card ≃o s :=
  s.orderIsoOfFin rfl

private noncomputable def oldPos {n : ℕ} (s : Finset (Fin n)) : Fin s.card ↪o Fin n :=
  s.orderEmbOfFin rfl

private theorem oldPos_mem {n : ℕ} (s : Finset (Fin n)) (i : Fin s.card) :
    oldPos s i ∈ s := Finset.orderEmbOfFin_mem _ _ _

private theorem exists_oldPos {n : ℕ} {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    ∃ j, oldPos s j = i := ⟨(oldOrder s).symm ⟨i, hi⟩,
      congrArg Subtype.val ((oldOrder s).apply_symm_apply ⟨i, hi⟩)⟩

/-- The first old repeat occurs strictly before position `b`. -/
private noncomputable def oldRepeatBefore {n : ℕ} (s : Finset (Fin n))
    (d b : ℕ) : Prop :=
  ∃ i : Fin s.card, (i : ℕ) = d ∧ (oldPos s i : ℕ) < b

/-- No two inserted maxima follow the first old repeat. -/
public noncomputable def legal {n : ℕ} (s : Finset (Fin n)) (d : ℕ) : Prop :=
  ∀ a b : Fin n, a ∉ s → b ∉ s → a < b → ¬ oldRepeatBefore s d a

private theorem oldRepeatBefore_iff {n k : ℕ} (s : Finset (Fin n))
    (w : Fin s.card → Fin k) (b : ℕ) :
    oldRepeatBefore s (distinctPrefix w) b ↔
      ∃ i j : Fin s.card, i < j ∧ (oldPos s j : ℕ) < b ∧ w i = w j := by
  constructor
  · rintro ⟨j, hj, hb⟩
    have hr : HasRepeat w ((j : ℕ) + 1) :=
      (repeat_iff w (show (j : ℕ) + 1 ≤ s.card from j.isLt)).mpr (by omega)
    obtain ⟨i, l, hil, hl, he⟩ := hr
    have hlj : l ≤ j := by
      change (l : ℕ) ≤ (j : ℕ)
      omega
    exact ⟨i, l, hil, lt_of_le_of_lt ((oldPos s).monotone hlj) hb, he⟩
  · rintro ⟨i, j, hij, hb, he⟩
    have hd : distinctPrefix w < (j : ℕ) + 1 :=
      (repeat_iff w (show (j : ℕ) + 1 ≤ s.card from j.isLt)).mp
        ⟨i, j, hij, Nat.lt_succ_self _, he⟩
    let d : Fin s.card := ⟨distinctPrefix w, by omega⟩
    have hdj : d ≤ j := by
      change distinctPrefix w ≤ (j : ℕ)
      omega
    exact ⟨d, rfl, lt_of_le_of_lt ((oldPos s).monotone hdj) hb⟩

/-- Put the smaller letters in the chosen positions and the maximum everywhere else. -/
noncomputable def reconstruct {n k : ℕ} (s : Finset (Fin n))
    (w : Fin s.card → Fin k) (i : Fin n) : Fin (k + 1) :=
  if hi : i ∈ s then (w ((oldOrder s).symm ⟨i, hi⟩)).castSucc else Fin.last k

private theorem reconstruct_old {n k : ℕ} (s : Finset (Fin n)) (w : Fin s.card → Fin k)
    (i : Fin s.card) : reconstruct s w (oldPos s i) = (w i).castSucc := by
  rw [reconstruct, dite_eq_left (oldPos_mem s i)]
  have h : (⟨oldPos s i, oldPos_mem s i⟩ : s) = oldOrder s i := rfl
  rw [h, OrderIso.symm_apply_apply]

private theorem reconstruct_max {n k : ℕ} (s : Finset (Fin n)) (w : Fin s.card → Fin k)
    {i : Fin n} (hi : i ∉ s) : reconstruct s w i = Fin.last k := dite_eq_right hi

private theorem reconstruct_ne_last_iff {n k : ℕ} (s : Finset (Fin n))
    (w : Fin s.card → Fin k) (i : Fin n) : reconstruct s w i ≠ Fin.last k ↔ i ∈ s := by
  by_cases hi : i ∈ s
  · simp [reconstruct, hi, Fin.castSucc_ne_last]
  · simp [reconstruct, hi]

private theorem reconstruct_eq_iff {n k : ℕ} (s : Finset (Fin n))
    (w : Fin s.card → Fin k) (i j : Fin n) :
    reconstruct s w i = reconstruct s w j ↔
      (i ∉ s ∧ j ∉ s) ∨ ∃ a b, oldPos s a = i ∧ oldPos s b = j ∧ w a = w b := by
  by_cases hi : i ∈ s
  · obtain ⟨a, rfl⟩ := exists_oldPos hi
    by_cases hj : j ∈ s
    · obtain ⟨b, rfl⟩ := exists_oldPos hj
      simp [reconstruct_old, oldPos_mem, (oldPos s).injective.eq_iff]
    · simp only [reconstruct_old, reconstruct_max s w hj, Fin.castSucc_ne_last, hi,
        not_true_eq_false, false_and, false_or, false_iff]
      rintro ⟨a', b, _, hb, _⟩
      exact hj (hb ▸ oldPos_mem s b)
  · by_cases hj : j ∈ s
    · obtain ⟨b, rfl⟩ := exists_oldPos hj
      simp only [reconstruct_old, reconstruct_max s w hi, Ne.symm (Fin.castSucc_ne_last _),
        hi, hj, not_false_eq_true, not_true_eq_false, and_false, false_or, false_iff]
      rintro ⟨a, b', ha, _, _⟩
      exact hi (ha ▸ oldPos_mem s a)
    · simp [reconstruct_max s w hi, reconstruct_max s w hj, hi, hj]

/-- Reconstruction preserves 1122 avoidance precisely when the reduced word avoids
1122 and the positions chosen for the maximum obey the first-repeat rule. -/
theorem reconstruct_avoids_iff {n k : ℕ} (s : Finset (Fin n))
    (w : Fin s.card → Fin k) :
    ¬ Contains p1122.2.1 (reconstruct s w) ↔
      (¬ Contains p1122.2.1 w) ∧ legal s (distinctPrefix w) := by
  simp only [contains_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, c, d, hab, hbc, hcd, he, hl, hf⟩
      exact h ⟨oldPos s a, oldPos s b, oldPos s c, oldPos s d,
        (oldPos s).strictMono hab, (oldPos s).strictMono hbc, (oldPos s).strictMono hcd,
        by simp [reconstruct_old, he], by simpa [reconstruct_old] using hl,
        by simp [reconstruct_old, hf]⟩
    · intro c d hc hd hcd hr
      obtain ⟨a, b, hab, hbc, he⟩ := (oldRepeatBefore_iff s w c).mp hr
      exact h ⟨oldPos s a, oldPos s b, c, d, (oldPos s).strictMono hab, hbc, hcd,
        by simp [reconstruct_old, he], by simp [reconstruct_old, reconstruct_max s w hc],
        by rw [reconstruct_max s w hc, reconstruct_max s w hd]⟩
  · rintro ⟨havoid, hlegal⟩ ⟨a, b, c, d, hab, hbc, hcd, he, hl, hf⟩
    rcases (reconstruct_eq_iff s w a b).mp he with ⟨_, hb⟩ | ⟨i, j, rfl, rfl, hij⟩
    · rw [reconstruct_max s w hb] at hl
      exact (not_lt_of_ge (Fin.le_last _)) hl
    · rcases (reconstruct_eq_iff s w c d).mp hf with ⟨hc, hd⟩ | ⟨l, r, rfl, rfl, hlr⟩
      · apply hlegal c d hc hd hcd
        exact (oldRepeatBefore_iff s w c).mpr ⟨i, j, (oldPos s).lt_iff_lt.mp hab, hbc, hij⟩
      · exact havoid ⟨i, j, l, r, (oldPos s).lt_iff_lt.mp hab,
          (oldPos s).lt_iff_lt.mp hbc, (oldPos s).lt_iff_lt.mp hcd, hij,
          by simpa [reconstruct_old] using hl, hlr⟩


private noncomputable def kept {n k : ℕ} (w : Fin n → Fin (k + 1)) : Finset (Fin n) :=
  open Classical in Finset.univ.filter fun i => w i ≠ Fin.last k

private theorem mem_kept {n k : ℕ} (w : Fin n → Fin (k + 1)) (i : Fin n) :
    i ∈ kept w ↔ w i ≠ Fin.last k := by
  classical
  simp [kept]

private noncomputable def readOld {n k : ℕ} (s : Finset (Fin n)) (w : Fin n → Fin (k + 1))
    (h : ∀ i ∈ s, w i ≠ Fin.last k) (i : Fin s.card) : Fin k :=
  (w (oldPos s i)).castPred (h _ (oldPos_mem s i))

private noncomputable def wordSplit (n k : ℕ) :
    (Fin n → Fin (k + 1)) ≃ Σ s : Finset (Fin n), Fin s.card → Fin k where
  toFun w := ⟨kept w, readOld (kept w) w fun i hi => (mem_kept w i).mp hi⟩
  invFun x := reconstruct x.1 x.2
  left_inv w := by
    funext i
    dsimp only
    by_cases hi : i ∈ kept w
    · obtain ⟨j, rfl⟩ := exists_oldPos hi
      rw [reconstruct_old, readOld, Fin.castSucc_castPred]
    · rw [reconstruct_max _ _ hi]
      exact (not_not.mp (fun hn => hi ((mem_kept w i).mpr hn))).symm
  right_inv := by
    rintro ⟨s, w⟩
    have hs : kept (reconstruct s w) = s := by
      ext i
      exact (mem_kept _ i).trans (reconstruct_ne_last_iff s w i)
    apply Sigma.ext hs
    have hread : ∀ t (h : ∀ i ∈ t, reconstruct s w i ≠ Fin.last k), t = s →
        HEq (readOld t (reconstruct s w) h) w := by
      rintro t h rfl
      apply heq_of_eq
      funext j
      simp [readOld, reconstruct_old, Fin.castPred_castSucc]
    exact hread (kept (reconstruct s w)) (fun i hi => (mem_kept _ i).mp hi) hs

private theorem reconstruct_surjective_iff {n k : ℕ} (s : Finset (Fin n))
    (w : Fin s.card → Fin k) :
    Function.Surjective (reconstruct s w) ↔ s ≠ Finset.univ ∧ Function.Surjective w := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h (Fin.last k)
    refine ⟨fun hs => (reconstruct_ne_last_iff s w i).mpr (hs ▸ Finset.mem_univ i) hi, ?_⟩
    intro b
    obtain ⟨j, hj⟩ := h b.castSucc
    have hjs : j ∈ s := (reconstruct_ne_last_iff s w j).mp (hj ▸ Fin.castSucc_ne_last b)
    obtain ⟨a, rfl⟩ := exists_oldPos hjs
    rw [reconstruct_old] at hj
    exact ⟨a, Fin.castSucc_injective _ hj⟩
  · rintro ⟨hs, hw⟩ b
    rcases b.eq_castSucc_or_eq_last with ⟨a, rfl⟩ | rfl
    · obtain ⟨i, rfl⟩ := hw a
      exact ⟨oldPos s i, reconstruct_old s w i⟩
    · have h : ∃ i, i ∉ s := by
        by_contra! h
        exact hs (Finset.eq_univ_iff_forall.mpr h)
      obtain ⟨i, hi⟩ := h
      exact ⟨i, reconstruct_max s w hi⟩

/-- Ranked word with 1122 avoidance. -/
abbrev AvoidRank (n k : ℕ) :=
  {w : Fin n → Fin k // Function.Surjective w ∧ ¬ Contains p1122.2.1 w}

/-- Legal reconstructions of rank `k+1`, parameterized by the surviving positions
and by the smaller ranked avoider. -/
abbrev Decomposition (n k : ℕ) :=
  Σ s : Finset (Fin n), {w : AvoidRank s.card k //
    s ≠ Finset.univ ∧ legal s (distinctPrefix w.1)}

private def validDecomposition {n k : ℕ}
    (x : Σ s : Finset (Fin n), Fin s.card → Fin k) : Prop :=
  x.1 ≠ Finset.univ ∧ Function.Surjective x.2 ∧
    (¬ Contains p1122.2.1 x.2) ∧ legal x.1 (distinctPrefix x.2)

private def packDecomposition (n k : ℕ) :
    {x // @validDecomposition n k x} ≃ Decomposition n k where
  toFun := fun ⟨⟨s, w⟩, hs, hsurj, ha, hl⟩ => ⟨s, ⟨w, hsurj, ha⟩, hs, hl⟩
  invFun := fun ⟨s, w, hs, hl⟩ => ⟨⟨s, w.1⟩, hs, w.2.1, w.2.2, hl⟩
  left_inv := by rintro ⟨⟨s, w⟩, _⟩; rfl
  right_inv := by rintro ⟨s, ⟨⟨w, _⟩, _⟩⟩; rfl

/-- The canonical inverse is maximum deletion. -/
noncomputable def maximumDeletion (n k : ℕ) :
    AvoidRank n (k + 1) ≃ Decomposition n k :=
  (Equiv.subtypeEquiv (wordSplit n k) (by
    intro w
    let x := wordSplit n k w
    have hx : reconstruct x.1 x.2 = w := (wordSplit n k).symm_apply_apply w
    change (Function.Surjective w ∧ ¬ Contains p1122.2.1 w) ↔ validDecomposition x
    rw [← hx, reconstruct_surjective_iff, reconstruct_avoids_iff]
    simp only [validDecomposition, and_assoc])).trans (packDecomposition n k)

private def MaxRepeatBefore {n : ℕ} (s : Finset (Fin n)) (b : ℕ) : Prop :=
  ∃ i j : Fin n, i < j ∧ (j : ℕ) < b ∧ i ∉ s ∧ j ∉ s

/-- The reconstructed word has first repeat at `e` (with length as sentinel). -/
private noncomputable def resultingPrefix {n : ℕ} (s : Finset (Fin n))
    (d e : ℕ) : Prop :=
  ∀ b : Fin (n + 1), (oldRepeatBefore s d b ∨ MaxRepeatBefore s b) ↔ e < b

private theorem resultingPrefix_iff {n k : ℕ} (s : Finset (Fin n))
    (w : Fin s.card → Fin k) (e : ℕ) (he : e ≤ n) :
    resultingPrefix s (distinctPrefix w) e ↔ distinctPrefix (reconstruct s w) = e := by
  have hb (b : Fin (n + 1)) : (oldRepeatBefore s (distinctPrefix w) b ∨ MaxRepeatBefore s b) ↔
      distinctPrefix (reconstruct s w) < b := by
    rw [← repeat_iff _ (Nat.le_of_lt_succ b.isLt), oldRepeatBefore_iff]
    constructor
    · rintro (⟨i, j, hij, hj, hw⟩ | ⟨i, j, hij, hj, hi, hj'⟩)
      · exact ⟨oldPos s i, oldPos s j, (oldPos s).strictMono hij, hj,
          (reconstruct_eq_iff s w _ _).mpr (Or.inr ⟨i, j, rfl, rfl, hw⟩)⟩
      · exact ⟨i, j, hij, hj, (reconstruct_eq_iff s w _ _).mpr (Or.inl ⟨hi, hj'⟩)⟩
    · rintro ⟨a, b, hab, hb, hw⟩
      rcases (reconstruct_eq_iff s w a b).mp hw with ⟨ha, hb'⟩ | ⟨i, j, rfl, rfl, h⟩
      · exact Or.inr ⟨a, b, hab, hb, ha, hb'⟩
      · exact Or.inl ⟨i, j, (oldPos s).lt_iff_lt.mp hab, hb, h⟩
  constructor
  · intro h
    have hd := distinctPrefix_le (reconstruct s w)
    have hi := (hb ⟨e, Nat.lt_succ_of_le he⟩).symm.trans (h ⟨e, Nat.lt_succ_of_le he⟩)
    have hj := (hb ⟨_, Nat.lt_succ_of_le hd⟩).symm.trans (h ⟨_, Nat.lt_succ_of_le hd⟩)
    exact le_antisymm (Nat.le_of_not_gt (fun hh => Nat.lt_irrefl _ (hj.mpr hh)))
      (Nat.le_of_not_gt (fun hh => Nat.lt_irrefl _ (hi.mp hh)))
  · intro h b
    simpa only [h] using hb b

/-- The 1122 avoiders, summed over their exact maximum. -/
abbrev Avoid (n : ℕ) := Σ k : ℕ, AvoidRank n k

private def avoidEquivFinset (n : ℕ) : Avoid n ≃ ↥(avoiders n p1122) where
  toFun := fun ⟨k, w⟩ => ⟨⟨k, w.1⟩, (mem_avoiders p1122 ⟨k, w.1⟩).mpr w.2⟩
  invFun := fun ⟨⟨k, w⟩, h⟩ => ⟨k, w, (mem_avoiders p1122 ⟨k, w⟩).mp h⟩
  left_inv := by rintro ⟨k, w, hw⟩; rfl
  right_inv := by rintro ⟨⟨k, w⟩, hw⟩; rfl

private instance (n : ℕ) : Finite (Avoid n) :=
  Finite.of_equiv _ (avoidEquivFinset n).symm

private abbrev WithPrefix (n e : ℕ) :=
  {w : Avoid n // distinctPrefix w.2.1 = e}

/-- The number of length-`n` avoiders with distinct-prefix length `e`. -/
public noncomputable def count (n e : ℕ) : ℕ := Nat.card (WithPrefix n e)

private abbrev Insertions (n m d e : ℕ) :=
  {s : Finset (Fin n) // s.card = m ∧ legal s d ∧ resultingPrefix s d e}

/-- The number of position sets giving the indicated prefix transition.
Its inputs are lengths and it is independent of the reduced word and its alphabet. -/
public noncomputable def insertionCount (n m d e : ℕ) : ℕ :=
  Nat.card (Insertions n m d e)

private def unrank {n : ℕ} (w : Avoid (n + 1)) : ℕ := w.1 - 1

private theorem rank_positive {n : ℕ} (w : Avoid (n + 1)) : 0 < w.1 :=
  Nat.zero_lt_of_lt (w.2.1 0).isLt

private def restoreRank (n : ℕ) : (Σ k : ℕ, AvoidRank (n + 1) (k + 1)) ≃ Avoid (n + 1) where
  toFun := fun ⟨k, w⟩ => ⟨k + 1, w⟩
  invFun := fun w => ⟨unrank w, (Nat.sub_add_cancel (rank_positive w) ▸ w.2 :
    AvoidRank (n + 1) (unrank w + 1))⟩
  left_inv := by rintro ⟨k, w⟩; rfl
  right_inv := by
    rintro ⟨k, w⟩
    dsimp only [unrank]
    have hk : 0 < k := Nat.zero_lt_of_lt (w.1 0).isLt
    cases k with
    | zero => omega
    | succ k => rfl

private theorem card_lt_iff_proper {n : ℕ} (s : Finset (Fin n)) :
    s.card < n ↔ s ≠ Finset.univ := by
  simpa only [Fintype.card_fin] using s.card_lt_iff_ne_univ

private abbrev Reduced (n e : ℕ) :=
  Σ s : Finset (Fin n), {w : Avoid s.card // s.card < n ∧
    legal s (distinctPrefix w.2.1) ∧ resultingPrefix s (distinctPrefix w.2.1) e}

private noncomputable def refineReduced {n e : ℕ} (x : Reduced n e) :
    Σ m : Fin n, Σ d : Fin ((m : ℕ) + 1), WithPrefix m d × Insertions n m d e :=
  ⟨⟨x.1.card, x.2.2.1⟩,
    ⟨distinctPrefix x.2.1.2.1, Nat.lt_succ_of_le (distinctPrefix_le x.2.1.2.1)⟩,
    ⟨x.2.1, rfl⟩, ⟨x.1, rfl, x.2.2.2⟩⟩

private noncomputable def refineReducedEquiv (n e : ℕ) :
    Reduced n e ≃ Σ m : Fin n, Σ d : Fin ((m : ℕ) + 1), WithPrefix m d × Insertions n m d e :=
  Equiv.ofBijective refineReduced (by
    constructor
    · rintro ⟨s, w, hs, hl⟩ ⟨t, v, ht, hr⟩ eq
      have hst : s = t := congrArg (fun x => x.2.2.2.1) eq
      subst t
      have hwv : w = v := by
        have h := congrArg (fun x => (⟨x.1.1, x.2.2.1.1⟩ : Σ m : ℕ, Avoid m)) eq
        exact eq_of_heq ((Sigma.ext_iff.mp h).2)
      subst v
      rfl
    · rintro ⟨⟨m, hm⟩, ⟨d, hd⟩, ⟨w, hw⟩, ⟨s, hsm, hl, hp⟩⟩
      dsimp only at hsm hw hl hp
      subst m
      subst d
      exact ⟨⟨s, w, hm, hl, hp⟩, rfl⟩)

private noncomputable def splitRefined (n e k : ℕ) (he : e ≤ n) :
    {w : AvoidRank n (k + 1) // distinctPrefix w.1 = e} ≃
    Σ s : Finset (Fin n), {w : AvoidRank s.card k // s.card < n ∧
      legal s (distinctPrefix w.1) ∧ resultingPrefix s (distinctPrefix w.1) e} :=
  (Equiv.subtypeEquiv (q := fun x => resultingPrefix x.1 (distinctPrefix x.2.1.1) e)
    (maximumDeletion n k) (by
    intro w
    let x := maximumDeletion n k w
    have hw : reconstruct x.1 x.2.1.1 = w.1 := (wordSplit n k).symm_apply_apply w.1
    exact hw ▸ (resultingPrefix_iff x.1 x.2.1.1 e he).symm)).trans
      { toFun := fun ⟨⟨s, w, hs, hl⟩, h⟩ => ⟨s, w, (card_lt_iff_proper s).mpr hs, hl, h⟩
        invFun := fun ⟨s, w, hs, hl, h⟩ => ⟨⟨s, w, (card_lt_iff_proper s).mp hs, hl⟩, h⟩
        left_inv := by rintro ⟨⟨s, w, hs, hl⟩, h⟩; rfl
        right_inv := by rintro ⟨s, w, hs, hl, h⟩; rfl }

private def commuteReduced (n e : ℕ) :
    (Σ k : ℕ, Σ s : Finset (Fin n), {w : AvoidRank s.card k // s.card < n ∧
      legal s (distinctPrefix w.1) ∧ resultingPrefix s (distinctPrefix w.1) e}) ≃ Reduced n e where
  toFun := fun ⟨k, s, w, h⟩ => ⟨s, ⟨k, w⟩, h⟩
  invFun := fun ⟨s, ⟨k, w⟩, h⟩ => ⟨k, s, w, h⟩
  left_inv := by rintro ⟨k, s, w, h⟩; rfl
  right_inv := by rintro ⟨s, ⟨k, w⟩, h⟩; rfl

/-- A closed recurrence at every positive length, with a length-only insertion kernel. -/
public theorem count_succ (n : ℕ) (e : Fin (n + 2)) :
    count (n + 1) e = ∑ m : Fin (n + 1), ∑ d : Fin ((m : ℕ) + 1),
      count m d * insertionCount (n + 1) m d e := by
  let equiv : WithPrefix (n + 1) e ≃ _ :=
    ((Equiv.subtypeEquiv (q := fun x => distinctPrefix x.2.1 = e) (restoreRank n).symm (by
      rintro ⟨k, w⟩
      cases k with
      | zero => exact (w.1 0).elim0
      | succ k => rfl)).trans
      { toFun := fun ⟨⟨k, w⟩, h⟩ => ⟨k, w, h⟩
        invFun := fun ⟨k, w, h⟩ => ⟨⟨k, w⟩, h⟩
        left_inv := by rintro ⟨⟨k, w⟩, h⟩; rfl
        right_inv := by rintro ⟨k, w, h⟩; rfl }).trans
    ((Equiv.sigmaCongrRight fun k => splitRefined (n + 1) e k (Nat.le_of_lt_succ e.isLt)).trans
      ((commuteReduced (n + 1) e).trans (refineReducedEquiv (n + 1) e)))
  classical
  let (m : Fin (n + 1)) (d : Fin ((m : ℕ) + 1)) : Fintype (WithPrefix m d) :=
    Fintype.ofFinite _
  let (m : Fin (n + 1)) (d : Fin ((m : ℕ) + 1)) : Fintype (Insertions (n + 1) m d e) :=
    Fintype.ofFinite _
  unfold count insertionCount
  rw [Nat.card_congr equiv, Nat.card_sigma]
  simp_rw [Nat.card_sigma, Nat.card_prod]

private def avoidCountEquiv (n : ℕ) : Avoid n ≃
    {w : Σ k : ℕ, Fin n → Fin k // Function.Surjective w.2 ∧ ¬ Contains p1122.2.1 w.2} where
  toFun := fun ⟨k, w, h⟩ => ⟨⟨k, w⟩, h⟩
  invFun := fun ⟨⟨k, w⟩, h⟩ => ⟨k, w, h⟩
  left_inv := by rintro ⟨k, w, h⟩; rfl
  right_inv := by rintro ⟨⟨k, w⟩, h⟩; rfl

/-- Summing the prefix states recovers the published Cayley avoider count. -/
theorem avoiderCount_eq_sum_count (n : ℕ) :
    avoiderCount n p1122 = ∑ e : Fin (n + 1), count n e := by
  let prefixIndex (w : Avoid n) : Fin (n + 1) :=
    ⟨distinctPrefix w.2.1, Nat.lt_succ_of_le (distinctPrefix_le _)⟩
  let e : (Σ e : Fin (n + 1), WithPrefix n e) ≃ Avoid n :=
    (Equiv.sigmaCongrRight (fun d => Equiv.subtypeEquivRight fun w =>
      by simp only [prefixIndex, Fin.ext_iff])).trans (Equiv.sigmaFiberEquiv prefixIndex)
  exact (Nat.card_congr ((avoidCountEquiv n).symm.trans e.symm)).trans Nat.card_sigma
end D5.S3.Combinatorics.Permutation.Cayley.Song1122
