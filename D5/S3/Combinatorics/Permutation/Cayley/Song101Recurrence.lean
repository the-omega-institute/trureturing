/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song101Recurrence
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song101Recurrence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The 1112 recurrence and graded count agreement with the independently counted 1121 avoiders. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.Song101Last
public import D5.S3.Combinatorics.Permutation.Cayley.Song101Minimum
import all D5.S3.Combinatorics.Permutation.Cayley.Song1015
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Three-term recurrence by peeling the first earlier block

When the last letter is the minimum, the earlier-position set is empty.
Otherwise its first block has size one or two and occupies only old positions.
-/

namespace D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence

open MaximumAvoidanceRefutation Song101Last Song101Minimum Finset
open scoped BigOperators
set_option autoImplicit false

private theorem min1112_pattern : word1112 =
    Song1015.peakPattern 3 0 := by
  funext i
  fin_cases i <;> decide

private theorem assembled_avoids_iff {p s k : ℕ} (hs : s ≤ 2)
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k) :
    ¬ Contains pattern1112.2.1 (Song1015.assemble mask v) ↔
      ¬ Contains pattern1112.2.1 v := by
  change ¬ Contains word1112 (Song1015.assemble mask v) ↔ ¬ Contains word1112 v
  rw [min1112_pattern, Song1015.assemble_avoids_iff (m := 3) (l := 0) (by decide)]
  unfold Song1015.Legal
  exact ⟨And.left, fun h => ⟨h, fun hbad => False.elim (by omega)⟩⟩

private abbrev MinPositions {N k : ℕ} (w : Avoid1112 N (k+1)) : Finset (Fin N) :=
  Song1015.minimumPositions w.val.val

private abbrev EarlierMin {N k : ℕ} (M : Fin N) :=
  {w : Avoid1112 N (k+1) // w.val.val M ≠ 0}

private theorem earlier_min_sizes {n k : ℕ} (w : EarlierMin (k := k) (Fin.last n)) :
    (MinPositions w.val).card = 1 ∨ (MinPositions w.val).card = 2 := by
  have hpos : 0 < (MinPositions w.val).card := by
    obtain ⟨i, hi⟩ := w.val.val.prop 0
    exact card_pos.mpr ⟨i, (Song1015.mem_minimumPositions _ _).mpr hi⟩
  suffices hle : (MinPositions w.val).card ≤ 2 by omega
  by_contra hn
  let S := MinPositions w.val
  have hS : 3 ≤ S.card := by change ¬ S.card ≤ 2 at hn; omega
  let e := S.orderEmbOfFin rfl
  let a : Fin S.card := ⟨0, by omega⟩
  let b : Fin S.card := ⟨1, by omega⟩
  let c : Fin S.card := ⟨2, by omega⟩
  have h0 (i : Fin S.card) : w.val.val.val (e i) = 0 :=
    (Song1015.mem_minimumPositions _ _).mp (S.orderEmbOfFin_mem rfl i)
  apply w.val.prop
  apply (contains_1112_iff _).mpr
  refine ⟨e a, e b, e c, Fin.last n, e.strictMono (show 0 < 1 by decide),
    e.strictMono (show 1 < 2 by decide), ?_, (h0 a).trans (h0 b).symm,
    (h0 b).trans (h0 c).symm, ?_⟩
  · exact lt_of_le_of_ne (Fin.le_last _) (fun h => w.prop ((congrArg w.val.val.val h).symm.trans (h0 c)))
  · rw [h0 c]
    exact lt_of_le_of_ne (Fin.zero_le _) (Ne.symm w.prop)

private abbrev MasksOff {N : ℕ} (s : ℕ) (M : Fin N) :=
  {S : Set.powersetCard (Fin N) s // M ∉ S.val}

private noncomputable def earlierMinFiber {p s k : ℕ} (hs : 0 < s) (h2 : s ≤ 2)
    (M : Fin (p+s)) : {w : EarlierMin (k := k) M // (MinPositions w.val).card = s} ≃
      Avoid1112 p k × MasksOff s M where
  toFun w := by
    let mask : Set.powersetCard (Fin (p+s)) s := ⟨MinPositions w.val.val, w.prop⟩
    let v := Song1015.readKept mask w.val.val.val.val rfl
    have hw := Song1015.assemble_readKept mask w.val.val.val.val rfl
    refine ⟨⟨⟨v, (Song1015.assemble_surj_iff hs _ _).mp (hw.symm ▸ w.val.val.val.prop)⟩,
      (assembled_avoids_iff h2 _ _).mp (hw.symm ▸ w.val.val.prop)⟩, mask, ?_⟩
    exact fun h => w.val.prop ((Song1015.mem_minimumPositions _ _).mp h)
  invFun X := by
    let mask := X.2.val
    let v := X.1.val.val
    refine ⟨⟨⟨⟨Song1015.assemble mask v, (Song1015.assemble_surj_iff hs _ _).mpr X.1.val.prop⟩,
      (assembled_avoids_iff h2 _ _).mpr X.1.prop⟩, ?_⟩, ?_⟩
    · exact fun h => X.2.prop ((Song1015.assemble_zero_iff mask v M).mp h)
    · exact (congrArg card (Song1015.minimumPositions_assemble _ _)).trans mask.prop
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    let mask : Set.powersetCard (Fin (p+s)) s := ⟨MinPositions w.val.val, w.prop⟩
    exact Song1015.assemble_readKept mask w.val.val.val.val rfl
  right_inv X := by
    rcases X with ⟨v, mask⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      let w := Song1015.assemble mask.val v.val.val
      have hread (q : Set.powersetCard (Fin (p+s)) s)
          (hq : Song1015.minimumPositions w = q.val) :
          Song1015.readKept q w hq = v.val.val := by
        have he : q = mask.val :=
          Subtype.ext (hq.symm.trans (Song1015.minimumPositions_assemble _ _))
        subst q
        exact Song1015.readKept_assemble _ _
      exact hread _ rfl
    · apply Subtype.ext
      apply Subtype.ext
      exact Song1015.minimumPositions_assemble _ _

private noncomputable def splitEarlierMin (n k : ℕ) :
    EarlierMin (k := k) (Fin.last (n+1)) ≃
      (Avoid1112 (n+1) k × MasksOff 1 (Fin.last (n+1))) ⊕
      (Avoid1112 n k × MasksOff 2 (Fin.last (n+1))) := by
  classical
  refine (Equiv.sumCompl (fun w : EarlierMin (k := k) (Fin.last (n+1)) =>
    (MinPositions w.val).card = 1)).symm.trans ?_
  refine Equiv.sumCongr (earlierMinFiber (p := n+1) (s := 1) (by decide) (by decide) _) ?_
  exact (Equiv.subtypeEquivRight fun w => ⟨fun h => (earlier_min_sizes w).resolve_left h,
    fun h₁ h₂ => by omega⟩).trans (earlierMinFiber (p := n) (s := 2) (by decide) (by decide) _)

private theorem card_masks_off (n s : ℕ) :
    Nat.card (MasksOff s (Fin.last n)) = n.choose s := by
  classical
  let U := (univ : Finset (Fin (n+1))).erase (Fin.last n)
  have hU : U.card = n := by simp [U, card_erase_of_mem]
  have hc : (U.powersetCard s).card = n.choose s := by rw [card_powersetCard, hU]
  rw [← hc, ← Fintype.card_coe (U.powersetCard s), ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact
    { toFun := fun ⟨S, hlast⟩ => ⟨S.val, mem_powersetCard.mpr
        ⟨fun x hx => mem_erase.mpr ⟨fun h => hlast (h ▸ hx), mem_univ x⟩, S.prop⟩⟩
      invFun := fun ⟨S, hS⟩ => ⟨⟨S, (mem_powersetCard.mp hS).2⟩,
        fun hx => ne_of_mem_erase ((mem_powersetCard.mp hS).1 hx) rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem count_earlier_min (n k : ℕ) :
    Nat.card (EarlierMin (k := k) (Fin.last (n+1))) =
      (n+1) * count1112 (n+1) k + (n+1).choose 2 * count1112 n k := by
  classical
  rw [Nat.card_congr (splitEarlierMin n k), Nat.card_sum, Nat.card_prod, Nat.card_prod,
    card_masks_off, card_masks_off, Nat.choose_one_right]
  simp only [count1112, mul_comm]

private theorem card_zero_prefix (n k b : ℕ) :
    Nat.card (Parts n (0 : Fin (k+1)) b) = count1112 n (k+1-b) := by
  classical
  have h₀ : countSmall 0 0 = 1 := by
    let z : SmallWord 0 0 := ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩
    let : Unique (SmallWord 0 0) := ⟨⟨z⟩, fun w => by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact Fin.elim0 i⟩
    rw [countSmall, Nat.card_unique]
  have hS (S : Finset (Fin n)) (h : S ≠ ∅) : countSmall S.card 0 = 0 := by
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    let : IsEmpty (SmallWord S.card 0) :=
      ⟨fun w => Fin.elim0 (w.val.val ⟨0, hpos⟩)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  unfold Parts
  rw [Nat.card_sigma]
  simp only [Nat.card_prod, ← show ∀ j r, countSmall j r = Nat.card (SmallWord j r) from fun _ _ => rfl,
    ← show ∀ j r, count1112 j r = Nat.card (Avoid1112 j r) from fun _ _ => rfl, Fin.val_zero,
    card_compl, Fintype.card_fin]
  rw [sum_eq_single (∅ : Finset (Fin n))]
  · simp [h₀]
  · intro S _ h
    simp [hS S h]
  · simp

private theorem count_last_min (n k : ℕ) :
    Nat.card (AtLastRank (n := n) (0 : Fin (k+1))) =
      count1112 n k + count1112 n (k+1) := by
  let a : Fin (k+1) := 0
  let e := (splitLastBlock (n := n) a).trans (Equiv.sumCongr
    (lastPositionFiber a (Or.inr rfl)) (lastPositionFiber a (Or.inl rfl)))
  let : Finite (Parts n a (a.val+1)) :=
    Finite.of_equiv _ (lastPositionFiber a (Or.inr rfl))
  let : Finite (Parts n a a.val) :=
    Finite.of_equiv _ (lastPositionFiber a (Or.inl rfl))
  rw [Nat.card_congr e, Nat.card_sum, card_zero_prefix, card_zero_prefix]
  simp [a]

/-- Exact-maximum recurrence for 1112, obtained from the last-position split. -/
public theorem count1112_recurrence (n k : ℕ) :
    count1112 (n+2) (k+1) =
      count1112 (n+1) (k+1) + (n+2) * count1112 (n+1) k +
        (n+1).choose 2 * count1112 n k := by
  classical
  change Nat.card (Avoid1112 (n+2) (k+1)) = _
  rw [← Nat.card_congr (Equiv.sumCompl (fun w : Avoid1112 (n+2) (k+1) =>
    w.val.val (Fin.last (n+1)) = 0)), Nat.card_sum]
  change Nat.card (AtLastRank (n := n+1) (0 : Fin (k+1))) +
    Nat.card (EarlierMin (k := k) (Fin.last (n+1))) = _
  rw [count_last_min, count_earlier_min]
  conv_rhs =>
    rw [show n+2 = n+1+1 from rfl, Nat.add_mul, Nat.one_mul]
  omega

private theorem no_four_occurrence {n k a : ℕ} (hn : n < 4)
    (p : Fin 4 → Fin a) (w : Fin n → Fin k) : ¬ Contains p w := by
  rintro ⟨pos, hpos, _⟩
  have hc := Fintype.card_le_of_injective pos hpos.injective
  simp only [Fintype.card_fin] at hc
  omega

private noncomputable def short_equiv (n k : ℕ) (hn : n < 4) : Avoid1112 n k ≃ Song1015.Avoider 2 1 n k where
  toFun w := ⟨w.val, no_four_occurrence hn _ _⟩
  invFun w := ⟨w.val, no_four_occurrence hn _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem grade_zero_empty (n : ℕ) :
    count1112 (n+1) 0 = 0 ∧ count1121 (n+1) 0 = 0 := by
  let : IsEmpty (Avoid1112 (n+1) 0) := ⟨fun w => Fin.elim0 (w.val.val 0)⟩
  let : IsEmpty (Song1015.Avoider 2 1 (n+1) 0) := ⟨fun w => Fin.elim0 (w.val.val 0)⟩
  exact ⟨Nat.card_eq_zero.mpr (Or.inl inferInstance), Nat.card_eq_zero.mpr (Or.inl inferInstance)⟩

/-- Equality for every length and exact maximum obtained by the two recurrences. -/
public theorem exact_maximum_1112_eq_1121 (n k : ℕ) : count1112 n k = count1121 n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases n with _ | _ | n
    · exact Nat.card_congr (short_equiv 0 k (by decide))
    · exact Nat.card_congr (short_equiv 1 k (by decide))
    · cases k with
      | zero => exact (grade_zero_empty (n+1)).1.trans (grade_zero_empty (n+1)).2.symm
      | succ k =>
        rw [count1112_recurrence, count1121_recurrence,
          ih (n+1) (by omega) (k+1), ih (n+1) (by omega) k, ih n (by omega) k]

public theorem native_exact_maximum_1112_eq_1121 (n k : ℕ) :
    rankAvoiderCount n k pattern1112 = rankAvoiderCount n k pattern1121 := by
  rw [← count1112_eq_native, ← count1121_eq_native, exact_maximum_1112_eq_1121]

/-- The initial coefficients of the exact-maximum recurrence. -/
public theorem count1112_empty (k : ℕ) : count1112 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero =>
    let w : Avoid1112 0 0 := ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, no_four_occurrence (by decide) _ _⟩
    let : Unique (Avoid1112 0 0) := ⟨⟨w⟩, fun v => by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact Fin.elim0 i⟩
    exact Nat.card_unique
  | succ k =>
    let : IsEmpty (Avoid1112 0 (k+1)) :=
      ⟨fun w => by obtain ⟨i, _⟩ := w.val.prop 0; exact Fin.elim0 i⟩
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

public theorem count1112_single (k : ℕ) : count1112 1 k = if k = 1 then 1 else 0 := by
  rcases k with _ | _ | k
  · exact (grade_zero_empty 0).1
  · let w : Avoid1112 1 1 := ⟨⟨fun _ => 0, fun a => ⟨0, Subsingleton.elim _ _⟩⟩,
      no_four_occurrence (by decide) _ _⟩
    let : Unique (Avoid1112 1 1) := ⟨⟨w⟩, fun v => by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact Subsingleton.elim _ _⟩
    exact Nat.card_unique
  · let : IsEmpty (Avoid1112 1 (k+2)) :=
      ⟨fun w => by
        have h := Fintype.card_le_of_surjective _ w.val.prop
        simp only [Fintype.card_fin] at h
        omega⟩
    have h : k+2 ≠ 1 := by omega
    rw [ite_eq_right h]
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

end D5.S3.Combinatorics.Permutation.Cayley.Song101Recurrence
