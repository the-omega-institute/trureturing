/- GID: D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/IntervalThresholdObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Intervals]
   utility: none
   digest: Three one-axis extensions force membership changes in threshold covers. -/

import D5.S3.Combinatorics.Polycubes.IntervalRowFiber
/-! An order obstruction constructed from minimal winning rows. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction

open Finset
open D5.S3.Combinatorics.Polycubes.IntervalRowFiber

/-- An increasing subsequence has no more membership changes than the full row order. -/
theorem restrict_changes {n m : ℕ} (p : Fin (n + 1) → Bool)
    (rows : Fin (m + 1) ↪o Fin (n + 1)) :
    (changes (fun j (_ : Unit) => p (rows j)) ()).card ≤
      (changes (fun j (_ : Unit) => p j) ()).card := by
  classical
  let small := changes (fun j (_ : Unit) => p (rows j)) ()
  let big := changes (fun j (_ : Unit) => p j) ()
  have exists_edge (i : ↥small) :
      ∃ e : Fin n, (rows i.val.castSucc).val ≤ e.val ∧ e.val < (rows i.val.succ).val ∧ e ∈ big := by
    have hdiff : p (rows i.val.castSucc) ≠ p (rows i.val.succ) := (Finset.mem_filter.mp i.property).2
    have hle : rows i.val.castSucc ≤ rows i.val.succ :=
      rows.monotone (by exact Nat.le_succ _)
    let bit (j : ℕ) : ℤ :=
      if p ⟨min j n, Nat.lt_succ_of_le (min_le_right _ _)⟩ then 1 else 0
    have bit_at (j : Fin (n + 1)) : bit j.val = if p j then 1 else 0 := by
      simp [bit, min_eq_left (Nat.le_of_lt_succ j.isLt)]
    have hsum : (∑ j ∈ Ico (rows i.val.castSucc).val (rows i.val.succ).val,
        (bit (j + 1) - bit j)) ≠ 0 := by
      rw [Finset.sum_Ico_sub bit hle, bit_at, bit_at]
      revert hdiff
      cases p (rows i.val.castSucc) <;> cases p (rows i.val.succ) <;> decide
    obtain ⟨j, hj, hstep⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    obtain ⟨left, right⟩ := mem_Ico.mp hj
    let e : Fin n := ⟨j, right.trans_le (Nat.le_of_lt_succ (rows i.val.succ).isLt)⟩
    refine ⟨e, left, right, ?_⟩
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro equal
    apply hstep
    change bit e.succ.val - bit e.castSucc.val = 0
    change p e.castSucc = p e.succ at equal
    rw [bit_at, bit_at, equal, sub_self]
  choose edge hl hr hb using exists_edge
  have strict (i j : ↥small) (hij : i.val < j.val) : edge i < edge j := by
    have hle : i.val.succ ≤ j.val.castSucc := by
      exact Nat.succ_le_iff.mpr hij
    exact (hr i).trans_le ((show (rows i.val.succ).val ≤ (rows j.val.castSucc).val from
      rows.monotone hle).trans (hl j))
  have injective : Function.Injective edge := by
    intro i j h
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with lt | eq | lt
    · exact ((strict i j lt).ne h).elim
    · exact eq
    · exact (((strict j i lt).ne h.symm)).elim
  exact Finset.card_le_card_of_injective (f := fun i => (⟨edge i, hb i⟩ : ↥big))
    (fun _ _ h => injective (congrArg Subtype.val h))

private def threeNeighbor (row : Fin 4) (col : Fin 3) : Bool :=
  row = 3 || row.val = col.val

private theorem no_star_order :
    ¬ ∃ order : Equiv.Perm (Fin 4), ∀ col,
      (changes (fun row => threeNeighbor (order row)) col).card ≤ 2 := by
  decide

private theorem avoids_star {n : ℕ} {C : Type} (member : Fin (n + 1) → C → Bool)
    (p : Fin 4 ↪ Fin (n + 1)) (col : Fin 3 → C)
    (bound : ∀ j, (changes member (col j)).card ≤ 2)
    (bits : ∀ i j, member (p i) (col j) = threeNeighbor i j) : False := by
  classical
  let selected := Finset.univ.map p
  have hcard : selected.card = 4 := by simp [selected]
  let order := selected.orderEmbOfFin hcard
  let select := (Finset.equivMap p (Finset.univ : Finset (Fin 4)))
  let fromAll : Fin 4 ≃ ↥(Finset.univ : Finset (Fin 4)) :=
    ⟨fun i => ⟨i, mem_univ i⟩, Subtype.val, fun _ => rfl, fun _ => Subtype.ext rfl⟩
  let perm : Equiv.Perm (Fin 4) := (selected.orderIsoOfFin hcard).toEquiv.trans
    ((fromAll.trans select).symm)
  have same (i : Fin 4) : p (perm i) = order i := by
    have e : (fromAll.trans select) (perm i) = selected.orderIsoOfFin hcard i := by
      simp [perm]
    exact congrArg Subtype.val e
  apply no_star_order
  refine ⟨perm, fun j => ?_⟩
  have row_eq : (fun i => threeNeighbor (perm i) j) = fun i => member (order i) (col j) := by
    funext i
    rw [← same i, bits]
  have h₁ := restrict_changes (fun i => member i (col j)) order
  have row_match (i : Fin 4) : threeNeighbor (perm i) j = member (order i) (col j) :=
    congrFun row_eq i
  simpa only [changes, row_match] using h₁.trans (bound j)
section Threshold

variable {k n : ℕ}

/-- A set wins when its total weight meets the quota. -/
def winning (weights : Fin k → ℕ) (quota : ℕ) (S : Finset (Fin k)) : Prop :=
  quota ≤ ∑ i ∈ S, weights i

/-- A winning set is minimal when all of its proper subsets lose. -/
def minimalWinner (weights : Fin k → ℕ) (quota : ℕ) (S : Finset (Fin k)) : Prop :=
  winning weights quota S ∧ ∀ T ⊂ S, ¬ winning weights quota T

/-- Every winning finite coalition contains a minimal winner. -/
theorem minimal_inside {weights : Fin k → ℕ} {quota : ℕ} {S : Finset (Fin k)}
    (win : winning weights quota S) :
    ∃ T ⊆ S, minimalWinner weights quota T := by
  classical
  let candidates := S.powerset.filter (winning weights quota)
  have nonempty : candidates.Nonempty := ⟨S, by simp [candidates, win]⟩
  obtain ⟨T, ht, least⟩ := candidates.exists_min_image Finset.card nonempty
  have ht' : T ⊆ S ∧ winning weights quota T := by simpa [candidates] using ht
  refine ⟨T, ht'.1, ht'.2, fun U proper winner => ?_⟩
  have hu : U ∈ candidates := by simp [candidates, winner, proper.subset.trans ht'.1]
  exact (Finset.card_lt_card proper).not_ge (least U hu)

/-- If three distinct axes individually turn a losing set into a winner and a minimal
winner contains all three axes, at least one of their columns changes three or
more times in every complete listing of the minimal winners. -/
theorem threshold_three_extensions_obstruct_two_changes
    (weights : Fin k → ℕ) (quota : ℕ)
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner weights quota S ↔ ∃ i, rows i = S)
    (X M : Finset (Fin k)) (x : Fin 3 ↪ Fin k)
    (not_in : ∀ i, x i ∉ X) (in_M : ∀ i, x i ∈ M)
    (lose : ¬ winning weights quota X) (win : ∀ i, winning weights quota (insert (x i) X))
    (hM : minimalWinner weights quota M) :
    ∃ j : Fin 3, 2 < (changes (fun i c => decide (c ∈ rows i)) (x j)).card := by
  classical
  by_contra! bound
  have small (i : Fin 3) : ∃ S ⊆ insert (x i) X, minimalWinner weights quota S :=
    minimal_inside (win i)
  choose S contained minimal using small
  have contains (i : Fin 3) : x i ∈ S i := by
    by_contra h
    apply lose
    have sub : S i ⊆ X := by
      intro p hp
      rcases Finset.mem_insert.mp (contained i hp) with rfl | hp
      · exact (h hp).elim
      · exact hp
    exact (minimal i).1.trans
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  have hits (i j : Fin 3) : x j ∈ S i ↔ i = j := by
    constructor
    · intro hj
      rcases Finset.mem_insert.mp (contained i hj) with eq | bad
      · exact (x.injective eq).symm
      · exact (not_in j bad).elim
    · rintro rfl
      exact contains i
  have extRows (i : Fin 3) : ∃ t, rows t = S i := (complete (S i)).mp (minimal i)
  choose idx hidx using extRows
  obtain ⟨top, htop⟩ := (complete M).mp hM
  have idx_inj : Function.Injective idx := by
    intro i j eq
    apply (hits i j).mp
    have member : x j ∈ rows (idx j) := by rw [hidx]; exact contains j
    rw [← eq, hidx] at member
    exact member
  have idx_ne (i : Fin 3) : idx i ≠ top := by
    intro same
    let j : Fin 3 := i + 1
    have ne : i ≠ j := by
      fin_cases i <;> decide
    have member : x j ∈ rows top := by rw [htop]; exact in_M j
    rw [← same, hidx] at member
    exact ne ((hits i j).mp member)
  let selection : Fin 4 → Fin (n + 1) := Fin.lastCases top idx
  have inj : Function.Injective selection := by
    intro i j eq
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl <;>
      simp only [selection, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.castSucc_inj] at eq ⊢
    · exact idx_inj eq
    · exact (idx_ne _ eq).elim
    · exact (idx_ne _ eq.symm).elim
  apply avoids_star (fun i c => decide (c ∈ rows i)) ⟨selection, inj⟩ x bound
  intro i j
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  · change decide (x j ∈ rows (selection i.castSucc)) = threeNeighbor i.castSucc j
    rw [show selection i.castSucc = idx i by simp [selection], hidx]
    simp [hits, threeNeighbor, Fin.ext_iff, show i.val ≠ 3 from Nat.ne_of_lt i.isLt]
  · change decide (x j ∈ rows (selection (Fin.last 3))) = threeNeighbor (Fin.last 3) j
    rw [show selection (Fin.last 3) = top by exact Fin.lastCases_last, htop]
    rw [decide_eq_true_eq.mpr (in_M j)]
    have top_val : (Fin.last 3 : Fin 4) = 3 := by decide
    simp only [threeNeighbor, top_val, decide_true, Bool.true_or]

end Threshold

end D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
