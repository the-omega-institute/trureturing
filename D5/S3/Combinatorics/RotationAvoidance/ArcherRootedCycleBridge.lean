/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge
   mirror-E: none(waiver:rooted-cycle-rotation-bridge)
   anchors: [mathlib/module/Mathlib.Logic.Equiv.Fin.Rotate, mathlib/module/Mathlib.Data.List.Rotate]
   utility: none
   digest: Minimum-rooted cycle words turn circular 1432 avoidance into 321 and 2143 avoidance. -/

import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.List.Rotate
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Cardinal.Finite

/-- The cycle word beginning at `start`, with zero-based positions and labels. -/
def ArcherCircular1432.cycleWord {n : ℕ} (π : Equiv.Perm (Fin n)) (start : Fin n) :
    Fin n → Fin n :=
  fun i => ((π : Fin n → Fin n)^[i.val]) start

/-- The orbit visits every label in the first `n` positions. -/
def ArcherCircular1432.IsSingleCycle {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y : Fin n, ∃ i : Fin n, cycleWord π x i = y

/-- A decreasing pattern is a strictly decreasing subsequence of the one-line word. -/
def ArcherCircular1432.AvoidsDecreasing {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ¬ ∃ i : Fin k → Fin n, StrictMono i ∧ StrictAnti (fun j => π (i j))

/-- Reading the cycle from any label gives a rotation. In an occurrence of 1432,
the four entries at increasing positions have ranks 1, 4, 3, 2. -/
def ArcherCircular1432.Avoids1432InEveryRotation {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ start a b c d : Fin n, a < b → b < c → c < d →
    let w := cycleWord π start
    ¬ (w a < w d ∧ w d < w c ∧ w c < w b)

/-- The count denoted by `a°_{n,k}(1432)` in the paper. Each permutation is counted once. -/
noncomputable def ArcherCircular1432.count (n k : ℕ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) //
    IsSingleCycle π ∧ AvoidsDecreasing π k ∧ Avoids1432InEveryRotation π}

/-- Candidate closed form for the open enumeration question, for positive n and k. -/
def ArcherCircular1432.formula (n k : ℕ) : ℕ :=
  match k with
  | 0 | 1 => 0
  | 2 => if n = 1 then 1 else 0
  | 3 => 1 + ((n - 2) ^ 2 + 1) / 2
  | 4 => if n ≤ 2 then 1 else 2 ^ (n - 1) - (3 * (n - 2) + 1) / 2
  | _ => 2 ^ n + 1 - (2 * n + n.choose 3)

/-- Archer, Borsh, Bridges, Graves and Jeske, arXiv:2408.15000v1, §4, second open question.
The candidate gives an explicit value for every positive pair `(n, k)`. -/
def ArcherCircular1432.enumerationStatement : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ArcherCircular1432.count n k = ArcherCircular1432.formula n k

/-! Rooting a single cycle at its least label gives a unique word. Avoidance of `1432`
in every rotation is equivalent to avoidance of `321` and `2143` after the root. -/

set_option autoImplicit false

namespace ArcherCircular1432

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

@[simp] theorem cycleWord_zero [NeZero n] (π : Equiv.Perm (Fin n)) (start : Fin n) :
    cycleWord π start 0 = start := rfl

/-- The first `n` iterates of any root list all labels exactly once. -/
theorem cycleWord_bijective (hπ : IsSingleCycle π) (start : Fin n) :
    Function.Bijective (cycleWord π start) :=
  (Finite.surjective_iff_bijective).mp (hπ start)

/-- The cycle word as a permutation of positions onto labels. -/
noncomputable def cycleWordEquiv (π : Equiv.Perm (Fin n)) (hπ : IsSingleCycle π)
    (start : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (cycleWord π start) (cycleWord_bijective hπ start)

private theorem cycleWord_step_of_ne_last {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (start i : Fin (m + 1)) (hi : i ≠ Fin.last m) :
    π (cycleWord π start i) = cycleWord π start (finRotate (m + 1) i) := by
  unfold cycleWord
  rw [coe_finRotate_of_ne_last hi, Function.iterate_succ_apply']

/-- Applying the permutation advances one position, including the wrap to the root. -/
theorem cycleWord_step (hπ : IsSingleCycle π) (start i : Fin n) :
    π (cycleWord π start i) = cycleWord π start (finRotate n i) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    by_cases hi : i = Fin.last m
    · subst i
      obtain ⟨j, hj⟩ := hπ start (π (cycleWord π start (Fin.last m)))
      by_cases hj0 : j = 0
      · subst j
        simpa only [finRotate_last] using hj.symm
      · let prev := (finRotate (m + 1)).symm j
        have hprev : finRotate (m + 1) prev = j := (finRotate (m + 1)).apply_symm_apply j
        have hne : prev ≠ Fin.last m := by
          intro he
          apply hj0
          rw [he, finRotate_last] at hprev
          exact hprev.symm
        have hsame : π (cycleWord π start prev) = π (cycleWord π start (Fin.last m)) := by
          rw [cycleWord_step_of_ne_last π start prev hne, hprev, hj]
        exact (hne ((cycleWord_bijective hπ start).injective (π.injective hsame))).elim
    · exact cycleWord_step_of_ne_last π start i hi

/-- The modular successor identity in the zero-based cycle word. -/
theorem cycleWord_step_mod (hπ : IsSingleCycle π) (start i : Fin n) :
    π (cycleWord π start i) =
      cycleWord π start ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ := by
  rw [cycleWord_step hπ start i]
  haveI : NeZero n := i.neZero
  apply congrArg (cycleWord π start)
  apply Fin.ext
  simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Fin.val_mk]

private theorem cycleWord_eq_of_semiconj {w : Fin n → Fin n}
    (h : Function.Semiconj w (finRotate n : Fin n → Fin n) (π : Fin n → Fin n))
    (r i : Fin n) : cycleWord π (w r) i = w (finCycle i r) := by
  unfold cycleWord
  rw [← (h.iterate_right i.val).eq r, ← finCycle_eq_finRotate_iterate (k := i)]

/-- Rerooting at the label in position `r` rotates the word by `r` positions. -/
theorem cycleWord_rotate (hπ : IsSingleCycle π) (start r i : Fin n) :
    cycleWord π (cycleWord π start r) i = cycleWord π start (finCycle r i) := by
  calc
    cycleWord π (cycleWord π start r) i = cycleWord π start (finCycle i r) :=
      cycleWord_eq_of_semiconj (fun j => (cycleWord_step hπ start j).symm) r i
    _ = cycleWord π start (finCycle r i) := by simp only [finCycle_apply, add_comm]

/-- The same rerooting identity for the list of cycle labels. -/
theorem cycleWord_ofFn_rotate (hπ : IsSingleCycle π) (start r : Fin n) :
    List.ofFn (cycleWord π (cycleWord π start r)) =
      (List.ofFn (cycleWord π start)).rotate r.val := by
  refine List.ext_getElem (by simp only [List.length_rotate, List.length_ofFn]) ?_
  intro j hj hj'
  simp only [List.getElem_rotate, List.getElem_ofFn, List.length_ofFn,
    cycleWord_rotate hπ start, finCycle_apply, Fin.add_def, Fin.val_mk]

/-- The permutation obtained by reading each label's cyclic successor in the word. -/
def successorOfWord (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  w.permCongr (finRotate n)

private theorem successorOfWord_semiconj (w : Equiv.Perm (Fin n)) :
    Function.Semiconj (w : Fin n → Fin n) (finRotate n : Fin n → Fin n)
      (successorOfWord w : Fin n → Fin n) := by
  intro i
  simp only [successorOfWord, Equiv.permCongr_apply, Equiv.symm_apply_apply]

theorem successorOfWord_isSingleCycle (w : Equiv.Perm (Fin n)) :
    IsSingleCycle (successorOfWord w) := by
  intro x y
  obtain ⟨a, rfl⟩ := w.surjective x
  obtain ⟨b, rfl⟩ := w.surjective y
  haveI : NeZero n := a.neZero
  refine ⟨b - a, ?_⟩
  rw [cycleWord_eq_of_semiconj (successorOfWord_semiconj w), finCycle_apply,
    add_comm a (b - a), sub_add_cancel]

theorem cycleWord_successorOfWord [NeZero n] (w : Equiv.Perm (Fin n)) (i : Fin n) :
    cycleWord (successorOfWord w) (w 0) i = w i := by
  rw [cycleWord_eq_of_semiconj (successorOfWord_semiconj w), finCycle_apply, zero_add]

theorem successorOfWord_cycleWordEquiv (hπ : IsSingleCycle π) (start : Fin n) :
    successorOfWord (cycleWordEquiv π hπ start) = π := by
  apply Equiv.ext
  intro x
  obtain ⟨i, rfl⟩ := (cycleWord_bijective hπ start).surjective x
  exact (successorOfWord_semiconj (cycleWordEquiv π hπ start) i).symm.trans
    (cycleWord_step hπ start i).symm

/-- A single cycle has exactly one cycle word rooted at the minimum label `0`. -/
noncomputable def singleCycleEquivRootedWord (n : ℕ) [NeZero n] :
    {π : Equiv.Perm (Fin n) // IsSingleCycle π} ≃
      {w : Equiv.Perm (Fin n) // w 0 = 0} where
  toFun p := ⟨cycleWordEquiv p.val p.property 0, cycleWord_zero p.val 0⟩
  invFun w := ⟨successorOfWord w.val, successorOfWord_isSingleCycle w.val⟩
  left_inv p := Subtype.ext (successorOfWord_cycleWordEquiv p.property 0)
  right_inv w := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change cycleWord (successorOfWord w.val) 0 i = w.val i
    simpa only [w.property] using cycleWord_successorOfWord w.val i

/-- The target's quantifier over starting labels is precisely the quantifier over rotations. -/
theorem avoids1432_iff_rooted_rotations (hπ : IsSingleCycle π) (start : Fin n) :
    Avoids1432InEveryRotation π ↔
      ∀ r a b c d : Fin n, a < b → b < c → c < d →
        let w := cycleWord π start ∘ finCycle r
        ¬ (w a < w d ∧ w d < w c ∧ w c < w b) := by
  constructor
  · intro h r a b c d hab hbc hcd
    simpa only [Function.comp_apply, ← cycleWord_rotate hπ start r] using
      h (cycleWord π start r) a b c d hab hbc hcd
  · intro h root a b c d hab hbc hcd
    obtain ⟨r, rfl⟩ := hπ start root
    simpa only [Function.comp_apply, ← cycleWord_rotate hπ start r] using
      h r a b c d hab hbc hcd

/-- Read the one-line decreasing pattern at cycle positions ordered by their source labels. -/
theorem avoidsDecreasing_successorOfWord_iff (w : Equiv.Perm (Fin n)) (k : ℕ) :
    AvoidsDecreasing (successorOfWord w) k ↔
      ¬ ∃ i : Fin k → Fin n, StrictMono (fun j => w (i j)) ∧
        StrictAnti (fun j => w (finRotate n (i j))) := by
  constructor
  · intro h
    rintro ⟨i, hi, hd⟩
    apply h
    exact ⟨fun j => w (i j), hi, by
      simpa only [← (successorOfWord_semiconj w).eq] using hd⟩
  · intro h
    rintro ⟨i, hi, hd⟩
    apply h
    refine ⟨fun j => w.symm (i j), ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hi
    · simpa only [(successorOfWord_semiconj w).eq, Equiv.apply_symm_apply] using hd

private theorem finCycle_lt_of_no_wrap (r : Fin n) {a b : Fin n} (hab : a < b)
    (hb : b.val + r.val < n) : finCycle r a < finCycle r b := by
  have hsum := Nat.add_lt_add_right (Fin.lt_def.mp hab) r.val
  rw [Fin.lt_def, finCycle_apply, finCycle_apply,
    Fin.val_add_eq_of_add_lt (hsum.trans hb), Fin.val_add_eq_of_add_lt hb]
  exact hsum

private theorem finCycle_lt_of_both_wrap (r : Fin n) {a b : Fin n} (hab : a < b)
    (ha : n ≤ a.val + r.val) : finCycle r a < finCycle r b := by
  have hsum := Nat.add_lt_add_right (Fin.lt_def.mp hab) r.val
  have hb := ha.trans hsum.le
  simp only [Fin.lt_def, finCycle_apply, Fin.val_add_eq_ite, ite_eq_left ha, ite_eq_left hb]
  omega

private theorem finCycle_lt_of_crossing (r : Fin n) {a b : Fin n}
    (ha : a.val + r.val < n) (hb : n ≤ b.val + r.val) : finCycle r b < finCycle r a := by
  have hb' := b.isLt
  simp only [Fin.lt_def, finCycle_apply, Fin.val_add_eq_ite, ite_eq_right (Nat.not_le_of_gt ha),
    ite_eq_left hb]
  omega

/-- A cut sends the wrapped suffix before the unwrapped prefix and preserves order in each. -/
private theorem finCycle_four_orders (r : Fin n) {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    let a' := finCycle r a
    let b' := finCycle r b
    let c' := finCycle r c
    let d' := finCycle r d
    (a' < b' ∧ b' < c' ∧ c' < d') ∨ (b' < c' ∧ c' < d' ∧ d' < a') ∨
      (c' < d' ∧ d' < a' ∧ a' < b') ∨ (d' < a' ∧ a' < b' ∧ b' < c') := by
  dsimp only
  have noWrap_of_lt {i j : Fin n} (hij : i < j) (hj : j.val + r.val < n) :
      i.val + r.val < n :=
    (Nat.add_lt_add_right (Fin.lt_def.mp hij) r.val).trans hj
  by_cases hd : d.val + r.val < n
  · have hc := noWrap_of_lt hcd hd
    exact Or.inl ⟨finCycle_lt_of_no_wrap r hab (noWrap_of_lt hbc hc),
      finCycle_lt_of_no_wrap r hbc hc, finCycle_lt_of_no_wrap r hcd hd⟩
  have hd' : n ≤ d.val + r.val := Nat.le_of_not_gt hd
  by_cases hc : c.val + r.val < n
  · have hb := noWrap_of_lt hbc hc
    exact Or.inr (Or.inr (Or.inr ⟨finCycle_lt_of_crossing r (noWrap_of_lt hab hb) hd',
      finCycle_lt_of_no_wrap r hab hb, finCycle_lt_of_no_wrap r hbc hc⟩))
  have hc' : n ≤ c.val + r.val := Nat.le_of_not_gt hc
  by_cases hb : b.val + r.val < n
  · exact Or.inr (Or.inr (Or.inl ⟨finCycle_lt_of_both_wrap r hcd hc',
      finCycle_lt_of_crossing r (noWrap_of_lt hab hb) hd', finCycle_lt_of_no_wrap r hab hb⟩))
  have hb' : n ≤ b.val + r.val := Nat.le_of_not_gt hb
  by_cases ha : a.val + r.val < n
  · exact Or.inr (Or.inl ⟨finCycle_lt_of_both_wrap r hbc hb',
      finCycle_lt_of_both_wrap r hcd hc', finCycle_lt_of_crossing r ha hd'⟩)
  exact Or.inl ⟨finCycle_lt_of_both_wrap r hab (Nat.le_of_not_gt ha),
    finCycle_lt_of_both_wrap r hbc hb', finCycle_lt_of_both_wrap r hcd hc'⟩

/-- A single cycle avoids 1432 in every rotation exactly when the positive positions of its
minimum-rooted word avoid 321 and 2143. -/
theorem avoids1432_iff_minimum_rooted_avoids321_2143 [NeZero n] (hπ : IsSingleCycle π) :
    Avoids1432InEveryRotation π ↔
      let w := cycleWord π 0
      (∀ a b c : Fin n, 0 < a → a < b → b < c →
        ¬ (w c < w b ∧ w b < w a)) ∧
      (∀ a b c d : Fin n, 0 < a → a < b → b < c → c < d →
        ¬ (w b < w a ∧ w a < w d ∧ w d < w c)) := by
  rw [avoids1432_iff_rooted_rotations hπ 0]
  let w := cycleWord π 0
  have hw0 : w 0 = 0 := cycleWord_zero π 0
  constructor
  · intro h
    constructor
    · intro a b c ha hab hbc hbad
      have hroot : w 0 < w c := by
        rw [hw0, Fin.pos_iff_ne_zero]
        intro hc
        exact (ne_of_gt (ha.trans (hab.trans hbc)))
          ((cycleWord_bijective hπ 0).injective (hc.trans hw0.symm))
      exact h 0 0 a b c ha hab hbc (by
        simpa only [Function.comp_apply, finCycle_apply, add_zero] using
          (show w 0 < w c ∧ w c < w b ∧ w b < w a from ⟨hroot, hbad⟩))
    · intro a b c d _ hab hbc hcd hbad
      have hfirst : 0 < c - b := by
        rw [Fin.lt_def, Fin.val_zero, Fin.sub_val_of_le hbc.le]
        omega
      have hmiddle : c - b < d - b := by
        rw [Fin.lt_def, Fin.sub_val_of_le hbc.le, Fin.sub_val_of_le (hbc.trans hcd).le]
        omega
      have hlast : d - b < a - b := by
        rw [Fin.lt_def, Fin.sub_val_of_le (hbc.trans hcd).le, Fin.val_sub,
          Nat.mod_eq_of_lt (by omega : n - b.val + a.val < n)]
        omega
      exact h b 0 (c - b) (d - b) (a - b) hfirst hmiddle hlast (by
        simpa only [Function.comp_apply, finCycle_apply, zero_add, sub_add_cancel] using hbad)
  · have positive_of_value_lt {i j : Fin n} (hij : w i < w j) : 0 < j := by
      apply Fin.pos_iff_ne_zero.mpr
      rintro rfl
      rw [hw0] at hij
      exact Fin.not_lt_zero (w i) hij
    rintro ⟨h321, h2143⟩ r a b c d hab hbc hcd
    dsimp only [Function.comp_apply]
    intro hbad
    change w (finCycle r a) < w (finCycle r d) ∧ w (finCycle r d) < w (finCycle r c) ∧
      w (finCycle r c) < w (finCycle r b) at hbad
    obtain ⟨had, hdc, hcb⟩ := hbad
    rcases finCycle_four_orders r hab hbc hcd with h | h | h | h
    · exact h321 _ _ _ (positive_of_value_lt hcb) h.2.1 h.2.2 ⟨hdc, hcb⟩
    · exact h321 _ _ _ (positive_of_value_lt hdc) h.2.1 h.2.2 ⟨had, hdc⟩
    · exact h321 _ _ _ (positive_of_value_lt hdc) h.1 h.2.1 ⟨had, hdc⟩
    · exact h2143 _ _ _ _ (positive_of_value_lt had) h.1 h.2.1 h.2.2 ⟨had, hdc, hcb⟩

end ArcherCircular1432
