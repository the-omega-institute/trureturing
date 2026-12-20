/- GID: D5/S3/Combinatorics/HexagonalCirclePacking/SchroderFirstReturn
   generality: G
   mirror-B: D5/B/S3/Combinatorics/HexagonalCirclePacking/SchroderFirstReturn
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Matching returns give a recursive view of native Schroeder words. -/

import D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration

/-! Matching returns give a recursive view of native Schroeder words. -/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S3.Combinatorics.HexagonalCirclePacking

open D5.S3.Combinatorics.VincularStack.SchroderPathEnumeration
open DyckStep

abbrev Word := List PathStep
abbrev Native := {w : Word // Valid w}

abbrev up : PathStep := some U
abbrev down : PathStep := some D
abbrev horizontal : PathStep := none

def Above (k : Nat) (w : Word) : Prop :=
  ∀ j, (w.take j).count down ≤ (w.take j).count up + k

def rise : PathStep → Nat
  | some U => 1
  | _ => 0

def fall : PathStep → Nat
  | some D => 1
  | _ => 0

theorem count_up_cons (s : PathStep) (w : Word) :
    (s :: w).count up = w.count up + rise s := by
  rcases s with _ | (_ | _) <;> simp [rise]

theorem count_down_cons (s : PathStep) (w : Word) :
    (s :: w).count down = w.count down + fall s := by
  rcases s with _ | (_ | _) <;> simp [fall]

theorem above_cons (s : PathStep) (k l : Nat)
    (step : fall s + l = rise s + k) (w : Word) :
    Above k (s :: w) ↔ Above l w := by
  constructor
  · intro h j
    have hj := h (j + 1)
    simp only [List.take_succ_cons, count_up_cons, count_down_cons] at hj
    omega
  · intro h j
    cases j with
    | zero => simp
    | succ j =>
      have hj := h j
      simp only [List.take_succ_cons, count_up_cons, count_down_cons]
      omega

theorem valid_horizontal (w : Word) : Valid (horizontal :: w) ↔ Valid w := by
  change (_ ∧ Above 0 (horizontal :: w)) ↔ (_ ∧ Above 0 w)
  rw [above_cons horizontal 0 0 rfl]
  simp

theorem valid_arch (i t : Word) (hi : Valid i) :
    Valid (up :: (i ++ down :: t)) ↔ Valid t := by
  have bal : i.count up = i.count down := hi.1
  change (_ ∧ Above 0 (up :: (i ++ down :: t))) ↔ (_ ∧ Above 0 t)
  rw [above_cons up 0 1 rfl]
  simp only [count_up_cons, count_down_cons, List.count_append, rise, fall]
  have balance :
      i.count up + (t.count up + 0) + 1 = i.count down + (t.count down + 1) + 0
        ↔ t.count up = t.count down := by omega
  rw [balance]
  apply and_congr_right
  intro _
  constructor
  · intro hv j
    have h := hv (i.length + (j + 1))
    rw [List.take_append, List.take_of_length_le (by omega : i.length ≤ i.length + (j + 1)),
      Nat.add_sub_cancel_left, List.take_succ_cons] at h
    simp only [List.count_append, count_up_cons, count_down_cons, rise, fall] at h
    omega
  · intro hv j
    by_cases hj : j ≤ i.length
    · rw [List.take_append_of_le_length hj]
      have h : (i.take j).count down ≤ (i.take j).count up := hi.2 j
      omega
    · rw [List.take_append, List.take_of_length_le (by omega : i.length ≤ j),
        show j - i.length = (j - i.length - 1) + 1 by omega, List.take_succ_cons]
      simp only [List.count_append, count_up_cons, count_down_cons, rise, fall]
      have h := hv (j - i.length - 1)
      omega

/-- Starting at height k, split at the down - step crossing below height zero. -/
private def splitReturn : Nat → Word → Option (Word × Word)
  | _, [] => none
  | k, none :: w => (splitReturn k w).map (fun (i, t) => (none :: i, t))
  | k, some U :: w => (splitReturn (k + 1) w).map (fun (i, t) => (up :: i, t))
  | 0, some D :: w => some ([], w)
  | k + 1, some D :: w => (splitReturn k w).map (fun (i, t) => (down :: i, t))

private theorem splitReturn_exists (k : Nat) (w : Word)
    (h : w.count up + k < w.count down) :
    ∃ i t, splitReturn k w = some (i, t) := by
  induction w generalizing k with
  | nil => simp at h
  | cons s w ih =>
    simp only [count_up_cons, count_down_cons] at h
    rcases s with _ | (_ | _)
    · obtain ⟨i, t, ht⟩ := ih k (by simp [rise, fall] at h; omega)
      exact ⟨none :: i, t, by simp [splitReturn, ht]⟩
    · obtain ⟨i, t, ht⟩ := ih (k + 1) (by simp [rise, fall] at h; omega)
      exact ⟨up :: i, t, by simp [splitReturn, ht]⟩
    · cases k with
      | zero => exact ⟨[], w, rfl⟩
      | succ k =>
        obtain ⟨i, t, ht⟩ := ih k (by simp [rise, fall] at h; omega)
        exact ⟨down :: i, t, by simp [splitReturn, ht]⟩

private theorem splitReturn_sound (k : Nat) (w i t : Word)
    (h : splitReturn k w = some (i, t)) :
    w = i ++ down :: t ∧ i.count down = i.count up + k ∧ Above k i := by
  induction w generalizing k i t with
  | nil => simp [splitReturn] at h
  | cons s w ih =>
    have prepend (l : Nat) (step : fall s + l = rise s + k)
        (he : (splitReturn l w).map (fun (p : Word × Word) => (s :: p.1, p.2)) = some (i, t)) :
        s :: w = i ++ down :: t ∧ i.count down = i.count up + k ∧ Above k i := by
      cases hsplit : splitReturn l w with
      | none => simp [hsplit] at he
      | some p =>
        obtain ⟨a, b⟩ := p
        simp only [hsplit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨rfl, hbal, habove⟩ := ih l a b hsplit
        refine ⟨rfl, ?_, (above_cons s k l step a).2 habove⟩
        simp only [count_up_cons, count_down_cons]
        omega
    rcases s with _ | (_ | _)
    · exact prepend k (by simp [rise, fall]) h
    · exact prepend (k + 1) (by simp [rise, fall, Nat.add_comm]) h
    · cases k with
      | zero =>
        simp only [splitReturn, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, by simp, by intro j; simp⟩
      | succ k => exact prepend k (by simp [rise, fall, Nat.add_comm]) h

private theorem splitReturn_complete (k : Nat) (i t : Word)
    (bal : i.count down = i.count up + k) (pref : Above k i) :
    splitReturn k (i ++ down :: t) = some (i, t) := by
  induction i generalizing k with
  | nil =>
    have hk : k = 0 := by simpa using bal.symm
    subst k
    rfl
  | cons s i ih =>
    have prepend (l : Nat) (step : fall s + l = rise s + k) :
        splitReturn l (i ++ down :: t) = some (i, t) := by
      apply ih l _ ((above_cons s k l step i).1 pref)
      simp only [count_up_cons, count_down_cons] at bal
      omega
    rcases s with _ | (_ | _)
    · simp [splitReturn, prepend k (by simp [rise, fall])]
    · simp [splitReturn, prepend (k + 1) (by simp [rise, fall, Nat.add_comm])]
    · cases k with
      | zero =>
        have h := pref 1
        simp at h
      | succ k => simp [splitReturn, prepend k (by simp [rise, fall, Nat.add_comm])]

/-- The first - return decomposition with native validity on both pieces. -/
theorem native_first_return {w : Word} (hw : Valid w) :
    w = [] ∨ (∃ t : Word, Valid t ∧ w = horizontal :: t) ∨
      ∃ i t : Word, Valid i ∧ Valid t ∧ w = up :: (i ++ down :: t) := by
  cases w with
  | nil => exact Or.inl rfl
  | cons s w =>
    rcases s with _ | (_ | _)
    · exact Or.inr (Or.inl ⟨w, (valid_horizontal w).1 hw, rfl⟩)
    · have bal := hw.1
      change (up :: w).count up = (up :: w).count down at bal
      simp only [count_up_cons, count_down_cons, rise, fall] at bal
      obtain ⟨i, t, h⟩ := splitReturn_exists 0 w (by omega)
      obtain ⟨rfl, hb, hp⟩ := splitReturn_sound 0 w i t h
      have hi : Valid i := ⟨by simpa using hb.symm, by simpa [Above] using hp⟩
      exact Or.inr (Or.inr ⟨i, t, hi, (valid_arch i t hi).1 hw, rfl⟩)
    · have h := hw.2 1
      simp at h

theorem native_arch_unique {i t i' t' : Word} (hi : Valid i) (hi' : Valid i')
    (h : up :: (i ++ down :: t) = up :: (i' ++ down :: t')) : i = i' ∧ t = t' := by
  have split (a b : Word) (ha : Valid a) :
      splitReturn 0 (a ++ down :: b) = some (a, b) :=
    splitReturn_complete 0 a b (by simpa using ha.1.symm) (by simpa [Above] using ha.2)
  have hw := (List.cons.inj h).2
  have h1 := split i t hi
  rw [hw, split i' t' hi'] at h1
  simpa using h1.symm


/-- First - return view of a native Schröder word. -/
inductive Schroder where
  | empty
  | h (tail : Schroder)
  | arch (interior tail : Schroder)
  deriving DecidableEq

def Schroder.grade : Schroder → Nat
  | .empty => 0
  | .h t => 1 + t.grade
  | .arch i t => 1 + i.grade + t.grade

def Schroder.word : Schroder → Word
  | .empty => []
  | .h t => horizontal :: t.word
  | .arch i t => up :: (i.word ++ down :: t.word)

theorem Schroder.valid (s : Schroder) : Valid s.word := by
  induction s with
  | empty => exact ⟨by simp [word], by intro j; simp [word]⟩
  | h t ht => exact (valid_horizontal t.word).2 ht
  | arch i t hi ht => exact (valid_arch i.word t.word hi).2 ht

theorem Schroder.word_grade (s : Schroder) : pathSize s.word = s.grade := by
  induction s <;> simp [grade, word, pathSize, List.count_append] at * <;> omega

private theorem Schroder.word_injective : Function.Injective word := by
  intro s
  induction s with
  | empty =>
    intro t eq
    cases t <;> simp [word] at eq ⊢
  | h t ih =>
    intro s eq
    cases s with
    | empty => simp [word] at eq
    | h s => exact congrArg h (ih (List.cons.inj eq).2)
    | arch i s => simp [word] at eq
  | arch i t ihi iht =>
    intro s eq
    cases s with
    | empty => simp [word] at eq
    | h s => simp [word] at eq
    | arch j s =>
      obtain ⟨ei, et⟩ := native_arch_unique i.valid j.valid eq
      rw [ihi ei, iht et]

/-- Parse a native word at its matching return, retaining every horizontal step. -/
def Schroder.parse (w : Word) (hw : Valid w) : {s : Schroder // s.word = w} :=
  match w with
  | [] => ⟨.empty, rfl⟩
  | none :: t =>
    let p := parse t ((valid_horizontal t).1 hw)
    ⟨.h p.1, by rw [word, p.2]⟩
  | some D :: t => False.elim (by have h := hw.2 1; simp at h)
  | some U :: rest =>
    match h : splitReturn 0 rest with
    | none => False.elim (by
      rcases native_first_return hw with empty | ⟨t, _, horizontalHead⟩ | ⟨i, t, hi, _, archHead⟩
      · cases empty
      · cases horizontalHead
      · have eq := List.cons.inj archHead |>.2
        have split := splitReturn_complete 0 i t (by simpa using hi.1.symm)
          (by simpa [Above] using hi.2)
        rw [eq, split] at h
        cases h)
    | some (i, t) =>
      have hs := splitReturn_sound 0 rest i t h
      have hi : Valid i := ⟨by simpa using hs.2.1.symm, by simpa [Above] using hs.2.2⟩
      have ht : Valid t := (valid_arch i t hi).1 (hs.1 ▸ hw)
      let p := parse i hi
      let q := parse t ht
      ⟨.arch p.1 q.1, by rw [word, p.2, q.2, hs.1]⟩
termination_by w.length
decreasing_by
  all_goals (try rw [hs.1])
  all_goals simp only [List.length_cons, List.length_append]
  all_goals omega

def schroderEquivNative : Schroder ≃ Native where
  toFun s := ⟨s.word, s.valid⟩
  invFun p := (Schroder.parse p.1 p.2).1
  left_inv s := Schroder.word_injective (Schroder.parse s.word s.valid).2
  right_inv p := Subtype.ext (Schroder.parse p.1 p.2).2

theorem schroderEquivNative_grade (s : Schroder) :
    pathSize (schroderEquivNative s).1 = s.grade :=
  s.word_grade

end D5.S3.Combinatorics.HexagonalCirclePacking
