/- GID: D5/S3/ObserverMemory/Dynamics/DoubleVisitQueue
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Dynamics/DoubleVisitQueue
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact correctness-prefix comparison for binary queues with twice-per-period visits. -/

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Function.Iterate

namespace D5.S3.ObserverMemory.Dynamics.DoubleVisitQueue

set_option autoImplicit false

/-- The row store and a positive length FIFO, indexed from its head. -/
abbrev State (I : Type*) (n : ℕ) := (I → Bool) × (Fin (n + 1) → Bool)

private def outgoing (mix : Bool) (h r : Bool) : Bool := h ^^ (mix && r)

/-- Replace the selected row by the head, then emit the old row with optional XOR feedback. -/
def step {I : Type*} [DecidableEq I] {n : ℕ} (mix : Bool) (i : I) (s : State I n) :
    State I n :=
  (Function.update s.1 i (s.2 0), Fin.snoc (Fin.tail s.2) (outgoing mix (s.1 i) (s.2 0)))

/-- Run from a cold queue with the specified initial row errors. -/
def run {I : Type*} [DecidableEq I] {n : ℕ} (mix : Bool) (atTick : ℕ → I)
    (init : I → Bool) : ℕ → State I n
  | 0 => (init, fun _ => false)
  | t + 1 => step mix (atTick t) (run mix atTick init t)

section Fifo

variable {I : Type*} [DecidableEq I] {n : ℕ}
variable (mix : Bool) (atTick : ℕ → I) (init : I → Bool)

private theorem shift (t k j : ℕ) (h : j + k < n + 1) :
    (run (n := n) mix atTick init (t + k)).2 ⟨j, by omega⟩ =
      (run (n := n) mix atTick init t).2 ⟨j + k, h⟩ := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    change (step mix (atTick (t + k)) (run mix atTick init (t + k))).2
      (⟨j, by omega⟩ : Fin n).castSucc = _
    simp only [step, Fin.snoc_castSucc, Fin.tail]
    simpa only [Fin.succ_mk, Nat.add_right_comm, Nat.add_assoc] using ih (j + 1) (by omega)

private theorem cold_head (t : ℕ) (ht : t < n + 1) :
    (run (n := n) mix atTick init t).2 0 = false := by
  change (run (n := n) mix atTick init t).2 ⟨0, by omega⟩ = false
  simpa only [Nat.zero_add, run] using shift mix atTick init 0 t 0 (by omega : 0 + t < n + 1)

private theorem returned_head (t : ℕ) :
    (run (n := n) mix atTick init (t + (n + 1))).2 0 =
      outgoing mix ((run (n := n) mix atTick init t).1 (atTick t))
        ((run (n := n) mix atTick init t).2 0) := by
  have eq : t + (n + 1) = (t + 1) + n := by omega
  rw [eq]
  change (run (n := n) mix atTick init ((t + 1) + n)).2 ⟨0, by omega⟩ = _
  rw [shift mix atTick init (t + 1) n 0 (by omega)]
  simp only [Nat.zero_add, run]
  change (step mix (atTick t) (run mix atTick init t)).2 (Fin.last n) = _
  simp only [step, Fin.snoc_last]

private theorem untouched (i : I) (t k : ℕ)
    (h : ∀ j, j < k → atTick (t + j) ≠ i) :
    (run (n := n) mix atTick init (t + k)).1 i =
      (run (n := n) mix atTick init t).1 i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (step mix (atTick (t + k)) (run mix atTick init (t + k))).1 i = _
    simp only [step, Function.update_of_ne (Ne.symm (h k (by omega)))]
    exact ih (fun j hj => h j (by omega))

end Fifo

/-- A period of length n+1 identified with the first and second visit to each row. -/
structure Schedule (I : Type*) (n : ℕ) where
  phase : Fin (n + 1) ≃ I × Bool
  inOrder : ∀ i, (phase.symm (i, false)).val < (phase.symm (i, true)).val

namespace Schedule

variable {I : Type*} {n : ℕ}

/-- Label the visits of an ordinary periodic timetable that reads each row at exactly
two ordered positions. The labeled schedule has the given underlying timetable. -/
noncomputable def ofVisits (table : Fin (n + 1) → I)
    (visits : ∀ i, ∃ ab : Fin (n + 1) × Fin (n + 1),
      ab.1 < ab.2 ∧ table ab.1 = i ∧ table ab.2 = i ∧
        ∀ j, table j = i → j = ab.1 ∨ j = ab.2) :
    {p : Schedule I n // ∀ j, (p.phase j).1 = table j} := by
  let ab := fun i => Classical.choose (visits i)
  have law (i : I) := Classical.choose_spec (visits i)
  let pos (ib : I × Bool) := if ib.2 then (ab ib.1).2 else (ab ib.1).1
  have read_pos (i : I) (b : Bool) : table (pos (i, b)) = i := by
    cases b
    · exact (law i).2.1
    · exact (law i).2.2.1
  have inj : Function.Injective pos := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have e := (read_pos i b).symm.trans ((congrArg table h).trans (read_pos j c))
    subst j
    cases b <;> cases c
    · rfl
    · exact ((law i).1.ne h).elim
    · exact ((law i).1.ne h.symm).elim
    · rfl
  have surj : Function.Surjective pos := by
    intro j
    rcases (law (table j)).2.2.2 j rfl with h | h
    · exact ⟨(table j, false), h.symm⟩
    · exact ⟨(table j, true), h.symm⟩
  let e := Equiv.ofBijective pos ⟨inj, surj⟩
  refine ⟨⟨e.symm, fun i => (law i).1⟩, ?_⟩
  intro j
  obtain ⟨⟨i, b⟩, rfl⟩ := surj j
  change (e.symm (e (i, b))).1 = table (pos (i, b))
  rw [Equiv.symm_apply_apply, read_pos]

variable (p : Schedule I n)

/-- The row selected at a time, repeating the same finite period. -/
def atTick (t : ℕ) : I := (p.phase ⟨t % (n + 1), Nat.mod_lt _ (by omega)⟩).1

private def phaseOf (i : I) (b : Bool) : ℕ := (p.phase.symm (i, b)).val

/-- Time of the visit with index v to a row, starting at zero. -/
def visit (i : I) (v : ℕ) : ℕ := v / 2 * (n + 1) + p.phaseOf i (v % 2 == 1)

private theorem phase_lt (i : I) (b : Bool) : p.phaseOf i b < n + 1 :=
  (p.phase.symm (i, b)).isLt

private theorem at_time (k : ℕ) (j : Fin (n + 1)) :
    p.atTick (k * (n + 1) + j.val) = (p.phase j).1 := by
  unfold atTick
  congr 2
  apply Fin.ext
  change (k * (n + 1) + j.val) % (n + 1) = j.val
  rw [Nat.mul_comm k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem at_visit (i : I) (v : ℕ) : p.atTick (p.visit i v) = i := by
  rw [visit, phaseOf, at_time, Equiv.apply_symm_apply]

private theorem visit_strict (i : I) (v : ℕ) : p.visit i v < p.visit i (v + 1) := by
  have h0 := p.phase_lt i false
  have h1 := p.phase_lt i true
  have ho := p.inOrder i
  change p.phaseOf i false < p.phaseOf i true at ho
  by_cases h : v % 2 = 1
  · have hr : (v + 1) % 2 = 0 := by omega
    have hc : (v + 1) / 2 = v / 2 + 1 := by omega
    simp only [visit, h, hr, beq_self_eq_true, Nat.reduceBEq, hc, Nat.add_mul, Nat.one_mul]
    omega
  · have hr : (v + 1) % 2 = 1 := by omega
    have hc : (v + 1) / 2 = v / 2 := by omega
    have h' : v % 2 = 0 := by omega
    simp only [visit, h', hr, beq_self_eq_true, Nat.reduceBEq, hc]
    omega

private theorem visit_mono (i : I) : StrictMono (p.visit i) :=
  strictMono_nat_of_lt_succ (p.visit_strict i)

private theorem visit_phase (k : ℕ) (j : Fin (n + 1)) :
    let slot := p.phase j
    p.visit slot.1 (2 * k + slot.2.toNat) = k * (n + 1) + j.val := by
  dsimp only
  have eq : p.phaseOf (p.phase j).1 (p.phase j).2 = j.val := by
    rw [phaseOf, Prod.mk.eta, Equiv.symm_apply_apply]
  cases h : (p.phase j).2 <;> simp only [visit, h, Bool.toNat_false, Bool.toNat_true] at eq ⊢
  · rw [show (2 * k + 0) / 2 = k by omega, show ((2 * k + 0) % 2 == 1) = false by simp, eq]
  · rw [show (2 * k + 1) / 2 = k by omega, show ((2 * k + 1) % 2 == 1) = true by rw [show (2 * k + 1) % 2 = 1 by omega]; rfl, eq]

private theorem tick_is_visit (t : ℕ) :
    ∃ v, p.visit (p.atTick t) v = t := by
  let j : Fin (n + 1) := ⟨t % (n + 1), Nat.mod_lt _ (by omega)⟩
  refine ⟨2 * (t / (n + 1)) + (p.phase j).2.toNat, ?_⟩
  change p.visit (p.phase j).1 _ = t
  rw [p.visit_phase]
  exact Nat.div_add_mod' t (n + 1)

private theorem visit_before (i : I) (t : ℕ) (h : t < p.visit i 0) :
    p.atTick t ≠ i := by
  intro hi
  obtain ⟨v, hv⟩ := p.tick_is_visit t
  rw [hi] at hv
  have := (p.visit_mono i).monotone (Nat.zero_le v)
  omega

private theorem visit_between (i : I) (v t : ℕ) (h : p.visit i v < t)
    (h' : t < p.visit i (v + 1)) : p.atTick t ≠ i := by
  intro he
  obtain ⟨j, hj⟩ := p.tick_is_visit t
  rw [he] at hj
  have h1 : v < j := (p.visit_mono i).lt_iff_lt.mp (hj ▸ h)
  have h2 : j < v + 1 := (p.visit_mono i).lt_iff_lt.mp (hj ▸ h')
  omega

private theorem visit_four (i : I) (v : ℕ) :
    p.visit i (v + 4) = p.visit i v + (2 * n + 1 + 1) := by
  simp only [visit, show (v + 4) / 2 = v / 2 + 2 by omega,
    show (v + 4) % 2 = v % 2 by omega, Nat.add_mul]
  omega

end Schedule

section Visits

variable {I : Type*} [DecidableEq I] {n : ℕ} (p : Schedule I n)
variable (mix : Bool) (init : I → Bool)

/-- Old error of a row in its own sequence of visits. -/
def rowError (i : I) (v : ℕ) : Bool :=
  (run (n := 2 * n + 1) mix p.atTick init (p.visit i v)).1 i

private theorem row_zero (i : I) : rowError p mix init i 0 = init i := by
  simpa only [rowError, Nat.zero_add, run] using
    (untouched (n := 2 * n + 1) mix p.atTick init i 0 (p.visit i 0)
      (fun j hj => by simpa only [Nat.zero_add] using p.visit_before i j hj))

private theorem row_next (i : I) (v : ℕ) :
    rowError p mix init i (v + 1) =
      (run (n := 2 * n + 1) mix p.atTick init (p.visit i v)).2 0 := by
  have lt := p.visit_strict i v
  let k := p.visit i (v + 1) - (p.visit i v + 1)
  have eq : p.visit i (v + 1) = p.visit i v + 1 + k := by dsimp [k]; omega
  unfold rowError
  rw [eq, untouched mix p.atTick init i (p.visit i v + 1) k]
  · simp only [run, step, p.at_visit i v, Function.update_self]
  · intro j hj
    exact p.visit_between i v _ (by omega) (by omega)

private theorem row_cold (i : I) (v : ℕ) (hv : v < 4) :
    rowError p mix init i (v + 1) = false := by
  rw [row_next]
  apply cold_head
  have h : v / 2 ≤ 1 := by omega
  have hm := Nat.mul_le_mul_right (n + 1) h
  have ht := p.phase_lt i (v % 2 == 1)
  unfold Schedule.visit
  rw [Nat.one_mul] at hm
  omega

private theorem row_recur (i : I) (v : ℕ) :
    rowError p mix init i (v + 5) =
      outgoing mix (rowError p mix init i v) (rowError p mix init i (v + 1)) := by
  rw [show v + 5 = (v + 4) + 1 by omega, row_next, p.visit_four, returned_head,
    p.at_visit, ← row_next]
  rfl

end Visits

private abbrev Register := Bool × Bool × Bool × Bool × Bool

private def advance (mix : Bool) (x : Register) : Register :=
  (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, outgoing mix x.1 x.2.1)

private def initial (h : Bool) : Register := (h, false, false, false, false)

private def model (mix h : Bool) (v : ℕ) : Bool := ((advance mix)^[v] (initial h)).1

private theorem model_zero (mix h : Bool) : model mix h 0 = h := rfl

private theorem model_cold (mix h : Bool) (v : ℕ) (hv : v < 4) :
    model mix h (v + 1) = false := by
  obtain rfl | rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  all_goals cases mix <;> cases h <;> rfl

private theorem model_recur (mix h : Bool) (v : ℕ) :
    model mix h (v + 5) = outgoing mix (model mix h v) (model mix h (v + 1)) := by
  unfold model
  rw [Nat.add_comm v 5, Function.iterate_add_apply]
  rw [Function.iterate_succ_apply' (advance mix) v (initial h)]
  rfl

private theorem model_false (mix : Bool) (v : ℕ) : model mix false v = false := by
  suffices (advance mix)^[v] (initial false) = initial false by
    exact congrArg Prod.fst this
  induction v with
  | zero => rfl
  | succ v ih => rw [Function.iterate_succ_apply', ih]; cases mix <;> rfl

set_option maxRecDepth 4000 in
private theorem model_period (mix : Bool) : Function.Periodic (model mix true) 105 := by
  intro v
  have h : (advance mix)^[105] (initial true) = initial true := by cases mix <;> rfl
  unfold model
  rw [Function.iterate_add_apply, h]

private def phaseError (mix first second : Bool) (k : ℕ) : Bool :=
  (first && model mix true (2 * k)) || (second && model mix true (2 * k + 1))

private theorem phase_period (mix first second : Bool) :
    Function.Periodic (phaseError mix first second) 105 := by
  intro k
  have hp := (model_period mix).nat_mul 2
  change ∀ x, model mix true (x + 2 * 105) = model mix true x at hp
  simp only [phaseError, show 2 * (k + 105) = 2 * k + 2 * 105 by omega,
    show 2 * k + 2 * 105 + 1 = (2 * k + 1) + 2 * 105 by omega, hp]

private def zeros (err : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => zeros err n + (!err n).toNat

private theorem zeros_le_length (err : ℕ → Bool) (n : ℕ) : zeros err n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => cases h : err n <;> simp only [zeros, h] <;> simp <;> omega

private theorem zeros_add (err : ℕ → Bool) (n k : ℕ) :
    zeros err (n + k) = zeros err n + zeros (fun i => err (n + i)) k := by
  induction k with
  | zero => simp [zeros]
  | succ k ih =>
    change zeros err (n + k) + (!err (n + k)).toNat =
      zeros err n + (zeros (fun i => err (n + i)) k + (!err (n + k)).toNat)
    rw [ih, Nat.add_assoc]

private theorem zeros_multiple (err : ℕ → Bool) {p : ℕ} (h : Function.Periodic err p)
    (q r : ℕ) : zeros err (q * p + r) = q * zeros err p + zeros err r := by
  have shifted (q : ℕ) : (fun i => err (q * p + i)) = err := by
    funext i
    rw [Nat.add_comm]
    exact h.nat_mul q i
  have blocks : ∀ q, zeros err (q * p) = q * zeros err p := by
    intro q
    induction q with
    | zero => simp [zeros]
    | succ q ih => rw [Nat.succ_mul, zeros_add, shifted, ih, Nat.succ_mul]
  rw [zeros_add, shifted, blocks]

private def firstStrict (first second : Bool) (k : ℕ) : Prop :=
  (first = true ∧ 10 ≤ k) ∨ (second = true ∧ 5 ≤ k)

private instance (first second : Bool) (k : ℕ) : Decidable (firstStrict first second k) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

private theorem check_short : ∀ first second : Bool, ∀ k : Fin 106,
    zeros (phaseError true first second) k ≤ zeros (phaseError false first second) k ∧
    (zeros (phaseError true first second) k < zeros (phaseError false first second) k ↔
      firstStrict first second k) := by decide

private def mixedErrors (first second : Bool) : ℕ :=
  if first && second then 75 else if first || second then 50 else 0

private def swapErrors (first second : Bool) : ℕ :=
  21 * (first.toNat + second.toNat)

private theorem check_period : ∀ first second : Bool,
    105 - zeros (phaseError true first second) 105 = mixedErrors first second ∧
    105 - zeros (phaseError false first second) 105 = swapErrors first second := by decide

private theorem model_prefix (first second : Bool) (k : ℕ) :
    zeros (phaseError true first second) k ≤ zeros (phaseError false first second) k ∧
    (zeros (phaseError true first second) k < zeros (phaseError false first second) k ↔
      firstStrict first second k) := by
  let q := k / 105
  let r := k % 105
  have hr : r < 105 := Nat.mod_lt _ (by decide)
  have hk : q * 105 + r = k := Nat.div_add_mod' k 105
  have small := check_short first second ⟨r, by omega⟩
  change zeros (phaseError true first second) r ≤ zeros (phaseError false first second) r ∧
    (_ < _ ↔ firstStrict first second r) at small
  by_cases empty : first = false ∧ second = false
  · obtain ⟨rfl, rfl⟩ := empty
    have eq : phaseError true false false = phaseError false false false := rfl
    rw [eq]
    simp [firstStrict]
  · have active : first = true ∨ second = true := by
      cases first <;> cases second <;> simp_all
    have h105 : firstStrict first second 105 := by
      rcases active with h | h
      · exact Or.inl ⟨h, by decide⟩
      · exact Or.inr ⟨h, by decide⟩
    have block_lt := (check_short first second (105 : Fin 106)).2.mpr h105
    change zeros (phaseError true first second) 105 <
      zeros (phaseError false first second) 105 at block_lt
    by_cases hq : q = 0
    · have hkr : k = r := by omega
      rw [hkr]
      exact small
    · have large : 105 ≤ k := by omega
      have eq₁ := zeros_multiple _ (phase_period true first second) q r
      have eq₂ := zeros_multiple _ (phase_period false first second) q r
      rw [hk] at eq₁ eq₂
      have prod_lt := Nat.mul_lt_mul_of_pos_left block_lt (Nat.pos_of_ne_zero hq)
      have counted : zeros (phaseError true first second) k <
          zeros (phaseError false first second) k := by
        rw [eq₁, eq₂]
        exact Nat.add_lt_add_of_lt_of_le prod_lt small.1
      have threshold : firstStrict first second k := by
        rcases active with h | h
        · exact Or.inl ⟨h, by omega⟩
        · exact Or.inr ⟨h, by omega⟩
      exact ⟨counted.le, iff_of_true counted threshold⟩

section Actual

variable {I : Type*} [DecidableEq I] {n : ℕ} (p : Schedule I n)
variable (mix : Bool) (init : I → Bool)

private theorem row_model (i : I) (v : ℕ) :
    rowError p mix init i v = model mix (init i) v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    rcases eq_or_ne v 0 with rfl | h
    · rw [row_zero, model_zero]
    · by_cases hv : v < 5
      · obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
        rw [row_cold p mix init i w (by omega), model_cold mix (init i) w (by omega)]
      · let w := v - 5
        have hw : w + 5 = v := by dsimp [w]; omega
        rw [← hw, row_recur, model_recur, ih w (by omega), ih (w + 1) (by omega)]

private theorem tick_model (k : ℕ) (j : Fin (n + 1)) :
    let slot := p.phase j
    (run (n := 2 * n + 1) mix p.atTick init (k * (n + 1) + j.val)).1 slot.1 =
      model mix (init slot.1) (2 * k + slot.2.toNat) := by
  dsimp only
  rw [← p.visit_phase k j]
  apply row_model

end Actual

section Channels

attribute [local instance] Classical.propDecidable

variable {C : Type*} {I : C → Type*} [∀ c, DecidableEq (I c)] {n : ℕ}
variable (schedule : ∀ c, Schedule (I c) n) (init : ∀ c, I c → Bool)
variable (j : Fin (n + 1))

/-- At the chosen phase an initially erroneous row is read in the indicated visit class. -/
def HasInitialError (second : Bool) : Prop :=
  ∃ c, let slot := (schedule c).phase j; slot.2 = second ∧ init c slot.1 = true

/-- The phase reading in period k is correct when every selected old row error is zero. -/
def Correct (mix : Bool) (k : ℕ) : Prop :=
  ∀ c, (run (n := 2 * n + 1) mix (schedule c).atTick (init c) (k * (n + 1) + j.val)).1
    ((schedule c).atTick (k * (n + 1) + j.val)) = false

/-- The number of correct readings in the first k occurrences of the chosen phase. -/
noncomputable def correctCount (mix : Bool) (k : ℕ) : ℕ := by
  classical
  exact zeros (fun t => decide (¬ Correct schedule init j mix t)) k

private theorem actual_phase (mix : Bool) (k : ℕ) :
    ¬ Correct schedule init j mix k ↔
      (HasInitialError schedule init j false ∧ model mix true (2 * k) = true) ∨
      (HasInitialError schedule init j true ∧ model mix true (2 * k + 1) = true) := by
  classical
  unfold Correct HasInitialError
  push Not
  constructor
  · rintro ⟨c, hc⟩
    rw [(schedule c).at_time, tick_model] at hc
    change ¬ model mix (init c ((schedule c).phase j).1)
      (2 * k + ((schedule c).phase j).2.toNat) = false at hc
    by_cases hi : init c ((schedule c).phase j).1 = true
    · rw [hi] at hc
      cases hs : ((schedule c).phase j).2
      · left
        exact ⟨⟨c, by simp only [hs, hi, and_self]⟩, by simpa [hs] using hc⟩
      · right
        exact ⟨⟨c, by simp only [hs, hi, and_self]⟩, by simpa [hs] using hc⟩
    · have hi' : init c ((schedule c).phase j).1 = false := by
        rw [← Bool.not_eq_true]
        exact hi
      rw [hi', model_false] at hc
      exact (hc rfl).elim
  · rintro (⟨⟨c, hs, hi⟩, hw⟩ | ⟨⟨c, hs, hi⟩, hw⟩)
    all_goals refine ⟨c, ?_⟩
    all_goals rw [(schedule c).at_time, tick_model]
    all_goals simpa [hs, hi] using hw

private theorem correctCount_model (mix : Bool) (k : ℕ) :
    correctCount schedule init j mix k =
      zeros (phaseError mix (decide (HasInitialError schedule init j false))
        (decide (HasInitialError schedule init j true))) k := by
  classical
  unfold correctCount
  congr 1
  funext t
  rw [Bool.eq_iff_iff, decide_eq_true_eq, phaseError, Bool.or_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, actual_phase]

/-- Old-error output gives at least as many correct readings on every phase prefix.
Strict improvement starts at ten visits for the first class and five for the second class. -/
theorem prefix_dominance (k : ℕ) :
    correctCount schedule init j true k ≤ correctCount schedule init j false k ∧
      (correctCount schedule init j true k < correctCount schedule init j false k ↔
        (HasInitialError schedule init j false ∧ 10 ≤ k) ∨
        (HasInitialError schedule init j true ∧ 5 ≤ k)) := by
  classical
  rw [correctCount_model, correctCount_model]
  have h := model_prefix (decide (HasInitialError schedule init j false))
    (decide (HasInitialError schedule init j true)) k
  simpa only [firstStrict, decide_eq_true_eq] using h

private theorem actual_full_window (mix : Bool) (start : ℕ) :
    correctCount schedule init j mix (start + 105) - correctCount schedule init j mix start =
      correctCount schedule init j mix 105 := by
  rw [correctCount_model, correctCount_model, correctCount_model]
  let err := phaseError mix (decide (HasInitialError schedule init j false))
    (decide (HasInitialError schedule init j true))
  have hp : Function.Periodic err 105 := phase_period _ _ _
  change zeros err (start + 105) - zeros err start = zeros err 105
  have hsum : zeros err (start + 105) = zeros err start + zeros err 105 := by
    rw [Nat.add_comm start, zeros_add]
    have eq : (fun i => err (105 + i)) = err := by
      funext i
      rw [Nat.add_comm]
      exact hp i
    rw [eq, Nat.add_comm]
  rw [hsum, Nat.add_sub_cancel_left]

/-- Exact error counts in any window of 105 occurrences of the chosen phase. -/
theorem period_errors (start : ℕ) :
    let first := HasInitialError schedule init j false
    let second := HasInitialError schedule init j true
    (105 - (correctCount schedule init j true (start + 105) -
        correctCount schedule init j true start) =
      if first ∧ second then 75 else if first ∨ second then 50 else 0) ∧
    (105 - (correctCount schedule init j false (start + 105) -
        correctCount schedule init j false start) =
      (if first then 21 else 0) + (if second then 21 else 0)) := by
  dsimp only
  rw [actual_full_window, actual_full_window, correctCount_model, correctCount_model]
  have h := check_period (decide (HasInitialError schedule init j false))
    (decide (HasInitialError schedule init j true))
  by_cases hf : HasInitialError schedule init j false <;>
    by_cases hs : HasInitialError schedule init j true <;>
    simpa [mixedErrors, swapErrors, hf, hs] using h

end Channels

end D5.S3.ObserverMemory.Dynamics.DoubleVisitQueue
