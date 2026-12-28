/- GID: D5/S3/Combinatorics/Polycubes/GroupedFillTick
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedFillTick
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Polycubes/GroupedFillTick.rectangle_tick_eq; instance=D5/S3/Combinatorics/Polycubes/GroupedFillTick.four_singletons_tick_two
   digest: A bounded signed-score table evaluates the exact cooperative fill tick. -/

import D5.S3.Combinatorics.Polycubes.ComplementaryFillShift
import D5.S3.Combinatorics.Polycubes.MembershipParityFill
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.Abel
import Mathlib.Data.Vector.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.Sort

/-! An exact fill-tick readout from the reachable signed-score vectors of a supplied cover. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedFillTick

open CooperativeFillTime ConvexFillRate OrderedFillProbe FillTimePeriodicity
open ComplementaryFillShift MembershipParityFill
open scoped BigOperators

def cubeIndex (b : Nat) : (m : Nat) → (Fin m → Fin b) ≃ Fin (b ^ m)
  | 0 => {
      toFun := fun _ => 0
      invFun := fun _ i => i.elim0
      left_inv := fun f => funext fun i => i.elim0
      right_inv := fun i => Fin.ext (by
        change 0 = i.val
        have hi : i.val < 1 := by simpa only [Nat.pow_zero] using i.isLt
        omega) }
  | m + 1 =>
    (Fin.consEquiv (fun _ : Fin (m + 1) => Fin b)).symm.trans
      (((Equiv.refl (Fin b)).prodCongr (cubeIndex b m)).trans
        (finProdFinEquiv.trans (finCongr (by rw [Nat.pow_succ, Nat.mul_comm]))))

private theorem cubeIndex_lt_of_head_lt {b m : Nat} (x y : Fin (m + 1) → Fin b) (h : x 0 < y 0) :
    cubeIndex b (m + 1) x < cubeIndex b (m + 1) y := by
  change (cubeIndex b m (Fin.tail x)).val + b ^ m * (x 0).val <
    (cubeIndex b m (Fin.tail y)).val + b ^ m * (y 0).val
  calc
    _ < b ^ m + b ^ m * (x 0).val :=
      Nat.add_lt_add_right (cubeIndex b m (Fin.tail x)).isLt _
    _ = b ^ m * ((x 0).val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ b ^ m * (y 0).val := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)
    _ ≤ _ := Nat.le_add_left _ _

private def orderedCells (n : Nat) (forward : Bool) : List (Fin n) :=
  if forward then List.finRange n else (List.finRange n).reverse

private theorem orderedCells_predecessor {n : Nat} (forward : Bool) (before after : List (Fin n)) (cell p : Fin n)
    (split : orderedCells n forward = before ++ cell :: after)
    (precedes : if forward then p < cell else cell < p) :
    p ∉ cell :: after := by
  intro occurs
  have differs : p ≠ cell := by
    intro same
    subst p
    cases forward <;> simp at precedes
  have later : p ∈ after := (List.mem_cons.mp occurs).resolve_left differs
  cases forward with
  | false =>
    have order : (orderedCells n false).Pairwise (fun x y => y < x) :=
      (List.sortedLT_finRange n).reverse.pairwise
    rw [split] at order
    have reverse := (List.pairwise_append.mp order).2.1
    have hp := (List.pairwise_cons.mp reverse).1 p later
    exact (not_lt_of_gt (by simpa using precedes)) hp
  | true =>
    have order : (orderedCells n true).Pairwise (fun x y => x < y) :=
      (List.sortedLT_finRange n).pairwise
    rw [split] at order
    have forward := (List.pairwise_append.mp order).2.1
    have hp := (List.pairwise_cons.mp forward).1 p later
    exact (not_lt_of_gt (by simpa using precedes)) hp

private def encodeCube {m Q : Nat} (x : Fin m → Int) (h : ∀ j, -(Q : Int) ≤ x j ∧ x j ≤ Q) :
    Fin m → Fin (2 * Q + 1) := fun j =>
  ⟨(x j + Q).toNat, by have hb := h j; omega⟩

private def decodeCube {m Q : Nat} (x : Fin m → Fin (2 * Q + 1)) : Fin m → Int :=
  fun j => (x j).val -(Q : Int)

private theorem decode_encodeCube {m Q : Nat} (x : Fin m → Int) (h : ∀ j, -(Q : Int) ≤ x j ∧ x j ≤ Q) :
    decodeCube (encodeCube x h) = x := by
  funext j
  have hj := h j
  simp only [decodeCube, encodeCube]
  omega

private theorem mem_orderedCells {n : Nat} (forward : Bool) (cell : Fin n) : cell ∈ orderedCells n forward := by
  cases forward <;> simp [orderedCells, List.mem_finRange]

set_option autoImplicit false

private def scan {n : Nat} (pred : Fin n → Option (Fin n)) (delta : Fin n → Int) :
    List (Fin n) → Vector Int n → Vector Int n
  | [], table => table
  | cell :: rest, table =>
    let value := (pred cell).elim 0 table.get + delta cell
    scan pred delta rest (table.set cell.val value cell.isLt)

private theorem scan_eq {n : Nat} (pred : Fin n → Option (Fin n)) (delta ref : Fin n → Int)
    (valid : ∀ cell, ref cell = (pred cell).elim 0 ref + delta cell)
    (cells : List (Fin n)) (table : Vector Int n)
    (known : ∀ cell ∉ cells, table.get cell = ref cell)
    (ordered : ∀ (before after : List (Fin n)) cell p,
      cells = before ++ cell :: after → pred cell = some p → p ∉ cell :: after) :
    ∀ cell, (scan pred delta cells table).get cell = ref cell := by
  induction cells generalizing table with
  | nil => exact fun cell => known cell (by simp)
  | cons first rest ih =>
    rw [scan]
    apply ih
    · intro cell outside
      by_cases same : cell = first
      · subst cell
        change (table.set first.val _ first.isLt)[first.val] = _
        rw [Vector.getElem_set_self, valid first]
        cases h : pred first with
        | none => simp
        | some p =>
          have prev : p ∉ first :: rest := ordered [] rest first p rfl h
          simp [known p prev]
      · change (table.set first.val _ first.isLt)[cell.val] = _
        rw [Vector.getElem_set_ne _ _ (Ne.symm (fun h => same (Fin.ext h)))]
        exact known cell (by simp [same, outside])
    · intro before after cell p shape hp
      exact ordered (first :: before) after cell p (congrArg (List.cons first) shape) hp

private def distanceIndex {m Q : Nat} (x : Fin (m + 1) → Int)
    (h : ∀ j, -(Q : Int) ≤ x j ∧ x j ≤ Q) : Fin ((2 * Q + 1) ^ (m + 1)) :=
  cubeIndex (2 * Q + 1) (m + 1) (encodeCube x h)

private def indexPoint {m Q : Nat} (x : Fin ((2 * Q + 1) ^ (m + 1))) :
    Fin (m + 1) → Int := decodeCube ((cubeIndex (2 * Q + 1) (m + 1)).symm x)

private theorem point_distanceIndex {m Q : Nat} (x : Fin (m + 1) → Int)
    (h : ∀ j, -(Q : Int) ≤ x j ∧ x j ≤ Q) :
    indexPoint (distanceIndex x h) = x := by
  unfold indexPoint distanceIndex
  rw [Equiv.symm_apply_apply, decode_encodeCube]

private def translate {m Q : Nat} (v : Fin (m + 1) → Int) (shift : Nat)
    (x : Fin ((2 * Q + 1) ^ (m + 1))) : Fin (m + 1) → Int :=
  fun j => indexPoint (Q := Q) (m := m) x j - (shift : Int) * v j

private def translateIndex {m Q : Nat} (v : Fin (m + 1) → Int) (shift : Nat)
    (x : Fin ((2 * Q + 1) ^ (m + 1))) : Option (Fin ((2 * Q + 1) ^ (m + 1))) :=
  let point := translate (Q := Q) (m := m) v shift x
  if h : ∀ j, -(Q : Int) ≤ point j ∧ point j ≤ Q then some (distanceIndex point h)
  else none

private theorem translateIndex_spec {m Q : Nat} (v : Fin (m + 1) → Int) (shift : Nat)
    (x p : Fin ((2 * Q + 1) ^ (m + 1))) (h : translateIndex (Q := Q) (m := m) v shift x = some p) :
    indexPoint (Q := Q) (m := m) p = translate (Q := Q) (m := m) v shift x := by
  unfold translateIndex at h
  dsimp only at h
  split at h
  · have hp := Option.some.inj h
    subst p
    exact point_distanceIndex _ _
  · contradiction

private theorem predecessor_forward {m Q : Nat} (v : Fin (m + 1) → Int) (x p : Fin ((2 * Q + 1) ^ (m + 1)))
    (positive : v 0 = 1) (h : translateIndex (Q := Q) (m := m) v 1 x = some p) :
    p < x := by
  let xVec := (cubeIndex (2 * Q + 1) (m + 1)).symm x
  let pVec := (cubeIndex (2 * Q + 1) (m + 1)).symm p
  suffices pVec 0 < xVec 0 by
    simpa [pVec, xVec] using cubeIndex_lt_of_head_lt pVec xVec this
  have head := congrFun (translateIndex_spec (Q := Q) (m := m) v 1 x p h) 0
  change ((pVec 0).val : Int) - Q = ((xVec 0).val : Int) - Q - 1 * v 0 at head
  rw [positive] at head
  change (pVec 0).val < (xVec 0).val
  omega

private theorem predecessor_reverse {m Q : Nat} (v : Fin (m + 1) → Int) (x p : Fin ((2 * Q + 1) ^ (m + 1)))
    (negative : v 0 = -1) (h : translateIndex (Q := Q) (m := m) v 1 x = some p) :
    x < p := by
  let xVec := (cubeIndex (2 * Q + 1) (m + 1)).symm x
  let pVec := (cubeIndex (2 * Q + 1) (m + 1)).symm p
  suffices xVec 0 < pVec 0 by
    simpa [pVec, xVec] using cubeIndex_lt_of_head_lt xVec pVec this
  have head := congrFun (translateIndex_spec (Q := Q) (m := m) v 1 x p h) 0
  change ((pVec 0).val : Int) - Q = ((xVec 0).val : Int) - Q - 1 * v 0 at head
  rw [negative] at head
  change (xVec 0).val < (pVec 0).val
  omega

private theorem lookup_translate {m Q : Nat} (v : Fin (m + 1) → Int) (shift : Nat)
    (f : (Fin (m + 1) → Int) → Int)
    (outside : ∀ y, ¬ (∀ j, -(Q : Int) ≤ y j ∧ y j ≤ (Q : Int)) → f y = 0)
    (x : Fin ((2 * Q + 1) ^ (m + 1))) :
    (translateIndex (Q := Q) (m := m) v shift x).elim 0
        (fun p => f (indexPoint (Q := Q) (m := m) p)) =
      f (translate (Q := Q) (m := m) v shift x) := by
  unfold translateIndex
  dsimp only
  split
  · exact congrArg f (point_distanceIndex _ _)
  · rw [outside _ ‹_›]
    rfl

private def updateColumn {m Q : Nat} (v : Fin (m + 1) → Int) (n : Nat)
    (prior : Vector Int ((2 * Q + 1) ^ (m + 1))) :
    Vector Int ((2 * Q + 1) ^ (m + 1)) :=
  let pred := translateIndex (Q := Q) (m := m) v 1
  let expired := translateIndex (Q := Q) (m := m) v (n + 1)
  let delta := fun x => prior.get x - (expired x).elim 0 prior.get
  scan pred delta (orderedCells ((2 * Q + 1) ^ (m + 1)) (decide (v 0 = 1)))
    (Vector.replicate _ 0)

private theorem updateColumn_eq {m Q : Nat} (v : Fin (m + 1) → Int) (n : Nat)
    (prior : Vector Int ((2 * Q + 1) ^ (m + 1))) (vsign : v 0 = 1 ∨ v 0 = -1)
    (b C : (Fin (m + 1) → Int) → Int)
    (priorExact : ∀ x, prior.get x = b (indexPoint (Q := Q) (m := m) x))
    (bOutside : ∀ y, ¬ (∀ j, -(Q : Int) ≤ y j ∧ y j ≤ (Q : Int)) → b y = 0)
    (cOutside : ∀ y, ¬ (∀ j, -(Q : Int) ≤ y j ∧ y j ≤ (Q : Int)) → C y = 0)
    (step : ∀ x : Fin ((2 * Q + 1) ^ (m + 1)),
      C (indexPoint (Q := Q) (m := m) x) =
        C (translate (Q := Q) (m := m) v 1 x) +
          (b (indexPoint (Q := Q) (m := m) x) -
           b (translate (Q := Q) (m := m) v (n + 1) x))) :
    ∀ x, (updateColumn (Q := Q) (m := m) v n prior).get x =
      C (indexPoint (Q := Q) (m := m) x) := by
  unfold updateColumn
  apply scan_eq
  · intro cell
    have equality : prior.get = (fun x => b (indexPoint (Q := Q) (m := m) x)) := funext priorExact
    simpa only [equality, lookup_translate v 1 C cOutside,
      lookup_translate v (n + 1) b bOutside] using step cell
  · intro x notVisited
    exact False.elim (notVisited (mem_orderedCells _ x))
  · intro before after cell p shape edge
    refine orderedCells_predecessor _ before after cell p shape ?_
    rcases vsign with positive | negative
    · simpa [positive] using predecessor_forward v cell p positive edge
    · have notOne : v 0 ≠ 1 := by omega
      simpa [notOne] using predecessor_reverse v cell p negative edge

private def window {A : Type} [AddCommGroup A] (b : A → Int)
    (x v : A) (n : Nat) : Int :=
  ∑ i ∈ Finset.range (n + 1), b (x - i • v)

private theorem window_step {A : Type} [AddCommGroup A] (b : A → Int) (x v : A) (n : Nat) :
    window b x v n = window b (x - v) v n + (b x - b (x - (n + 1) • v)) := by
  unfold window
  rw [Finset.sum_range_succ' (f := fun i : Nat => b (x - i • v)),
    Finset.sum_range_succ (f := fun i : Nat => b (x - v - i • v))]
  have shift (i : Nat) : x - (i + 1) • v = x - v - i • v := by
    rw [add_nsmul, one_nsmul]
    abel
  simp only [shift, zero_nsmul, sub_zero]
  abel

private def inCube {m : Nat} (B : Nat) (x : Fin (m + 1) → Int) : Prop :=
  ∀ j, -(B : Int) ≤ x j ∧ x j ≤ (B : Int)

private theorem window_outside {m : Nat} (v : Fin (m + 1) → Int) (n B Q : Nat)
    (sign : ∀ j, v j = 1 ∨ v j = -1) (room : B + n ≤ Q)
    (b : (Fin (m + 1) → Int) → Int) (support : ∀ x, ¬inCube B x → b x = 0)
    (x : Fin (m + 1) → Int) (outside : ¬inCube Q x) :
    window b x v n = 0 := by
  unfold window
  apply Finset.sum_eq_zero
  intro i hi
  have hn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  apply support
  intro inside
  apply outside
  intro j
  have h := inside j
  change -(B : Int) ≤ x j - (i : Int) * v j ∧ x j - (i : Int) * v j ≤ (B : Int) at h
  rcases sign j with plus | minus
  · rw [plus, Int.mul_one] at h
    exact ⟨by omega, by omega⟩
  · rw [minus, Int.mul_neg, Int.mul_one] at h
    exact ⟨by omega, by omega⟩

private theorem translated_nsmul {m Q : Nat} (v : Fin (m + 1) → Int) (shift : Nat)
    (x : Fin ((2 * Q + 1) ^ (m + 1))) :
    translate (Q := Q) (m := m) v shift x = indexPoint (Q := Q) (m := m) x - shift • v := by
  rfl

private theorem column_window {m Q B : Nat} (v : Fin (m + 1) → Int) (n : Nat)
    (prior : Vector Int ((2 * Q + 1) ^ (m + 1))) (sign : ∀ j, v j = 1 ∨ v j = -1)
    (room : B + n ≤ Q) (b : (Fin (m + 1) → Int) → Int)
    (priorExact : ∀ x, prior.get x = b (indexPoint (Q := Q) (m := m) x))
    (bOutside : ∀ y, ¬inCube B y → b y = 0) :
    ∀ x, (updateColumn (Q := Q) (m := m) v n prior).get x =
      window b (indexPoint (Q := Q) (m := m) x) v n := by
  apply updateColumn_eq v n prior (sign 0) b (fun y => window b y v n) priorExact
  · intro y outside
    apply bOutside
    intro inside
    apply outside
    intro j
    have h := inside j
    exact ⟨by omega, by omega⟩
  · exact window_outside v n B Q sign room b bOutside
  · intro x
    rw [translated_nsmul, translated_nsmul, one_nsmul]
    exact window_step b _ v n

private def advance {m Q : Nat} (v : Fin (m + 1) → Int) (n : Nat)
    (prior : Vector Int ((2 * Q + 1) ^ (m + 1))) :=
  (updateColumn (Q := Q) (m := m) v n prior).map (fun z => if 0 < z then (1 : Int) else 0)

private theorem indicator_window {A : Type} [AddCommGroup A] (p : A → Prop)
    [DecidablePred p] (x v : A) (n : Nat) :
    0 < window (fun y => if p y then 1 else 0) x v n ↔ ∃ i ≤ n, p (x - i • v) := by
  unfold window
  constructor
  · intro h
    by_contra! noWitness
    have zero : (∑ i ∈ Finset.range (n + 1), if p (x - i • v) then (1 : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact ite_eq_right (noWitness i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    exact (lt_irrefl _ (zero ▸ h))
  · rintro ⟨i, hi, hvalid⟩
    apply Finset.sum_pos'
    · intro j _
      change 0 ≤ (if p (x - j • v) then (1 : Int) else 0)
      split <;> omega
    · exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi), by simp [hvalid]⟩

private theorem advance_eq {m Q B : Nat} (v : Fin (m + 1) → Int) (n : Nat)
    (prior : Vector Int ((2 * Q + 1) ^ (m + 1))) (sign : ∀ j, v j = 1 ∨ v j = -1)
    (room : B + n ≤ Q) (p : (Fin (m + 1) → Int) → Prop) [DecidablePred p]
    (priorExact : ∀ x, prior.get x = if p (indexPoint (Q := Q) (m := m) x) then (1 : Int) else 0)
    (support : ∀ y, p y → inCube B y) :
    ∀ x, (advance (Q := Q) (m := m) v n prior).get x = 1 ↔
      ∃ i ≤ n, p (indexPoint (Q := Q) (m := m) x - i • v) := by
  intro x
  have outside : ∀ y, ¬inCube B y → (if p y then (1 : Int) else 0) = 0 :=
    fun y h => ite_eq_right (fun h' => h (support y h'))
  have w := column_window v n prior sign room (fun y => if p y then 1 else 0) priorExact outside x
  change ((updateColumn (Q := Q) (m := m) v n prior).map _)[x.val] = 1 ↔ _
  rw [Vector.getElem_map]
  change (if 0 < (updateColumn (Q := Q) (m := m) v n prior).get x then (1 : Int) else 0) = 1 ↔ _
  rw [w, ite_eq_left_iff]
  simpa using indicator_window p (indexPoint (Q := Q) (m := m) x) v n

structure ScoreColumn (m : Nat) where
  vector : Fin (m + 1) → Int
  cap : Nat
  isSign : ∀ j, vector j = 1 ∨ vector j = -1

def capacity {m : Nat} (columns : List (ScoreColumn m)) : Nat :=
  (columns.map ScoreColumn.cap).sum

def reachable {m : Nat} : List (ScoreColumn m) → (Fin (m + 1) → Int) → Prop
  | [], x => x = 0
  | c :: rest, x => ∃ i : Fin (c.cap + 1), reachable rest (x - i.val • c.vector)

private instance {m : Nat} (columns : List (ScoreColumn m)) (x : Fin (m + 1) → Int) :
    Decidable (reachable columns x) := by
  induction columns generalizing x with
  | nil => exact inferInstanceAs (Decidable (x = 0))
  | cons c rest ih =>
    change Decidable (∃ i : Fin (c.cap + 1), reachable rest (x - i.val • c.vector))
    letI : DecidablePred (fun i : Fin (c.cap + 1) => reachable rest (x - i.val • c.vector)) :=
      fun _ => ih _
    infer_instance

private theorem reachable_bounded {m : Nat} (columns : List (ScoreColumn m)) (x : Fin (m + 1) → Int)
    (h : reachable columns x) : inCube (capacity columns) x := by
  induction columns generalizing x with
  | nil =>
    change x = 0 at h
    subst x
    intro j
    simp [capacity]
  | cons c rest ih =>
    obtain ⟨i, proof⟩ := h
    intro j
    have bound := ih _ proof j
    have hi := i.isLt
    change -(capacity rest : Int) ≤ x j - (i.val : Int) * c.vector j ∧
        x j - (i.val : Int) * c.vector j ≤ (capacity rest : Int) at bound
    have size : capacity (c :: rest) = c.cap + capacity rest := rfl
    rw [size]
    rcases c.isSign j with hsign | hsign
    · rw [hsign, Int.mul_one] at bound
      exact ⟨by omega, by omega⟩
    · rw [hsign, Int.mul_neg, Int.mul_one] at bound
      exact ⟨by omega, by omega⟩

private def scoreTable {m Q : Nat} :
    List (ScoreColumn m) → Vector Int ((2 * Q + 1) ^ (m + 1))
  | [] => Vector.ofFn (fun x => if indexPoint (Q := Q) (m := m) x = 0 then 1 else 0)
  | c :: rest => advance (Q := Q) c.vector c.cap (scoreTable rest)

private theorem scoreTable_spec {m Q : Nat} (columns : List (ScoreColumn m)) (room : capacity columns ≤ Q) :
    ∀ x, (scoreTable (Q := Q) columns).get x =
      if reachable columns (indexPoint (Q := Q) (m := m) x) then 1 else 0 := by
  induction columns with
  | nil =>
    intro x
    exact Vector.getElem_ofFn x.isLt
  | cons c rest ih =>
    have bound : capacity rest + c.cap ≤ Q := by
      simpa [capacity, Nat.add_comm] using room
    have correct := advance_eq c.vector c.cap (scoreTable (Q := Q) rest) c.isSign bound
      (reachable rest) (ih (by omega)) (reachable_bounded rest)
    intro x
    have same : reachable (c :: rest) (indexPoint (Q := Q) (m := m) x) ↔
        ∃ i ≤ c.cap, reachable rest (indexPoint (Q := Q) (m := m) x - i • c.vector) := by
      constructor
      · rintro ⟨i, h⟩
        exact ⟨i.val, Nat.lt_succ_iff.mp i.isLt, h⟩
      · rintro ⟨i, hi, h⟩
        exact ⟨⟨i, Nat.lt_succ_iff.mpr hi⟩, h⟩
    by_cases h : reachable (c :: rest) (indexPoint (Q := Q) (m := m) x)
    · rw [ite_eq_left h]
      exact (correct x).mpr (same.mp h)
    · rw [ite_eq_right h]
      have different : (advance (Q := Q) c.vector c.cap (scoreTable (Q := Q) rest)).get x ≠ 1 :=
        fun exactOne => h (same.mpr ((correct x).mp exactOne))
      change (advance (Q := Q) c.vector c.cap (scoreTable (Q := Q) rest)).get x = _
      unfold advance at different ⊢
      change ((updateColumn (Q := Q) (m := m) c.vector c.cap (scoreTable (Q := Q) rest)).map _)[x.val] ≠ 1 at different
      change ((updateColumn (Q := Q) (m := m) c.vector c.cap (scoreTable (Q := Q) rest)).map _)[x.val] = 0
      rw [Vector.getElem_map] at different ⊢
      split <;> simp_all

private theorem reachable_groups {G : Type} [DecidableEq G] {m : Nat}
    (col : G → ScoreColumn m) (groups : List G) (distinct : groups.Nodup)
    (x : Fin (m + 1) → Int) :
    reachable (groups.map col) x ↔ ∃ counts : G → Nat,
      (∀ g ∈ groups, counts g ≤ (col g).cap) ∧
      x = ∑ g ∈ groups.toFinset, counts g • (col g).vector := by
  induction groups generalizing x with
  | nil => simp [reachable]
  | cons g rest ih =>
    rw [List.nodup_cons] at distinct
    have fresh : g ∉ rest.toFinset := by simpa using distinct.1
    rw [List.map_cons, List.toFinset_cons]
    change (∃ i : Fin ((col g).cap + 1), reachable (rest.map col) (x - i.val • (col g).vector)) ↔ _
    constructor
    · rintro ⟨i, h⟩
      obtain ⟨counts, bound, sumEq⟩ := (ih distinct.2 _).mp h
      let picked := Function.update counts g i.val
      have pickedOther (u : G) (hu : u ∈ rest.toFinset) : picked u = counts u := by
        have different : u ≠ g := fun same => fresh (same ▸ hu)
        exact Function.update_of_ne different _ _
      refine ⟨picked, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with same | inRest
        · subst u
          simpa [picked] using Nat.lt_succ_iff.mp i.isLt
        · rw [pickedOther u (List.mem_toFinset.mpr inRest)]
          exact bound u inRest
      · rw [Finset.sum_insert fresh]
        have stays : (∑ u ∈ rest.toFinset, picked u • (col u).vector) =
            ∑ u ∈ rest.toFinset, counts u • (col u).vector := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [pickedOther u hu]
        rw [stays, ← sumEq]
        simp only [picked, Function.update_self]
        abel
    · rintro ⟨counts, bound, eqn⟩
      let choice : Fin ((col g).cap + 1) := ⟨counts g, Nat.lt_succ_iff.mpr (bound g (by simp))⟩
      refine ⟨choice, (ih distinct.2 _).mpr ⟨counts, fun u hu => bound u (by simp [hu]), ?_⟩⟩
      rw [Finset.sum_insert fresh] at eqn
      change x - counts g • (col g).vector = _
      rw [eqn]
      abel
def groupList {k : ℕ} (M : Finset (Finset (Fin k))) :
    List (Finset (Finset (Fin k))) :=
  ((List.finRange k).map (mask M)).dedup

private theorem groupList_spec {k : ℕ} (M : Finset (Finset (Fin k))) : (groupList M).toFinset = groups M := by
  ext W
  simp [groupList, groups, List.mem_map, Finset.mem_image, List.mem_finRange]

private theorem group_count_iff {k : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ) (W : Finset (Finset (Fin k))) (y : ℤ) :
    low M r W ≤ y ∧ y ≤ high M r W ∧ (y - low M r W) % 2 = 0 ↔
      ∃ t : ℕ, t ≤ (axesAt M W).card * (r / 2) ∧ y = low M r W + 2 * t := by
  have bounds : high M r W = low M r W + 2 * (((axesAt M W).card * (r / 2) : ℕ) : ℤ) :=
    span (axesAt M W).card r
  rw [bounds]
  constructor
  · intro h
    refine ⟨((y - low M r W) / 2).toNat, ?_, ?_⟩ <;> omega
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by omega, by omega, by omega⟩

/-- The row sign is one when the row belongs to the membership pattern and negative one otherwise. -/
def rowSign {k m : Nat} (rows : Fin (m + 1) → Finset (Fin k))
    (W : Finset (Finset (Fin k))) (j : Fin (m + 1)) : Int :=
  if rows j ∈ W then 1 else -1

def groupColumn {k m : Nat} (M : Finset (Finset (Fin k))) (r : Nat)
    (rows : Fin (m + 1) → Finset (Fin k)) (W : Finset (Finset (Fin k))) : ScoreColumn m where
  vector := rowSign rows W
  cap := (axesAt M W).card * (r / 2)
  isSign := by intro j; unfold rowSign; split <;> simp

def rowOffset {k m : Nat} (M : Finset (Finset (Fin k))) (r : Nat)
    (rows : Fin (m + 1) → Finset (Fin k)) (j : Fin (m + 1)) : Int :=
  ∑ W ∈ groups M, rowSign rows W j * low M r W

theorem grouped_scores_iff {k m : Nat} (M : Finset (Finset (Fin k))) (r : Nat)
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (z : Int) :
    (∃ y : Finset (Finset (Fin k)) → Int,
      (∀ W ∈ groups M, low M r W ≤ y W ∧ y W ≤ high M r W ∧
        (y W - low M r W) % 2 = 0) ∧
      (∀ S ∈ M, z ≤ ∑ W ∈ groups M, (if S ∈ W then 1 else -1) * y W)) ↔
    ∃ x : Fin (m + 1) → Int,
      reachable ((groupList M).map (groupColumn M r (fun j => (rows j).val))) x ∧
      ∀ j, z ≤ rowOffset M r (fun j => (rows j).val) j + 2 * x j := by
  let row := fun j => (rows j).val
  let col := groupColumn M r row
  have noDuplicates : (groupList M).Nodup := List.nodup_dedup _
  have hmem (W : Finset (Finset (Fin k))) : W ∈ groupList M ↔ W ∈ groups M := by
    rw [← groupList_spec M, List.mem_toFinset]
  have arithmetic (counts : Finset (Finset (Fin k)) → Nat) (j : Fin (m + 1)) :
      (∑ W ∈ groups M, rowSign row W j * (low M r W + 2 * (counts W : Int))) =
        rowOffset M r row j + 2 * (∑ W ∈ groups M, counts W • (col W).vector) j := by
    unfold rowOffset
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_apply]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro W hW
    change rowSign row W j * (2 * (counts W : Int)) =
      2 * ((counts W : Int) * rowSign row W j)
    ring
  constructor
  · rintro ⟨y, bounds, score⟩
    let counts := fun W => ((y W - low M r W) / 2).toNat
    have repr (W : Finset (Finset (Fin k))) (hW : W ∈ groups M) :
        counts W ≤ (col W).cap ∧ y W = low M r W + 2 * (counts W : Int) := by
      obtain ⟨t, ht, eqn⟩ := (group_count_iff M r W (y W)).mp (bounds W hW)
      have same : counts W = t := by dsimp [counts]; omega
      rw [same]
      exact ⟨ht, eqn⟩
    refine ⟨∑ W ∈ groups M, counts W • (col W).vector, ?_, ?_⟩
    · apply (reachable_groups col (groupList M) noDuplicates _).mpr
      exact ⟨counts, fun W hW => (repr W ((hmem W).mp hW)).1, by rw [groupList_spec]⟩
    · intro j
      rw [← arithmetic]
      refine (score (row j) (rows j).property).trans_eq ?_
      apply Finset.sum_congr rfl
      intro W hW
      rw [← (repr W hW).2]
      rfl
  · rintro ⟨x, reach, score⟩
    obtain ⟨counts, bounds, hsum⟩ := (reachable_groups col (groupList M) noDuplicates x).mp reach
    rw [groupList_spec] at hsum
    refine ⟨fun W => low M r W + 2 * (counts W : Int), ?_, ?_⟩
    · intro W hW
      exact (group_count_iff M r W _).mpr ⟨counts W, bounds W ((hmem W).mpr hW), rfl⟩
    · intro S hS
      obtain ⟨j, hj⟩ := complete ⟨S, hS⟩
      have hv : row j = S := congrArg Subtype.val hj
      have h := score j
      rw [hsum, ← arithmetic] at h
      simpa [rowSign, hv] using h

def rowMinimum {m : Nat} (x : Fin (m + 1) → Int) : Int :=
  (Finset.univ.image x).min' (Finset.univ_nonempty.image x)

theorem le_rowMinimum {m : Nat} (x : Fin (m + 1) → Int) (z : Int) :
    z ≤ rowMinimum x ↔ ∀ j, z ≤ x j := by
  unfold rowMinimum
  rw [Finset.le_min'_iff]
  simp

private def candidateAt {m Q : Nat} (table : Vector Int ((2 * Q + 1) ^ (m + 1)))
    (offset : Fin (m + 1) → Int) (x : Fin ((2 * Q + 1) ^ (m + 1))) : Option Int :=
  if table.get x = 1 then some (rowMinimum (fun j => offset j + 2 * indexPoint (m := m) (Q := Q) x j))
  else none

private def chooseMaximum (a b : Option Int) : Option Int :=
  match a, b with
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)

def achieves (value : Option Int) (z : Int) : Prop := ∃ actual, value = some actual ∧ z ≤ actual

private theorem achieves_chooseMaximum (a b : Option Int) (z : Int) :
    achieves (chooseMaximum a b) z ↔ achieves a z ∨ achieves b z := by
  cases a <;> cases b <;> simp [chooseMaximum, achieves, le_max_iff]

def best (xs : List (Option Int)) : Option Int :=
  xs.foldr chooseMaximum none

theorem achieves_best (xs : List (Option Int)) (z : Int) :
    achieves (best xs) z ↔ ∃ x ∈ xs, achieves x z := by
  induction xs with
  | nil => simp [best, achieves]
  | cons head tail ih =>
    change achieves (chooseMaximum head (best tail)) z ↔ _
    rw [achieves_chooseMaximum, ih]
    simp

private theorem best_score_spec {m Q : Nat} (table : Vector Int ((2 * Q + 1) ^ (m + 1))) (offset : Fin (m + 1) → Int) (z : Int) :
    achieves (best ((List.finRange ((2 * Q + 1) ^ (m + 1))).map (candidateAt (m := m) (Q := Q) table offset))) z ↔
    ∃ x, table.get x = 1 ∧ ∀ j, z ≤ offset j + 2 * indexPoint (m := m) (Q := Q) x j := by
  rw [achieves_best]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_,⟨x,_,rfl⟩,h⟩
    by_cases ht : table.get x = 1
    · exact ⟨x, ht, (le_rowMinimum _ _).mp (by simpa [candidateAt, ht, achieves] using h)⟩
    · simp [candidateAt, ht, achieves] at h
  · rintro ⟨x,ht,h⟩
    refine ⟨_,⟨x,List.mem_finRange x,rfl⟩,?_⟩
    simpa [candidateAt, ht, achieves] using (le_rowMinimum _ _).mpr h

private theorem sum_list_eq_finset {G : Type} [DecidableEq G] (gs : List G)
    (f : G → Nat) (distinct : gs.Nodup) :
    (gs.map f).sum = ∑ g ∈ gs.toFinset, f g := by
  induction gs with
  | nil => simp
  | cons g rest ih =>
    rw [List.nodup_cons] at distinct
    rw [List.map_cons, List.sum_cons, ih distinct.2, List.toFinset_cons,
      Finset.sum_insert (by simpa using distinct.1)]

/-- The occupied membership patterns partition the numbered axes, so their fiber sizes sum to the number of axes. -/
theorem sum_axesAt {k : Nat} (M : Finset (Finset (Fin k))) :
    ∑ W ∈ groups M, (axesAt M W).card = k := by
  simpa [groups, axesAt] using
    (Finset.card_eq_sum_card_image (mask M) (Finset.univ : Finset (Fin k))).symm

theorem group_capacity {k m : Nat} (M : Finset (Finset (Fin k))) (r : Nat)
    (rows : Fin (m + 1) → Finset (Fin k)) :
    capacity ((groupList M).map (groupColumn M r rows)) = k * (r / 2) := by
  unfold capacity
  rw [List.map_map, sum_list_eq_finset (groupList M) _ (List.nodup_dedup _), groupList_spec]
  change (∑ W ∈ groups M, (axesAt M W).card * (r / 2)) = _
  rw [← Finset.sum_mul, sum_axesAt]

def groupedBest {k m : Nat} (M : Finset (Finset (Fin k))) (r : Nat)
    (rows : Fin (m + 1) → ↥M) : Option Int :=
  let Q := k * (r / 2)
  let row := fun j => (rows j).val
  let columns := (groupList M).map (groupColumn M r row)
  let table := scoreTable (Q := Q) columns
  best ((List.finRange ((2 * Q + 1) ^ (m + 1))).map (candidateAt (m := m) (Q := Q) table (rowOffset M r row)))

theorem groupedBest_correct {k m : Nat} (M : Finset (Finset (Fin k))) (r : Nat)
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (z : Int) :
    achieves (groupedBest M r rows) z ↔
      ∃ y : Finset (Finset (Fin k)) → Int,
        (∀ W ∈ groups M, low M r W ≤ y W ∧ y W ≤ high M r W ∧
          (y W - low M r W) % 2 = 0) ∧
        (∀ S ∈ M, z ≤ ∑ W ∈ groups M, (if S ∈ W then 1 else -1) * y W) := by
  rw [grouped_scores_iff M r rows complete]
  unfold groupedBest
  dsimp only
  rw [best_score_spec]
  have room := (group_capacity M r (fun j => (rows j).val)).le
  constructor
  · rintro ⟨i, h, bound⟩
    refine ⟨indexPoint i, ?_, bound⟩
    rw [scoreTable_spec _ room] at h
    by_contra miss
    simp [miss] at h
  · rintro ⟨x, h, bound⟩
    have legal := reachable_bounded _ _ h
    rw [group_capacity] at legal
    let i := distanceIndex x legal
    have decode : indexPoint i = x := point_distanceIndex x legal
    refine ⟨i, ?_, ?_⟩
    · rw [scoreTable_spec _ room, decode, ite_eq_left h]
    · rw [decode]
      exact bound

private theorem rectangleBest_eq {d k m : Nat} (L R : Fin d → Nat) (D r : Nat)
    (e : Fin k ≃ Axis L R) (hS : (signFamily L R D).Nonempty)
    (hk : (bilateralAxes L R).card ≤ D)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows)
    (hMF : M ⊆ (thresholdSigns (marginGap L R ∘ e) (2 * (D : Int) - baseCapacity L R)).image posSet)
    (hcover : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : Int) - baseCapacity L R)).image posSet,
      ∃ U ∈ M, U ⊆ S) :
    groupedBest M r rows = some (gridLevel (signFamily L R D) hS r) := by
  let level := gridLevel (signFamily L R D) hS r
  have threshold (z : Int) : achieves (groupedBest M r rows) z ↔ z ≤ level :=
    (groupedBest_correct M r rows complete z).trans
      (compressed_rectangle_scores L R D r e hS hk M z hMF hcover).symm
  obtain ⟨found, eqn, bound⟩ := (threshold level).mpr le_rfl
  have upper : found ≤ level := (threshold found).mp ⟨found, eqn, le_rfl⟩
  rwa [le_antisymm upper bound] at eqn

/-- Evaluate the least full tick using a supplied feasible cover at width `r + 1`. -/
def rectangleTick {k m : Nat} (D r : Nat)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) : Option Nat :=
  (groupedBest M r rows).map
    (fun level => ((2 * (r + 1) * D - (k : Int) * r + level) / 2).toNat)

/-- The grouped table returns the exact attainable minimum for the original rectangle. -/
theorem rectangle_tick_eq {d k m : Nat} (L R : Fin d → Nat) (D r n : Nat)
    (e : Fin k ≃ Axis L R) (hS : (signFamily L R D).Nonempty)
    (hk : (bilateralAxes L R).card ≤ D)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows)
    (hMF : M ⊆ (thresholdSigns (marginGap L R ∘ e) (2 * (D : Int) - baseCapacity L R)).image posSet)
    (hcover : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : Int) - baseCapacity L R)).image posSet,
      ∃ U ∈ M, U ⊆ S)
    (hn : AttainableBy L R (r + 1) D n)
    (hmin : ∀ s, AttainableBy L R (r + 1) D s → n ≤ s) :
    rectangleTick D r M rows = some n := by
  unfold rectangleTick
  rw [rectangleBest_eq L R D r e hS hk M rows complete hMF hcover]
  have width := Fintype.card_congr e
  have cardinal : (bilateralAxes L R).card = k := by simpa [Axis] using width.symm
  have tick := least_tick_grid_identity L R D r n hk hS hn hmin
  rw [cardinal] at tick
  change some (((2 * (r + 1) * D - (k : Int) * r + gridLevel (signFamily L R D) hS r) / 2).toNat) = some n
  rw [← tick]
  congr
  omega

def listedRows {k m : Nat} (r : Fin (m + 1) → Finset (Fin k))
    (j : Fin (m + 1)) : ↥(Finset.univ.image r) :=
  ⟨r j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def fourSingletons (j : Fin 4) : Finset (Fin 4) := {j}

/-- Four singleton rows at distance five return tick seven at width two. -/
theorem four_singletons_tick_two :
    rectangleTick 5 1 _ (listedRows fourSingletons) = some 7 := by decide +kernel

namespace RectangleScore
export D5.S3.Combinatorics.Polycubes.GroupedFillTick (rectangleBest_eq)
end RectangleScore

end D5.S3.Combinatorics.Polycubes.GroupedFillTick
