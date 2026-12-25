/- GID: D5/S3/ObserverMemory/Dynamics/ScheduledQueue
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Dynamics/ScheduledQueue
   mirror-E: none(waiver:symbolic-scheduled-queue)
   anchors: [mathlib/module/Mathlib.GroupTheory.Index]
   utility: none
   digest: Exact universal zero-window law for a scheduled additive queue. -/

import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace D5.S3.ObserverMemory.Dynamics.ScheduledQueue

variable {I A : Type*} [AddCommGroup A] {n : ℕ}
attribute [local instance] Classical.propDecidable

abbrev State (I A : Type*) (n : ℕ) := (I → A) × (Fin (n + 1) → A)

/-- Replace the selected row by the head. Add or subtract the old row to form the
outgoing word at the queue tail. -/
noncomputable def step (subtract : Bool) (i : I) : State I A n ≃+ State I A n := by
  classical
  let e := if subtract then AddEquiv.neg A else AddEquiv.refl A
  exact
    { toFun := fun s =>
        (Function.update s.1 i (s.2 0), Fin.snoc (Fin.tail s.2) (s.2 0 + e (s.1 i)))
      invFun := fun s =>
        (Function.update s.1 i (e.symm (s.2 (Fin.last n) - s.1 i)),
          Fin.cons (s.1 i) (fun j => s.2 j.castSucc))
      left_inv := by
        intro s
        apply Prod.ext
        · funext j
          by_cases hj : j = i
          · subst j
            simp
          · simp [Function.update_of_ne hj]
        · funext j
          refine Fin.cases ?_ (fun k => ?_) j
          · simp
          · simp [Fin.tail]
      right_inv := by
        intro s
        apply Prod.ext
        · funext j
          by_cases hj : j = i
          · subst j
            simp
          · simp [Function.update_of_ne hj]
        · funext j
          refine Fin.lastCases ?_ (fun k => ?_) j
          · simp
          · simp
      map_add' := by
        intro s z
        apply Prod.ext
        · funext j
          by_cases hj : j = i
          · subst j
            simp
          · simp [Function.update_of_ne hj]
        · funext j
          refine Fin.lastCases ?_ (fun k => ?_) j
          · simp
            abel
          · simp [Fin.tail, Prod.snd_add] }

/-- Time evolution from time zero for a predetermined schedule. -/
noncomputable def evolve (subtract : Bool) (schedule : ℕ → I) :
    ℕ → State I A n ≃+ State I A n
  | 0 => AddEquiv.refl _
  | t + 1 => (evolve subtract schedule t).trans (step subtract (schedule t))

private theorem step_row (subtract : Bool) (i j : I) (s : State I A n) :
    (step subtract i s).1 j = if j = i then s.2 0 else s.1 j := by
  classical
  by_cases hj : j = i
  · subst j
    simp [step]
  · simp [step, hj]

private theorem step_shift (subtract : Bool) (i : I) (s : State I A n) (j : Fin n) :
    (step subtract i s).2 j.castSucc = s.2 j.succ := by
  simp [step, Fin.tail]

private theorem queue_shift (subtract : Bool) (schedule : ℕ → I)
    (s : State I A n) (t k j : ℕ) (h : j + k < n + 1) :
    (evolve subtract schedule (t + k) s).2 ⟨j, by omega⟩ =
      (evolve subtract schedule t s).2 ⟨j + k, h⟩ := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    change (step subtract (schedule (t + k)) (evolve subtract schedule (t + k) s)).2
      (⟨j, by omega⟩ : Fin n).castSucc = _
    rw [step_shift]
    simpa only [Fin.succ_mk, Nat.add_right_comm, Nat.add_assoc] using ih (j + 1) (by omega)

/-- The current rows and the first h words of the current queue. -/
noncomputable def observation (subtract : Bool) (schedule : ℕ → I) (t h : ℕ)
    (hh : h ≤ n + 1) : State I A n →+ (I → A) × (Fin h → A) where
  toFun s := let z := evolve subtract schedule t s; (z.1, fun j => z.2 (Fin.castLE hh j))
  map_zero' := by simp [Pi.zero_def]
  map_add' s z := by simp [map_add, Pi.add_def]

private theorem observation_surjective (subtract : Bool) (schedule : ℕ → I) (t h : ℕ)
    (hh : h ≤ n + 1) : Function.Surjective (observation (A := A) subtract schedule t h hh) := by
  intro z
  let full : State I A n := (z.1, fun j => if hj : j.val < h then z.2 (j.castLT hj) else 0)
  refine ⟨(evolve subtract schedule t).symm full, ?_⟩
  change (let w := evolve subtract schedule t ((evolve subtract schedule t).symm full)
          (w.1, fun j => w.2 (Fin.castLE hh j))) = z
  rw [AddEquiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  · funext j
    exact dite_eq_left j.isLt

/-- The row history over an inclusive window vanishes exactly when its
initial rows and the queue entries read during the window vanish. -/
theorem zero_window_iff (subtract : Bool) (schedule : ℕ → I) (s : State I A n) (t h : ℕ)
    (hh : h ≤ n + 1) :
    (∀ k ≤ h, (evolve subtract schedule (t + k) s).1 = 0) ↔ observation subtract schedule t h hh s = 0 := by
  classical
  constructor
  · intro hist
    apply Prod.ext
    · exact hist 0 (Nat.zero_le _)
    · funext j
      have he := congrFun (hist (j.val + 1) (by omega)) (schedule (t + j.val))
      change (step subtract (schedule (t + j.val)) (evolve subtract schedule (t + j.val) s)).1
          (schedule (t + j.val)) = 0 at he
      rw [step_row, ite_eq_left rfl] at he
      change (evolve subtract schedule (t + j.val) s).2 ⟨0, by omega⟩ = 0 at he
      rw [queue_shift subtract schedule s t j.val 0 (by omega)] at he
      change (evolve subtract schedule t s).2 (Fin.castLE hh j) = 0
      simpa only [Nat.zero_add, Fin.castLE] using he
  · intro hz k hk
    have hr := congrArg Prod.fst hz
    have hq := congrArg Prod.snd hz
    induction k with
    | zero => exact hr
    | succ k ih =>
      funext j
      change (step subtract (schedule (t + k)) (evolve subtract schedule (t + k) s)).1 j = 0
      rw [step_row]
      split
      · change (evolve subtract schedule (t + k) s).2 ⟨0, by omega⟩ = 0
        rw [queue_shift subtract schedule s t k 0 (by omega)]
        have hzero := congrFun hq ⟨k, by omega⟩
        change (evolve subtract schedule t s).2 (Fin.castLE hh ⟨k, by omega⟩) = 0 at hzero
        simpa only [Nat.zero_add, Fin.castLE] using hzero
      · exact congrFun (ih (by omega)) j

/-- A queue that works for every initial row vector. -/
def Good (subtract : Bool) (schedule : ℕ → I) (t h : ℕ) (q : Fin (n + 1) → A) : Prop :=
  ∀ x : I → A, ∀ k ≤ h, (evolve subtract schedule (t + k) (x, q)).1 = 0

private theorem good_iff (subtract : Bool) (schedule : ℕ → I) (t h : ℕ)
    (hh : h ≤ n + 1) (q : Fin (n + 1) → A) :
    Good subtract schedule t h q ↔
      Good (A := A) (n := n) subtract schedule t h 0 ∧ observation subtract schedule t h hh (0, q) = 0 := by
  let ob := observation (A := A) subtract schedule t h hh
  have bridge (w : Fin (n + 1) → A) : Good subtract schedule t h w ↔ ∀ x, ob (x, w) = 0 := by
    constructor <;> intro H x
    · exact (zero_window_iff subtract schedule (x, w) t h hh).mp (H x)
    · exact (zero_window_iff subtract schedule (x, w) t h hh).mpr (H x)
  rw [bridge, bridge]
  have splitObs (x : I → A) (w : Fin (n + 1) → A) :
      ob (x, w) = ob (x, 0) + ob (0, w) := by
    rw [← map_add]
    simp
  constructor
  · intro H
    refine ⟨?_, H 0⟩
    intro x
    have he := H x
    rwa [splitObs, H 0, add_zero] at he
  · rintro ⟨H, Hq⟩ x
    rw [splitObs, H, Hq, zero_add]

private theorem rows_before_return (subtract : Bool) (schedule : ℕ → I)
    (x : I → A) (t : ℕ) (ht : t ≤ n + 1) (j : I) :
    (evolve (n := n) subtract schedule t (x, 0)).1 j = if ∃ k < t, schedule k = j then 0 else x j := by
  classical
  induction t with
  | zero => simp [evolve]
  | succ t ih =>
    change (step subtract (schedule t) (evolve subtract schedule t (x, 0))).1 j = _
    rw [step_row]
    by_cases he : j = schedule t
    · rw [ite_eq_left he, ite_eq_left ⟨t, Nat.lt_succ_self t, he.symm⟩]
      simpa [evolve] using queue_shift (n := n) subtract schedule (x, 0) 0 t 0 (by omega)
    · rw [ite_eq_right he, ih (by omega)]
      have visit : (∃ k < t + 1, schedule k = j) ↔ ∃ k < t, schedule k = j := by
        constructor
        · rintro ⟨k, hk, hkj⟩
          exact ⟨k, by
            by_contra! hkt
            have hkt' : k = t := by omega
            exact he (hkt' ▸ hkj).symm, hkj⟩
        · rintro ⟨k, hk, hkj⟩
          exact ⟨k, by omega, hkj⟩
      by_cases hv : ∃ k < t, schedule k = j
      · rw [ite_eq_left hv, ite_eq_left (visit.mpr hv)]
      · rw [ite_eq_right hv, ite_eq_right (mt visit.mp hv)]

/-- Before any appended entry can return, a universal zero window is possible
exactly when each row has been selected before its start. -/
theorem exists_good_before_return_iff [Nontrivial A] (subtract : Bool) (schedule : ℕ → I)
    (t h : ℕ) (hb : t + h ≤ n + 1) :
    (∃ q : Fin (n + 1) → A, Good subtract schedule t h q) ↔ ∀ j, ∃ k < t, schedule k = j := by
  classical
  have hh : h ≤ n + 1 := by omega
  constructor
  · rintro ⟨q, H⟩ j
    have Hz := ((good_iff subtract schedule t h hh q).mp H).1
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    have hz := congrFun (Hz (fun _ => a) 0 (Nat.zero_le _)) j
    simp only [Nat.add_zero] at hz
    rw [rows_before_return subtract schedule _ t (by omega)] at hz
    by_contra hn
    exact ha (by simpa [hn] using hz)
  · intro H
    refine ⟨0, ?_⟩
    intro x k hk
    funext j
    change (evolve subtract schedule (t + k) (x, 0)).1 j = 0
    rw [rows_before_return subtract schedule _ _ (by omega)]
    obtain ⟨l, hl, e⟩ := H j
    exact ite_eq_left ⟨l, by omega, e⟩

private theorem unvisited_row (subtract : Bool) (schedule : ℕ → I)
    (s : State I A n) (t : ℕ) (j : I) (hj : ∀ k < t, schedule k ≠ j) :
    (evolve subtract schedule t s).1 j = s.1 j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (step subtract (schedule t) (evolve subtract schedule t s)).1 j = _
    rw [step_row, ite_eq_right (Ne.symm (hj t (Nat.lt_succ_self t)))]
    exact ih (fun k hk => hj k (Nat.lt_succ_of_lt hk))

private theorem finite_of_good [Nontrivial A] (subtract : Bool) (schedule : ℕ → I)
    (t h : ℕ) (q : Fin (n + 1) → A) (H : Good subtract schedule t h q) : Finite I := by
  have surj : Function.Surjective (fun k : Fin t => schedule k.val) := by
    intro j
    by_contra! hj
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    have hrow := congrFun (H (fun _ => a) 0 (Nat.zero_le _)) j
    change (evolve subtract schedule t (fun _ => a, q)).1 j = 0 at hrow
    rw [unvisited_row subtract schedule _ t j (fun k hk => hj ⟨k,hk⟩)] at hrow
    exact ha hrow
  exact Finite.of_surjective _ surj

/-- Exact count of initial queues that work for every initial row vector. -/
theorem card_good [Finite A] [Nontrivial A] (subtract : Bool) (schedule : ℕ → I)
    (t h : ℕ) (hh : h ≤ n + 1) :
    ((∃ q : Fin (n + 1) → A, Good subtract schedule t h q) ↔ Good (A := A) (n := n) subtract schedule t h 0) ∧
    (Good (A := A) (n := n) subtract schedule t h 0 → Finite I ∧ Nat.card I + h ≤ n + 1 ∧
      Nat.card {q : Fin (n + 1) → A // Good subtract schedule t h q} = Nat.card A ^ (n + 1 - Nat.card I - h)) ∧
    (¬ Good (A := A) (n := n) subtract schedule t h 0 → Nat.card {q : Fin (n + 1) → A // Good subtract schedule t h q} = 0) := by
  classical
  constructor
  · exact ⟨fun ⟨q, H⟩ => ((good_iff subtract schedule t h hh q).mp H).1, fun H => ⟨0, H⟩⟩
  constructor
  · intro H
    let finite := finite_of_good subtract schedule t h (0 : Fin (n + 1) → A) H
    let ob := observation (A := A) subtract schedule t h hh
    let f : (Fin (n + 1) → A) →+ (I → A) × (Fin h → A) :=
      ob.comp (AddMonoidHom.inr _ _)
    have hf (w : Fin (n + 1) → A) : f w = ob (0, w) := rfl
    have hrow (x : I → A) : ob (x, 0) = 0 :=
      (zero_window_iff subtract schedule (x, 0) t h hh).mp (H x)
    have hs : Function.Surjective f := by
      intro y
      obtain ⟨⟨x, w⟩, hxw⟩ := observation_surjective subtract schedule t h hh y
      refine ⟨w, ?_⟩
      change ob (x, w) = y at hxw
      rw [hf, ← hxw]
      conv_rhs => rw [show (x, w) = (x, 0) + (0, w) by simp]
      rw [map_add, hrow, zero_add]
    have hcard := AddSubgroup.card_ker_mul_card_of_surjective hs
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_add] at hcard
    have hlarge : 1 < Nat.card A := Finite.one_lt_card
    have hle : Nat.card I + h ≤ n + 1 := by
      by_contra! contra
      have hp := Nat.pow_lt_pow_right hlarge contra
      have hpos : 0 < Nat.card f.ker := Nat.card_pos
      have hm := Nat.le_mul_of_pos_left (Nat.card A ^ (Nat.card I + h)) hpos
      exact (not_lt_of_ge (hcard ▸ hm)) hp
    have hke : Nat.card f.ker = Nat.card A ^ (n + 1 - (Nat.card I + h)) :=
      Nat.mul_right_cancel (pow_pos (by omega) _) (hcard.trans (Nat.pow_sub_mul_pow _ hle).symm)
    have equiv : {q : Fin (n + 1) → A // Good subtract schedule t h q} ≃ f.ker :=
      Equiv.subtypeEquivRight fun q => by
        change Good subtract schedule t h q ↔ f q = 0
        rw [hf, good_iff, and_iff_right H]
    exact ⟨finite, hle, (Nat.card_congr equiv).trans (by simpa only [Nat.sub_add_eq] using hke)⟩
  · intro H
    let empty : IsEmpty {q : Fin (n + 1) → A // Good subtract schedule t h q} :=
      ⟨fun q => H ((good_iff subtract schedule t h hh q.1).mp q.2).1⟩
    exact Nat.card_eq_zero.mpr (Or.inl empty)


end D5.S3.ObserverMemory.Dynamics.ScheduledQueue
