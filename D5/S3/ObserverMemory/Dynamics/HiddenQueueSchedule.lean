/- GID: D5/S3/ObserverMemory/Dynamics/HiddenQueueSchedule
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Dynamics/HiddenQueueSchedule
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact hidden-queue fibers for arbitrary finite schedules, including binary row recovery and a sparse initial-queue criterion. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Field.ZMod
import D5.S3.ObserverMemory.Dynamics.HiddenQueue
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ObserverMemory.Dynamics.HiddenQueueSchedule

open D5.S3.ObserverMemory.Dynamics.HiddenQueue
open private step_cons paritySums_sub_map frameRun_eq orient_injective from
  D5.S3.ObserverMemory.Dynamics.HiddenQueue

variable {I A : Type*} [AddCommGroup A]

attribute [local instance] Classical.propDecidable

private structure Trace (I A : Type*) where
  rows : I → A
  before : List A
  outgoing : List A

private noncomputable def writeTrace (rows : I → A) : List (I × A) → Trace I A
  | [] => ⟨rows, [], []⟩
  | (i,w) :: tail =>
    let t := writeTrace (Function.update rows i w) tail
    ⟨t.rows, rows i :: t.before, (w - rows i) :: t.outgoing⟩

private theorem trace_length (rows : I → A) (writes : List (I × A)) :
    (writeTrace rows writes).outgoing.length = writes.length := by
  induction writes generalizing rows with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨i,w⟩; simp [writeTrace, ih]

private theorem trace_injective (rows : I → A) (p q : List (I × A))
    (hkeys : p.map Prod.fst = q.map Prod.fst)
    (hout : (writeTrace rows p).outgoing = (writeTrace rows q).outgoing) : p = q := by
  induction p generalizing q rows with
  | nil => simpa using hkeys
  | cons a ps ih =>
    cases q with
    | nil => simp at hkeys
    | cons b qs =>
      rcases a with ⟨i, w⟩
      rcases b with ⟨j, z⟩
      simp only [List.map_cons, List.cons.injEq] at hkeys
      obtain ⟨rfl, htail⟩ := hkeys
      simp only [writeTrace, List.cons.injEq] at hout
      obtain ⟨hhead, hout⟩ := hout
      have : w = z := sub_left_injective hhead
      subst z
      rw [ih _ _ htail hout]

private noncomputable def writeErrors (truth rows : I → A) : List (I × A) → List A
  | [] => []
  | (i,w) :: tail => (truth i - rows i) :: writeErrors truth (Function.update rows i w) tail

private theorem writeErrors_eq (truth rows : I → A) (p : List (I × A)) :
    writeErrors truth rows p =
      List.zipWith (· - ·) (p.map fun iw => truth iw.1) (writeTrace rows p).before := by
  induction p generalizing rows with
  | nil => rfl
  | cons a ps ih => rcases a with ⟨i,w⟩; simp [writeErrors, writeTrace, ih]

private theorem parity_zip_sub (x y : List A) (h : x.length = y.length) :
    paritySums (List.zipWith (· - ·) x y) = paritySums x - paritySums y := by
  have hz := paritySums_sub_map (x.zip y) Prod.fst Prod.snd
  rw [List.map_zip_eq_zipWith, List.map_fst_zip h.le, List.map_snd_zip h.ge] at hz
  exact hz

private theorem trace_before_length (rows : I → A) (p : List (I × A)) :
    (writeTrace rows p).before.length = p.length := by
  induction p generalizing rows with
  | nil => rfl
  | cons a ps ih => rcases a with ⟨i,w⟩; simp [writeTrace, ih]

private theorem run_writes (truth rows : I → A) (frames : A × A) (rest : List A)
    (writes : List (I × A)) :
    let t := writeTrace rows writes
    run truth (writes.map Prod.fst)
      ⟨rows, frames, writes.map (fun iw => iw.2 - truth iw.1) ++ rest⟩ =
      ⟨t.rows, frameRun (writeErrors truth rows writes) frames, rest ++ t.outgoing⟩ := by
  induction writes generalizing rows frames rest with
  | nil => simp [run, writeTrace, frameRun, writeErrors]
  | cons a tail ih =>
    rcases a with ⟨i,w⟩
    have hw : truth i + (w - truth i) = w := by abel
    have ho : w - truth i + (truth i - rows i) = w - rows i := by abel
    simpa only [List.map_cons, List.cons_append, run, step_cons, hw, ho, writeTrace,
      writeErrors, frameRun, List.append_assoc, List.singleton_append, List.nil_append] using
      ih (Function.update rows i w) (frames.2, frames.1 + (truth i - rows i))
        (rest ++ [w - rows i])

private def writesOf (l : List I) (truth : I → A) (q : List A) : List (I × A) :=
  l.zipWith (fun i a => (i, truth i + a)) q

private theorem writes_keys (l : List I) (truth : I → A) (q : List A)
    (hlen : l.length ≤ q.length) : (writesOf l truth q).map Prod.fst = l := by
  rw [writesOf, List.map_zipWith]
  exact (List.map_zipWith (f := Prod.fst) (g := Prod.mk) (l := l) (l' := q)).symm.trans
    (by rw [← List.zip_eq_zipWith, List.map_fst_zip hlen])

private theorem writes_inputs (l : List I) (truth : I → A) (q : List A) :
    (writesOf l truth q).map (fun iw => iw.2 - truth iw.1) = q.take l.length := by
  induction l generalizing q with
  | nil => rfl
  | cons i is ih =>
    cases q with
    | nil => rfl
    | cons a as =>
      have hh : truth i + a - truth i = a := by abel
      simpa [writesOf, hh] using ih as

private theorem run_formula (l : List I) (truth rows : I → A) (frames : A × A)
    (q : List A) (hlen : l.length ≤ q.length) :
    let p := writesOf l truth q
    let t := writeTrace rows p
    run truth l ⟨rows, frames, q⟩ =
      ⟨t.rows, frameRun (writeErrors truth rows p) frames, q.drop l.length ++ t.outgoing⟩ := by
  have h := run_writes truth rows frames (q.drop l.length) (writesOf l truth q)
  simpa only [writes_keys l truth q hlen, writes_inputs, List.take_append_drop] using h

private theorem frames_iff (truth other rows : I → A)
    (p : List (I × A)) (f : A × A) :
    frameRun (writeErrors truth rows p) f = frameRun (writeErrors other rows p) f ↔
      paritySums (p.map fun iw => truth iw.1) = paritySums (p.map fun iw => other iw.1) := by
  rw [frameRun_eq, frameRun_eq, writeErrors_eq truth, writeErrors_eq other]
  have ht (x : I → A) : (p.map fun iw => x iw.1).length = (writeTrace rows p).before.length := by
    simp [trace_before_length]
  simp only [List.length_zipWith, ht, min_self, (orient_injective _).eq_iff, add_right_inj,
    parity_zip_sub _ _ (ht truth), parity_zip_sub _ _ (ht other), sub_left_inj]

private theorem writes_length (l : List I) (truth : I → A) (q : List A)
    (hlen : l.length ≤ q.length) : (writesOf l truth q).length = l.length := by
  simpa using congrArg List.length (writes_keys l truth q hlen)

/-- Equal final states force equality of all chronological writes, including intermediate
writes later overwritten at a repeated address. -/
private theorem compatible_writes (l : List I) (truth other rows : I → A) (frames : A × A)
    (q q' : List A) (hlen : l.length ≤ q.length) (hlen' : l.length ≤ q'.length) :
    run truth l ⟨rows, frames, q⟩ = run other l ⟨rows, frames, q'⟩ ↔
      q.drop l.length = q'.drop l.length ∧
      writesOf l truth q = writesOf l other q' ∧
      paritySums (l.map truth) = paritySums (l.map other) := by
  rw [run_formula l truth rows frames q hlen, run_formula l other rows frames q' hlen']
  let P := writesOf l truth q
  let Q := writesOf l other q'
  let T := writeTrace rows P
  let U := writeTrace rows Q
  change
    (⟨T.rows, frameRun (writeErrors truth rows P) frames, q.drop l.length ++ T.outgoing⟩ :
        State I A) =
      ⟨U.rows, frameRun (writeErrors other rows Q) frames, q'.drop l.length ++ U.outgoing⟩ ↔ _
  have hn : T.outgoing.length = U.outgoing.length := by
    simp [T, U, P, Q, trace_length, writes_length l truth q hlen, writes_length l other q' hlen']
  have hkeys : P.map Prod.fst = Q.map Prod.fst := by
    simp [P, Q, writes_keys l truth q hlen, writes_keys l other q' hlen']
  have transport : ∀ (x : I → A), P.map (fun iw => x iw.1) = l.map x := by
    intro x
    change P.map (x ∘ Prod.fst) = _
    rw [← List.map_map, writes_keys l truth q hlen]
  constructor
  · intro he
    obtain ⟨_, hf, hq⟩ := State.mk.inj he
    obtain ⟨hsuffix, htrace⟩ := List.append_inj' hq hn
    have heq : P = Q := trace_injective rows P Q hkeys htrace
    refine ⟨hsuffix, heq, ?_⟩
    rewrite [← heq] at hf
    simpa only [transport] using (frames_iff truth other rows P frames).mp hf
  · rintro ⟨hsuffix, heq, hf⟩
    have hp : P = Q := heq
    have hframe := (frames_iff truth other rows P frames).mpr (by simpa only [transport] using hf)
    have hTrace : T = U := congrArg (writeTrace rows) hp
    exact State.mk.injEq _ _ _ _ _ _ |>.mpr
      ⟨congrArg Trace.rows hTrace, hframe.trans (by rw [hp]),
        congrArg₂ List.append hsuffix (congrArg Trace.outgoing hTrace)⟩

private theorem compatible_input_prefix (l : List I) (truth other : I → A) (q q' : List A)
    (hlen : l.length ≤ q.length) (hlen' : l.length ≤ q'.length) :
    writesOf l truth q = writesOf l other q' ↔
      q'.take l.length = l.zipWith (fun i a => a + truth i - other i) q := by
  induction l generalizing q q' with
  | nil => simp [writesOf]
  | cons i is ih =>
    cases q with
    | nil => simp at hlen
    | cons a as =>
      cases q' with
      | nil => simp at hlen'
      | cons b bs =>
        have hi := ih as bs (Nat.le_of_succ_le_succ hlen) (Nat.le_of_succ_le_succ hlen')
        simp only [writesOf, List.zipWith_cons_cons, List.length_cons, List.take_succ_cons,
          List.cons.injEq, Prod.mk.injEq, true_and] at hi ⊢
        exact and_congr (by
          constructor
          · intro h
            rw [← add_sub_cancel_left (other i) b, ← h, add_comm (truth i) a]
          · intro h
            rw [h]
            abel) hi

/-- For a fixed schedule and the same starting rows and frames, the complete
final state identifies every written value and the two truth parity sums. -/
theorem schedule_compatible_iff (l : List I) (truth other rows : I → A) (frames : A × A)
    (q q' : List A) (hlen : l.length ≤ q.length) (hlen' : l.length ≤ q'.length) :
    run truth l ⟨rows, frames, q⟩ = run other l ⟨rows, frames, q'⟩ ↔
      q'.take l.length = l.zipWith (fun i a => a + truth i - other i) q ∧
      q'.drop l.length = q.drop l.length ∧
      paritySums (l.map truth) = paritySums (l.map other) := by
  rw [compatible_writes l truth other rows frames q q' hlen hlen',
    compatible_input_prefix l truth other q q' hlen hlen']
  constructor
  · rintro ⟨hs, hp, ht⟩
    exact ⟨hp, hs.symm, ht⟩
  · rintro ⟨hp, hs, ht⟩
    exact ⟨hs.symm, hp, ht⟩


section Binary

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x

private theorem count_ones_add_le (p q : List (ZMod 2)) (h : p.length = q.length) :
    (p.zipWith (· + ·) q).count 1 ≤ p.count 1 + q.count 1 := by
  induction p generalizing q with
  | nil => simp
  | cons a as ih =>
    cases q with
    | nil => simp at h
    | cons b bs =>
      have hle := ih bs (Nat.succ.inj h)
      rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl
      all_goals
        simp only [List.zipWith_cons_cons, List.count_cons, zero_add, add_zero] at ⊢
        first
        | exact hle
        | have hab : (1 : ZMod 2) + 1 = 0 := by decide
          simp [hab]
          omega

private theorem split_ones (d : List (ZMod 2)) (a b : ℕ) (h : d.count 1 ≤ a + b) :
    ∃ p q : List (ZMod 2), p.length = d.length ∧ q.length = d.length ∧
      p.count 1 ≤ a ∧ q.count 1 ≤ b ∧ p.zipWith (· + ·) q = d := by
  induction d generalizing a b with
  | nil => exact ⟨[], [], rfl, rfl, Nat.zero_le _, Nat.zero_le _, rfl⟩
  | cons x xs ih =>
    rcases bit_cases x with rfl | rfl
    · obtain ⟨p,q,hp,hq,ha,hb,hd⟩ := ih a b (by simpa using h)
      exact ⟨0 :: p, 0 :: q, by simp [hp], by simp [hq], by simpa using ha,
        by simpa using hb, by simpa using congrArg (List.cons 0) hd⟩
    · cases a with
      | zero =>
        cases b with
        | zero => simp at h
        | succ b =>
          have ht : xs.count 1 ≤ b := by simpa using h
          obtain ⟨p,q,hp,hq,ha,hb,hd⟩ := ih 0 b (by simpa using ht)
          exact ⟨0 :: p, 1 :: q, by simp [hp], by simp [hq], by simpa using ha,
            by simpa using hb, by simpa using congrArg (List.cons 1) hd⟩
      | succ a =>
        have ht : xs.count 1 ≤ a + b := by
          simp only [List.count_cons, beq_self_eq_true, ite_true] at h
          omega
        obtain ⟨p,q,hp,hq,ha,hb,hd⟩ := ih a b ht
        exact ⟨1 :: p, 0 :: q, by simp [hp], by simp [hq], by simpa using ha,
          by simpa using hb, by simpa using congrArg (List.cons 1) hd⟩

private theorem add_self_bit (x : ZMod 2) : x + x = 0 :=
  (by decide : ∀ y : ZMod 2, y + y = 0) x


private theorem prefix_xor_iff (l : List I) (truth other : I → ZMod 2)
    (q q' : List (ZMod 2)) (hl : l.length ≤ q.length) (hl' : l.length ≤ q'.length) :
    q'.take l.length = l.zipWith (fun i a => a + truth i - other i) q ↔
      (q.take l.length).zipWith (· + ·) (q'.take l.length) = l.map (truth - other) := by
  induction l generalizing q q' with
  | nil => rfl
  | cons i is ih =>
    cases q with
    | nil => simp at hl
    | cons a as =>
      cases q' with
      | nil => simp at hl'
      | cons b bs =>
        have hi := ih as bs (Nat.le_of_succ_le_succ hl) (Nat.le_of_succ_le_succ hl')
        simp only [List.map_cons, List.zipWith_cons_cons, List.length_cons,
          List.take_succ_cons, List.cons.injEq] at ⊢
        rw [hi]
        apply and_congr_left
        intro _
        change b = a + truth i - other i ↔ a + b = truth i - other i
        have hcancel (x : ZMod 2) : a + (a + x) = x := by rw [← add_assoc, add_self_bit, zero_add]
        rw [add_sub_assoc]
        constructor
        · intro h; rw [h, hcancel]
        · intro h; rw [← h, hcancel]

/-- Agreement on all selected rows for every pair of admissible binary
initial configurations with the same complete final state. -/
def Recovers (l : List I) (rows : I → ZMod 2) (frames : ZMod 2 × ZMod 2)
    (L b : ℕ) (S : Set I) : Prop :=
  ∀ (truth other : I → ZMod 2) (q q' : List (ZMod 2)),
    q.length = L → q'.length = L → q.count 1 ≤ b → q'.count 1 ≤ b →
    run truth l ⟨rows, frames, q⟩ = run other l ⟨rows, frames, q'⟩ →
    ∀ i ∈ S, truth i = other i

private theorem parity_map_zero (l : List I) : paritySums (l.map (0 : I → ZMod 2)) = 0 := by
  induction l with
  | nil => rfl
  | cons i is ih => simp [paritySums, ih]

private theorem count_prefix_le (q : List (ZMod 2)) (n : ℕ) :
    (q.take n).count 1 ≤ q.count 1 :=
  (List.take_sublist n q).count_le 1

/-- A bounded number of initial ones permits a collision exactly when the
parity-zero truth difference can be split between two admissible prefixes. -/
theorem sparse_recovery_iff (l : List I) (rows : I → ZMod 2) (frames : ZMod 2 × ZMod 2)
    (L b : ℕ) (hlen : l.length ≤ L) (S : Set I) :
    Recovers l rows frames L b S ↔
      ∀ d : I → ZMod 2, paritySums (l.map d) = 0 →
        (∃ i ∈ S, d i ≠ 0) → 2 * b < (l.map d).count 1 := by
  classical
  constructor
  · intro h d hd hS
    by_contra! hsmall
    obtain ⟨p,q,hp,hq,hpwt,hqwt,hxor⟩ := split_ones (l.map d) b b (by omega)
    let tail := List.replicate (L - l.length) (0 : ZMod 2)
    have hLp : (p ++ tail).length = L := by simp [tail, hp]; omega
    have hLq : (q ++ tail).length = L := by simp [tail, hq]; omega
    have hplen : p.length = l.length := by simpa using hp
    have hqlen : q.length = l.length := by simpa using hq
    have hpbound : (p ++ tail).count 1 ≤ b := by simpa [tail, List.count_replicate] using hpwt
    have hqbound : (q ++ tail).count 1 ≤ b := by simpa [tail, List.count_replicate] using hqwt
    have hphead : (p ++ tail).take l.length = p := by rw [← hplen, List.take_left]
    have hqhead : (q ++ tail).take l.length = q := by rw [← hqlen, List.take_left]
    have he := (schedule_compatible_iff l d 0 rows frames (p ++ tail) (q ++ tail)
      (hLp ▸ hlen) (hLq ▸ hlen)).mpr
      ⟨(prefix_xor_iff l d 0 _ _ (hLp ▸ hlen) (hLq ▸ hlen)).mpr (by
          rw [hphead, hqhead, hxor, sub_zero]),
        by
          have hpdrop : (p ++ tail).drop l.length = tail := by rw [← hplen, List.drop_left]
          have hqdrop : (q ++ tail).drop l.length = tail := by rw [← hqlen, List.drop_left]
          rw [hpdrop, hqdrop],
        hd.trans (parity_map_zero l).symm⟩
    obtain ⟨i, hi, hdi⟩ := hS
    exact hdi (h d 0 (p ++ tail) (q ++ tail) hLp hLq hpbound hqbound he i hi)
  · intro h truth other q q' hL hL' hq hq' he i hi
    have hlenq : l.length ≤ q.length := hL ▸ hlen
    have hlenq' : l.length ≤ q'.length := hL' ▸ hlen
    obtain ⟨hin, _, hp⟩ :=
      (schedule_compatible_iff l truth other rows frames q q' hlenq hlenq').mp he
    have hp0 : paritySums (l.map (truth - other)) = 0 := by
      change paritySums (l.map fun j => truth j - other j) = 0
      rw [paritySums_sub_map, hp, sub_self]
    by_contra hdiff
    have hgt := h (truth - other) hp0 ⟨i, hi, sub_ne_zero.mpr hdiff⟩
    have hx := (prefix_xor_iff l truth other q q' hlenq hlenq').mp hin
    have hlen' : (q.take l.length).length = (q'.take l.length).length := by
      simp [List.length_take, hlenq, hlenq']
    have hle := count_ones_add_le _ _ hlen'
    rw [hx] at hle
    have hc := count_prefix_le q l.length
    have hc' := count_prefix_le q' l.length
    omega

end Binary


section RecoverableRow

private theorem parity_sub (l : List I) (x y : I → ZMod 2) :
    paritySums (l.map (x - y)) = paritySums (l.map x) - paritySums (l.map y) :=
  paritySums_sub_map l x y

private theorem shifted_tail (l : List I) (truth other : I → ZMod 2) (q : List (ZMod 2))
    (hlen : l.length ≤ q.length) :
    ∃ q' : List (ZMod 2), q'.length = q.length ∧
      q'.take l.length = l.zipWith (fun i a => a + truth i - other i) q ∧
      q'.drop l.length = q.drop l.length := by
  let p := l.zipWith (fun i a => a + truth i - other i) q
  have hp : p.length = l.length := by simp [p, List.length_zipWith, hlen]
  refine ⟨p ++ q.drop l.length, ?_, ?_, ?_⟩
  · simp [hp]; omega
  · change (p ++ q.drop l.length).take l.length = p
    rw [← hp, List.take_left]
  · rw [← hp, List.drop_left]

private theorem compatible_tables_iff (l : List I) (truth other rows : I → ZMod 2)
    (frames : ZMod 2 × ZMod 2) (q : List (ZMod 2)) (hlen : l.length ≤ q.length) :
    (∃ q', l.length ≤ q'.length ∧
      run truth l ⟨rows, frames, q⟩ = run other l ⟨rows, frames, q'⟩) ↔
      paritySums (l.map truth) = paritySums (l.map other) := by
  constructor
  · rintro ⟨q', hlen', h⟩
    exact ((schedule_compatible_iff l truth other rows frames q q' hlen hlen').mp h).2.2
  · intro h
    obtain ⟨q', hlen', hhead, htail⟩ := shifted_tail l truth other q hlen
    have hlong : l.length ≤ q'.length := hlen' ▸ hlen
    exact ⟨q', hlong, (schedule_compatible_iff l truth other rows frames q q' hlen hlong).mpr
      ⟨hhead, htail, h⟩⟩

private def parityLinear (l : List I) :
    (I → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) where
  toFun x := paritySums (l.map x)
  map_add' x y := by
    induction l with
    | nil => simp [paritySums]
    | cons i is ih =>
      simp only [List.map_cons, paritySums]
      have ih₁ := congrArg Prod.fst ih
      have ih₂ := congrArg Prod.snd ih
      apply Prod.ext
      · change x i + y i + (paritySums (is.map (x + y))).2 =
          (x i + (paritySums (is.map x)).2) + (y i + (paritySums (is.map y)).2)
        rw [ih₂, Prod.snd_add]
        abel
      · exact ih₁
  map_smul' c x := by
    rcases bit_cases c with rfl | rfl
    · simp [parity_map_zero]
    · simp

private abbrev BDual (I : Type*) := Module.Dual (ZMod 2) (I → ZMod 2)

private def evenReadout (l : List I) : BDual I :=
  (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)).comp (parityLinear l)

private def oddReadout (l : List I) : BDual I :=
  (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)).comp (parityLinear l)

private def paritySpan (l : List I) : Submodule (ZMod 2) (BDual I) :=
  Submodule.span (ZMod 2) ({evenReadout l, oddReadout l} : Set (BDual I))

/-- At row i the two vectors record the parity of the number of occurrences
of i in the even and odd positions of the schedule. -/
noncomputable def visitParityVectors [DecidableEq I] (l : List I) :
    (I → ZMod 2) × (I → ZMod 2) :=
  (fun i => (paritySums (l.map (Pi.single i 1))).1,
   fun i => (paritySums (l.map (Pi.single i 1))).2)

private theorem parity_dualCoannihilator (l : List I) :
    (paritySpan l).dualCoannihilator = (parityLinear l).ker := by
  ext x
  change x ∈ (Submodule.span (ZMod 2) ({evenReadout l, oddReadout l} : Set (BDual I))).dualCoannihilator ↔ _
  rw [← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span, Set.mem_ofPred_eq, LinearMap.mem_ker]
  constructor
  · intro h
    exact Prod.ext (h (evenReadout l) (by simp)) (h (oddReadout l) (by simp))
  · intro h f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

private theorem readout_mem_span [Finite I] [DecidableEq I] (l : List I) (i : I) :
    (∀ d : I → ZMod 2, paritySums (l.map d) = 0 → d i = 0) ↔
      Pi.single i 1 ∈ Submodule.span (ZMod 2)
        ({(visitParityVectors l).1, (visitParityVectors l).2} : Set (I → ZMod 2)) := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : BDual I ≃ₗ[ZMod 2] (I → ZMod 2) :=
    LinearEquiv.piRing (ZMod 2) (ZMod 2) I (ZMod 2)
  have he (x : BDual I) (j : I) : e x j = x (Pi.single j 1) := rfl
  have hproj : e (LinearMap.proj i) = Pi.single i 1 := by
    funext j
    rw [he]
    change (Pi.single j 1 : I → ZMod 2) i = (Pi.single i 1 : I → ZMod 2) j
    by_cases hij : i = j
    · subst j
      rfl
    · simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]
  have hmap : (paritySpan l).map e.toLinearMap = Submodule.span (ZMod 2)
      ({(visitParityVectors l).1, (visitParityVectors l).2} : Set (I → ZMod 2)) := by
    rw [paritySpan, Submodule.map_span, Set.image_insert_eq, Set.image_singleton]
    rfl
  rw [← hmap, ← hproj]
  let _ : FiniteDimensional (ZMod 2) (paritySpan l) :=
    FiniteDimensional.span_of_finite (ZMod 2) (Set.toFinite _)
  have hdouble := Subspace.dualCoannihilator_dualAnnihilator_eq (W := paritySpan l)
  constructor
  · intro h
    have hp : LinearMap.proj i ∈ (paritySpan l).dualCoannihilator.dualAnnihilator := by
      rw [parity_dualCoannihilator, Submodule.mem_dualAnnihilator]
      exact h
    rw [hdouble] at hp
    exact Submodule.mem_map_of_mem hp
  · intro h d hd
    obtain ⟨p, hp, hpi⟩ := Submodule.mem_map.mp h
    have heq : p = LinearMap.proj i := e.injective hpi
    subst p
    rw [← hdouble, parity_dualCoannihilator,
      Submodule.mem_dualAnnihilator] at hp
    exact hp d hd

/-- A row is fixed throughout the full final-state fiber of an unrestricted
binary queue exactly when its single coordinate is in the parity row span. -/
theorem recoverable_row_iff [Finite I] [DecidableEq I] (l : List I)
    (truth rows : I → ZMod 2) (frames : ZMod 2 × ZMod 2) (q : List (ZMod 2))
    (hlen : l.length ≤ q.length) (i : I) :
    (∀ other q', l.length ≤ q'.length →
      run truth l ⟨rows, frames, q⟩ = run other l ⟨rows, frames, q'⟩ → truth i = other i) ↔
      Pi.single i 1 ∈ Submodule.span (ZMod 2)
        ({(visitParityVectors l).1, (visitParityVectors l).2} : Set (I → ZMod 2)) := by
  rw [← readout_mem_span]
  constructor
  · intro h d hd
    have hp : paritySums (l.map truth) = paritySums (l.map (truth - d)) := by
      rw [parity_sub, hd, sub_zero]
    obtain ⟨q', hlen', he⟩ := (compatible_tables_iff l truth (truth - d) rows frames q hlen).mpr hp
    have hi := h (truth - d) q' hlen' he
    change truth i = truth i - d i at hi
    have hd' : truth i - d i = truth i - 0 := hi.symm.trans (sub_zero _).symm
    exact sub_right_injective hd'
  · intro h other q' hlen' he
    have hp := (compatible_tables_iff l truth other rows frames q hlen).mp ⟨q', hlen', he⟩
    have hd : paritySums (l.map (truth - other)) = 0 := by rw [parity_sub, hp, sub_self]
    exact sub_eq_zero.mp (h (truth - other) hd)

end RecoverableRow

end D5.S3.ObserverMemory.Dynamics.HiddenQueueSchedule
