/- GID: D5/S3/ObserverMemory/Dynamics/SwapQueueReadout
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Dynamics/SwapQueueReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact trace and retained-coordinate recovery for a swap queue. -/

import D5.S3.ObserverMemory.Dynamics.HiddenQueue
import Mathlib.Logic.Function.Basic

namespace D5.S3.ObserverMemory.Dynamics.SwapQueueReadout

set_option autoImplicit false

open HiddenQueue (State frameRun)
open scoped BigOperators

variable {I A : Type*} [DecidableEq I] [AddCommGroup A]

/-- A queue step emitting the old error, with no contribution from the incoming word. -/
def step (truth : I → A) (i : I) (s : State I A) : State I A :=
  match s.queue with
  | [] => s
  | a :: rest =>
    let error := truth i - s.rows i
    ⟨Function.update s.rows i (truth i + a), (s.frames.2, s.frames.1 + error), rest ++ [error]⟩

/-- Apply the swap-queue transitions in order. -/
def run (truth : I → A) : List I → State I A → State I A
  | [], s => s
  | i :: l, s => run truth l (step truth i s)

/-- Emit the old error at each visit and retain the final gate table. -/
def trace (truth : I → A) : (l : List I) → (I → A) → (Fin l.length → A) →
    (Fin l.length → A) × (I → A)
  | [], gates, _ => (Fin.elim0, gates)
  | i :: l, gates, incoming =>
    let tail := trace truth l (Function.update gates i (truth i + incoming 0)) ((fun j => incoming j.succ))
    (Fin.cons (truth i - gates i) tail.1, tail.2)

/-- A queue split at the schedule length preserves its unused suffix and appends the trace.
The final frames are exactly the existing frame evolution on that trace. -/
theorem run_trace (truth : I → A) (l : List I) (gates : I → A) (frames : A × A)
    (incoming : Fin l.length → A) (rest : List A) :
    let result := trace truth l gates incoming
    run truth l ⟨gates, frames, List.ofFn incoming ++ rest⟩ =
      ⟨result.2, frameRun (List.ofFn result.1) frames, rest ++ List.ofFn result.1⟩ := by
  induction l generalizing gates frames rest with
  | nil => simp [trace, run, frameRun]
  | cons i l ih =>
    dsimp only [trace]
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [run, step, List.cons_append, frameRun]
    simpa only [List.append_assoc, List.singleton_append, Fin.cons_succ, Fin.cons_zero]
      using ih (Function.update gates i (truth i + incoming 0))
        (frames.2, frames.1 + (truth i - gates i)) (fun j => incoming j.succ) (rest ++ [truth i - gates i])

/-- Reconstruct the input gates and queue prefix from the truth, emissions and final gates. -/
def untrace (truth : I → A) (l : List I) (emitted : Fin l.length → A) (final : I → A) :
    (I → A) × (Fin l.length → A) :=
  match l with
  | [] => (final, Fin.elim0)
  | i :: l =>
    let tail := untrace truth l (fun j => emitted j.succ) final
    (Function.update tail.1 i (truth i - emitted 0),
      Fin.cons (tail.1 i - truth i) tail.2)

/-- Reconstruct the truth assignment at visited rows using their first emitted words.
The supplied outside values are kept for unvisited rows. -/
noncomputable def truthOf (l : List I) (gates : I → A) (emitted : Fin l.length → A) (outside : I → A) :
    I → A :=
  fun i => if h : i ∈ l then gates i + emitted ⟨l.idxOf i, List.idxOf_lt_length_iff.mpr h⟩ else outside i

private theorem trace_unvisited (truth : I → A) (l : List I) (gates : I → A)
    (incoming : Fin l.length → A) (i : I) (hi : i ∉ l) :
    (trace truth l gates incoming).2 i = gates i := by
  induction l generalizing gates with
  | nil => rfl
  | cons j l ih =>
    have hh : i ≠ j ∧ i ∉ l := by simpa using hi
    simp only [trace, ih _ _ hh.2, Function.update_of_ne hh.1]

private theorem trace_untrace (truth : I → A) (l : List I) (emitted : Fin l.length → A)
    (final : I → A) :
    trace truth l (untrace truth l emitted final).1 (untrace truth l emitted final).2 =
      (emitted, final) := by
  induction l with
  | nil =>
    apply Prod.ext
    · funext i
      exact i.elim0
    · rfl
  | cons i l ih =>
    let tail := untrace truth l (fun j => emitted j.succ) final
    have head : truth i + (tail.1 i - truth i) = tail.1 i := by abel
    have error : truth i - (truth i - emitted 0) = emitted 0 := by abel
    have gates :
        Function.update (Function.update tail.1 i (truth i - emitted 0)) i
          (truth i + (tail.1 i - truth i)) = tail.1 := by
      funext j
      by_cases h : j = i
      · subst j
        simp [head]
      · simp [h]
    change trace truth (i :: l) (Function.update tail.1 i (truth i - emitted 0))
      (Fin.cons (tail.1 i - truth i) tail.2) = _
    simp only [trace, Fin.cons_zero, Fin.cons_succ, gates, Function.update_self, error]
    rw [ih (fun j => emitted j.succ)]
    exact Prod.ext (Fin.cons_self_tail emitted) rfl

private theorem untrace_trace (truth : I → A) (l : List I)
    (gates : I → A) (incoming : Fin l.length → A) :
    untrace truth l (trace truth l gates incoming).1 (trace truth l gates incoming).2 =
      (gates, incoming) := by
  induction l generalizing gates with
  | nil =>
    apply Prod.ext
    · rfl
    · funext i
      exact i.elim0
  | cons i l ih =>
    let changed := Function.update gates i (truth i + incoming 0)
    have h : truth i - (truth i - gates i) = gates i := by abel
    have gatesEq : Function.update changed i (gates i) = gates := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [changed, hj]
    have input : changed i - truth i = incoming 0 := by simp [changed]
    simp only [trace, untrace, Fin.cons_succ, Fin.cons_zero]
    rw [ih changed (fun j => incoming j.succ)]
    simp only [h, gatesEq, input]
    exact Prod.ext rfl (Fin.cons_self_tail incoming)

private theorem untrace_visits (truth : I → A) (l : List I) (emitted : Fin l.length → A)
    (final : I → A) (i : I) :
    (untrace truth l emitted final).1 i =
      if h : i ∈ l then truth i - emitted ⟨l.idxOf i, List.idxOf_lt_length_iff.mpr h⟩ else final i := by
  induction l with
  | nil => simp [untrace]
  | cons a l ih =>
    by_cases h : i = a
    · subst a
      rw [dite_eq_left List.mem_cons_self]
      simp only [untrace, Function.update_self, List.idxOf_cons_self]
      rfl
    · have hm : i ∈ a :: l ↔ i ∈ l := by simp [h]
      simp only [untrace, Function.update_of_ne h, ih, List.idxOf_cons_ne _ (Ne.symm h)]
      by_cases hl : i ∈ l
      · simp only [hl, hm, dite_true]
        rfl
      · simp only [hl, hm, dite_false]

/-- The positions first reading each visited row. -/
def first (l : List I) (i : {i // i ∈ l}) : Fin l.length :=
  ⟨l.idxOf i.val, List.idxOf_lt_length_iff.mpr i.property⟩

private theorem trace_first (truth : I → A) (l : List I) (gates : I → A)
    (incoming : Fin l.length → A) (i : {i // i ∈ l}) :
    (trace truth l gates incoming).1 (first l i) = truth i.val - gates i.val := by
  have h := congrFun (congrArg Prod.fst (untrace_trace truth l gates incoming)) i.val
  rw [untrace_visits, dite_eq_left i.property] at h
  change truth i.val - (trace truth l gates incoming).1 (first l i) = gates i.val at h
  rw [← h]
  abel

/-- The visited rows of a list, with repeated visits sharing the same row coordinate. -/
abbrev Visited (l : List I) := {i // i ∈ l}

/-- Extend a visited table by specified values outside the schedule. -/
def extend (l : List I) (table : Visited l → A) (outside : I → A) (i : I) : A :=
  if h : i ∈ l then table ⟨i, h⟩ else outside i

omit [AddCommGroup A] in
private theorem extend_eq (l : List I) (table : I → A) (outside : I → A) :
    extend l (fun i : Visited l => table i.val) outside =
      fun i => if i ∈ l then table i else outside i := by
  funext i
  by_cases hi : i ∈ l <;> simp [extend, hi]

private theorem extend_trace_final (l : List I) (truth gates : I → A)
    (incoming : Fin l.length → A) :
    extend l (fun i : Visited l => (trace truth l gates incoming).2 i.val) gates =
      (trace truth l gates incoming).2 := by
  rw [extend_eq]
  funext i
  by_cases h : i ∈ l
  · simp [h]
  · simp [h, trace_unvisited truth l gates incoming i h]

private def embedTruth (l : List I) (truth : Visited l → A) : I → A :=
  extend l truth (fun _ => 0)

private theorem embedTruth_truthOf (l : List I) (gates : I → A)
    (emitted : Fin l.length → A) :
    embedTruth l (fun i : Visited l => gates i.val + emitted (first l i)) =
      truthOf l gates emitted (fun _ => 0) := by
  funext i
  by_cases hi : i ∈ l <;> simp [embedTruth, extend, truthOf, hi, first]

/-- With initial gates fixed, visited truth and consumed input are equivalent to
chronological emissions and the final gates on the visited rows. -/
noncomputable def readoutEquiv (l : List I) (gates : I → A) :
    ((Visited l → A) × (Fin l.length → A)) ≃ ((Fin l.length → A) × (Visited l → A)) where
  toFun p :=
    let t := trace (embedTruth l p.1) l gates p.2
    (t.1, fun i => t.2 i.val)
  invFun y :=
    let t := fun i : Visited l => gates i.val + y.1 (first l i)
    (t, (untrace (embedTruth l t) l y.1 (extend l y.2 gates)).2)
  left_inv := by
    rintro ⟨truth, incoming⟩
    let t := trace (embedTruth l truth) l gates incoming
    have ht : (fun i : Visited l => gates i.val + t.1 (first l i)) = truth := by
      funext i
      rw [trace_first (embedTruth l truth) l gates incoming]
      simp [embedTruth, extend, i.property]
    change ((fun i : Visited l => gates i.val + t.1 (first l i)),
      (untrace (embedTruth l _) l t.1 (extend l (fun i : Visited l => t.2 i.val) gates)).2) =
      (truth, incoming)
    rw [ht, extend_trace_final, untrace_trace]
  right_inv := by
    rintro ⟨emitted, final⟩
    let t := fun i : Visited l => gates i.val + emitted (first l i)
    let final' := extend l final gates
    have hg : (untrace (embedTruth l t) l emitted final').1 = gates := by
      funext i
      rw [untrace_visits, embedTruth_truthOf]
      by_cases h : i ∈ l
      · simp [h, truthOf]
      · simp [h, final', extend]
    let inputs := (untrace (embedTruth l t) l emitted final').2
    have traceEq : trace (embedTruth l t) l gates inputs = (emitted, final') := by
      unfold inputs
      nth_rw 1 [← hg]
      exact trace_untrace _ _ _ _
    change ((trace (embedTruth l t) l gates inputs).1,
      fun i : Visited l => (trace (embedTruth l t) l gates inputs).2 i.val) = (emitted, final)
    rw [traceEq]
    refine Prod.ext rfl ?_
    funext i
    simp [final', extend, i.property]


private def component (f : A × A) (b : Bool) : A := if b then f.2 else f.1

/-- The final frame position collecting an emission, with the frame swap included. -/
def frameOf {m : ℕ} (j : Fin m) : Bool := (j.val + m) % 2 == 1

private def positions {m : ℕ} (b : Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => frameOf i = b)

private theorem frameOf_succ {m : ℕ} (j : Fin m) : frameOf j.succ = frameOf j := by
  unfold frameOf
  simp only [Fin.val_succ]
  rw [show (j.val + 1 + (m + 1)) % 2 = (j.val + m) % 2 by omega]

private theorem frame_formula {m : ℕ} (e : Fin m → A) (f : A × A) (b : Bool) :
    component (frameRun (List.ofFn e) f) b =
      component f (b ^^ (m % 2 == 1)) + ∑ i ∈ positions b, e i := by
  induction m generalizing f with
  | zero => simp [frameRun, positions]
  | succ m ih =>
    rw [List.ofFn_succ, frameRun, ih]
    simp only [positions, Finset.sum_filter]
    rw [Fin.sum_univ_succ]
    simp only [frameOf_succ]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have hs : (m + 1) % 2 = 1 := by omega
      cases b <;> simp [h, hs, component, frameOf, add_assoc]
    · have hs : (m + 1) % 2 = 0 := by omega
      cases b <;> simp [h, hs, component, frameOf, add_assoc]


/-- The retained final coordinates. Queue positions are given in their original
order within the untouched suffix and within the emitted block. -/
structure Retained (I : Type*) (m r : ℕ) where
  gates : Set I
  out : Set (Fin m)
  tail : Set (Fin r)
  frames : Set Bool

/-- The input consists of visited truth, consumed queue words, and the untouched suffix. -/
abbrev World (l : List I) (r : ℕ) (A : Type*) :=
  (Visited l → A) × (Fin l.length → A) × (Fin r → A)

/-- Run the actual FIFO and frame updates with the given fixed initial gates and frames. -/
def finalState (l : List I) (gates : I → A) (frames : A × A) {r : ℕ} (w : World l r A) :
    State I A :=
  run (embedTruth l w.1) l ⟨gates, frames, List.ofFn w.2.1 ++ List.ofFn w.2.2⟩

/-- Observe the selected coordinates of the actual final state. -/
def observe {m r : ℕ} (mask : Retained I m r) (s : State I A) :
    (mask.gates → A) × (mask.out → A) × (mask.tail → A) × (mask.frames → A) :=
  (fun i => s.rows i.val, fun j => s.queue[r + j.val.val]?.getD 0,
    fun j => s.queue[j.val.val]?.getD 0, fun b => component s.frames b.val)

private theorem readout_spec (l : List I) (gates : I → A) (frames : A × A) {r : ℕ}
    (w : World l r A) :
    let y := readoutEquiv l gates (w.1, w.2.1)
    finalState l gates frames w =
      ⟨extend l y.2 gates, frameRun (List.ofFn y.1) frames, List.ofFn w.2.2 ++ List.ofFn y.1⟩ := by
  dsimp only [finalState]
  rw [run_trace]
  dsimp only [readoutEquiv, Equiv.coe_fn_mk]
  rw [extend_trace_final]

private theorem observed_out (l : List I) (gates : I → A) (frames : A × A) {r : ℕ}
    (w : World l r A) {mask : Retained I l.length r} (j : mask.out) :
    (observe mask (finalState l gates frames w)).2.1 j =
      (readoutEquiv l gates (w.1, w.2.1)).1 j.val := by
  rw [readout_spec]
  simp [observe]

private theorem observed_frame (l : List I) (gates : I → A) (frames : A × A) {r : ℕ}
    (w : World l r A) {mask : Retained I l.length r} (b : mask.frames) :
    (observe mask (finalState l gates frames w)).2.2.2 b =
      component frames (b.val ^^ (l.length % 2 == 1)) +
        ∑ i ∈ positions b.val, (readoutEquiv l gates (w.1, w.2.1)).1 i := by
  rw [readout_spec]
  exact frame_formula _ _ _

omit [DecidableEq I] in
private theorem recover_emission {m r : ℕ} {mask : Retained I m r} (j : Fin m)
    {x y : Fin m → A} (hout : ∀ k ∈ mask.out, x k = y k)
    (hframe : ∀ b ∈ mask.frames, (∑ k ∈ positions b, x k) = ∑ k ∈ positions b, y k)
    (h : j ∈ mask.out ∨
      (frameOf j ∈ mask.frames ∧ ∀ k, frameOf k = frameOf j → k ≠ j → k ∈ mask.out)) :
    x j = y j := by
  rcases h with hj | ⟨hf, hall⟩
  · exact hout j hj
  · have hj : j ∈ positions (frameOf j) := by simp [positions]
    have reads : (∑ k ∈ (positions (frameOf j)).erase j, x k) =
        ∑ k ∈ (positions (frameOf j)).erase j, y k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hp := Finset.mem_erase.mp hk
      exact hout k (hall _ (Finset.mem_filter.mp hp.2).2 hp.1)
    have parity := hframe _ hf
    rw [← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ y hj, reads] at parity
    exact add_left_cancel parity

private def deltaAt {m : ℕ} (j : Fin m) (a : A) (k : Fin m) : A := if k = j then a else 0

private theorem deltaSum {m : ℕ} (j : Fin m) (a : A) (b : Bool) :
    (∑ k ∈ positions b, deltaAt j a k) = if frameOf j = b then a else 0 := by
  by_cases h : frameOf j = b
  · rw [ite_eq_left h, Finset.sum_eq_single j]
    · simp [deltaAt]
    · intro k _ hk
      simp [deltaAt, hk]
    · simp [positions, h]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    have ne : k ≠ j := by rintro rfl; exact h hk'
    simp [deltaAt, ne]

omit [DecidableEq I] in
private theorem missing_collision {m r : ℕ} (mask : Retained I m r) (j : Fin m)
    (hj : j ∉ mask.out)
    (hm : ¬ (frameOf j ∈ mask.frames ∧
      ∀ k, frameOf k = frameOf j → k ≠ j → k ∈ mask.out)) (a : A) :
    ∃ x : Fin m → A, x j = a ∧ (∀ k ∈ mask.out, x k = 0) ∧
      ∀ b ∈ mask.frames, ∑ k ∈ positions b, x k = 0 := by
  classical
  by_cases hframe : frameOf j ∈ mask.frames
  · have he : ∃ k, frameOf k = frameOf j ∧ k ≠ j ∧ k ∉ mask.out := by
      by_contra none
      apply hm
      refine ⟨hframe, fun k hp hk => ?_⟩
      by_contra ho
      exact none ⟨k, hp, hk, ho⟩
    obtain ⟨k, hp, hk, ho⟩ := he
    refine ⟨fun t => deltaAt j a t + deltaAt k (-a) t, ?_, ?_, ?_⟩
    · simp [deltaAt, Ne.symm hk]
    · intro t ht
      have htj : t ≠ j := by rintro rfl; exact hj ht
      have htk : t ≠ k := by rintro rfl; exact ho ht
      simp [deltaAt, htj, htk]
    · intro b _
      rw [Finset.sum_add_distrib, deltaSum, deltaSum, hp]
      split <;> simp
  · refine ⟨deltaAt j a, by simp [deltaAt], ?_, ?_⟩
    · intro k hk
      have ne : k ≠ j := by rintro rfl; exact hj hk
      simp [deltaAt, ne]
    · intro b hb
      have hne : frameOf j ≠ b := fun he => hframe (he.symm ▸ hb)
      rw [deltaSum, ite_eq_right hne]


private theorem truth_readout (l : List I) (gates : I → A) (w : (Visited l → A) × (Fin l.length → A))
    (i : Visited l) :
    w.1 i = gates i.val + (readoutEquiv l gates w).1 (first l i) := by
  have h := congrArg (fun x : (Visited l → A) × (Fin l.length → A) => x.1 i)
    ((readoutEquiv l gates).symm_apply_apply w)
  exact h.symm

/-- All coordinates of the observation carrier, including the retained queue positions. -/
abbrev Readout {m r : ℕ} (mask : Retained I m r) (A : Type*) :=
  (mask.gates → A) × (mask.out → A) × (mask.tail → A) × (mask.frames → A)

/-- The target emission is directly kept or is the only erased member of a kept frame. -/
def Ready {m r : ℕ} (mask : Retained I m r) (j : Fin m) : Prop :=
  j ∈ mask.out ∨
    (frameOf j ∈ mask.frames ∧ ∀ k, frameOf k = frameOf j → k ≠ j → k ∈ mask.out)

private theorem observe_fiber (l : List I) (gates : I → A) (frames : A × A) {r : ℕ}
    (mask : Retained I l.length r) {v w : World l r A}
    (he : observe mask (finalState l gates frames v) = observe mask (finalState l gates frames w))
    (j : Fin l.length) (hj : Ready mask j) :
    (readoutEquiv l gates (v.1, v.2.1)).1 j = (readoutEquiv l gates (w.1, w.2.1)).1 j := by
  apply recover_emission (mask := mask) j _ _ hj
  · intro k hk
    have h := congrFun (congrArg (fun x : Readout mask A => x.2.1) he) ⟨k, hk⟩
    rw [observed_out, observed_out] at h
    exact h
  · intro b hb
    have h := congrFun (congrArg (fun x : Readout mask A => x.2.2.2) he) ⟨b, hb⟩
    rw [observed_frame, observed_frame] at h
    exact add_left_cancel h

private theorem world_of_readout (l : List I) (gates : I → A) (frames : A × A) {r : ℕ}
    (out : Fin l.length → A) (last : Visited l → A) (tail : Fin r → A)
    (mask : Retained I l.length r) :
    let v := (readoutEquiv l gates).symm (out, last)
    let w : World l r A := (v.1, v.2, tail)
    observe mask (finalState l gates frames w) =
      (fun i => extend l last gates i.val, fun j => out j.val, fun k => tail k.val,
        fun b => component frames (b.val ^^ (l.length % 2 == 1)) + ∑ i ∈ positions b.val, out i) := by
  dsimp only
  rw [readout_spec, (readoutEquiv l gates).apply_symm_apply]
  have hframe (b : mask.frames) := frame_formula out frames b.val
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i
    simp [observe]
  · funext k
    simp [observe, List.getElem?_append_left]
  · exact funext hframe

/-- Exact recovery of any selected visited truth restriction from retained final coordinates.
Initial gates and frames are fixed and known. -/
theorem recovery_iff [Nontrivial A] (l : List I) (gates : I → A) (frames : A × A) {r : ℕ}
    (mask : Retained I l.length r) (S : Set (Visited l)) :
    (∃ decode : Readout mask A → (S → A),
      ∀ w : World l r A, ∀ i : S, decode (observe mask (finalState l gates frames w)) i = w.1 i.val) ↔
      ∀ i ∈ S, Ready mask (first l i) := by
  classical
  constructor
  · rintro ⟨decode, hd⟩ i hi
    by_contra h
    let j := first l i
    have hj : j ∉ mask.out := fun hm => h (Or.inl hm)
    have hframe : ¬ (frameOf j ∈ mask.frames ∧
        ∀ k, frameOf k = frameOf j → k ≠ j → k ∈ mask.out) := fun hm => h (Or.inr hm)
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    obtain ⟨out, hvalue, hvisible, hparity⟩ := missing_collision mask j hj hframe a
    let e := readoutEquiv l gates
    let x := e.symm (out, (0 : Visited l → A))
    let y := e.symm ((0 : Fin l.length → A), (0 : Visited l → A))
    let v : World l r A := (x.1, x.2, 0)
    let w : World l r A := (y.1, y.2, 0)
    have obs : observe mask (finalState l gates frames v) =
        observe mask (finalState l gates frames w) := by
      rw [show v = (x.1, x.2, 0) by rfl, show w = (y.1, y.2, 0) by rfl]
      rw [world_of_readout l gates frames out 0 0 mask, world_of_readout l gates frames 0 0 0 mask]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
      · exact funext (fun k => hvisible k.val k.property)
      · funext b
        dsimp only
        rw [hparity b.val b.property]
        simp
    have truthEq := (hd v ⟨i, hi⟩).symm.trans ((congrArg (fun p => decode p ⟨i, hi⟩) obs).trans
      (hd w ⟨i, hi⟩))
    change gates i.val + out j = gates i.val + 0 at truthEq
    exact ha (hvalue.symm.trans (add_left_cancel truthEq))
  · intro h
    let obs : World l r A → Readout mask A := fun w =>
      observe mask (finalState l gates frames w)
    let target : World l r A → S → A := fun w i => w.1 i.val
    have hf : Function.FactorsThrough target obs := by
      intro v w eq
      funext i
      change v.1 i.val = w.1 i.val
      rw [truth_readout l gates (v.1, v.2.1) i.val,
        truth_readout l gates (w.1, w.2.1) i.val,
        observe_fiber l gates frames mask (v := v) (w := w) eq _ (h i.val i.property)]
    obtain ⟨decode, hd⟩ := (Function.factorsThrough_iff target).mp hf
    exact ⟨decode, fun w i => (congrFun (congrFun hd w) i).symm⟩

/-- With unrestricted initial gates, an arbitrary replacement truth admits new initial
gates and a consumed input prefix giving the exact same final state. -/
theorem unknown_gates (l : List I) (truth other gates : I → A) (frames : A × A)
    (incoming : Fin l.length → A) (rest : List A) :
    ∃ gates' : I → A, ∃ incoming' : Fin l.length → A,
      run other l ⟨gates', frames, List.ofFn incoming' ++ rest⟩ =
        run truth l ⟨gates, frames, List.ofFn incoming ++ rest⟩ := by
  let t := trace truth l gates incoming
  let v := untrace other l t.1 t.2
  have ht : trace other l v.1 v.2 = t := trace_untrace _ _ _ _
  use v.1, v.2
  rw [run_trace, run_trace, ht]

end D5.S3.ObserverMemory.Dynamics.SwapQueueReadout
