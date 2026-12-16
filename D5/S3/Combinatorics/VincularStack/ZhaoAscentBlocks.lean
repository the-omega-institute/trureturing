/- GID: D5/S3/Combinatorics/VincularStack/ZhaoAscentBlocks
   generality: G
   mirror-B: D5/B/S3/Combinatorics/VincularStack/ZhaoAscentBlocks
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Sortable inputs are determined by a low word and two increasing high blocks. -/

import D5.S3.Combinatorics.VincularStack.ZhaoAscentMachine

/-! # Block structure of inputs accepted by Zhao's ascent stack -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.VincularStack.ZhaoAscentEnumeration

open Finset

open D5.S3.Combinatorics.VincularStack.AdjacentPeakMachine
  (decreasingSort_perm decreasingSort_pairwise_iff)

/-- The exact stack and the ordinary descending stack have the same output
    before the fixed last entry whenever the exact run is accepting. -/
private theorem accepted_eq_descendingOutput (input body : List ℕ) (b : ℕ)
    (hn : (input ++ body ++ [b]).Nodup) (hd : body.Pairwise (· > ·))
    (ha : Avoids231 (output input (body ++ [b]))) :
    output input (body ++ [b]) = descendingOutput input body ++ [b] := by
  induction input generalizing body with
  | nil => rfl
  | cons x input ih =>
    obtain ⟨p,s,hp,hs,hpgt,hsle⟩ := descendingPush_split x body
    have hsplit := (accepted_push_split hn hd ha).1
    have hp' : push x (body ++ [b]) = (p, (x :: s) ++ [b]) := by
      rw [descendingPush_eq] at hp
      have hfst : body.takeWhile (fun y => decide (x < y)) = p := by
        exact congrArg Prod.fst hp
      have hsnd : x :: body.dropWhile (fun y => decide (x < y)) = x :: s := by
        exact congrArg Prod.snd hp
      rw [hsplit, hfst]
      exact congrArg (fun l => (p, l ++ [b])) hsnd
    have hstep : output (x :: input) (body ++ [b]) =
        p ++ output input ((x :: s) ++ [b]) := by rw [output, hp']
    have hsub : (output input ((x :: s) ++ [b])).Sublist (output (x :: input) (body ++ [b])) := by
      rw [hstep]
      exact List.sublist_append_right _ _
    have hnd := (output_perm (x :: input) (body ++ [b])).nodup_iff.mpr
      (by simpa [List.append_assoc] using hn)
    have hnnext : (input ++ (x :: s) ++ [b]).Nodup := by
      simpa [List.append_assoc] using (output_perm input ((x :: s) ++ [b])).nodup_iff.mp
        (hsub.nodup hnd)
    have hxnd : (x :: body).Nodup :=
      (List.Sublist.cons_cons x ((List.sublist_append_left body [b]).trans
        (List.sublist_append_right input _))).nodup
        (by simpa [List.append_assoc] using hn)
    have hdnext := descendingPush_pairwise hd hxnd hs hsle
    rw [hstep, descendingOutput_cons, hp, ih (x :: s) hnnext hdnext (ha.sublist hsub),
      List.append_assoc]

/-- In any accepted exact run, the full suffix after the first input avoids 213. -/
private theorem accepted_input_avoids213 (input : List ℕ) (b : ℕ)
    (hn : (b :: input).Nodup) (ha : Avoids231 (output (b :: input) [])) :
    Avoids213 input := by
  have hswap : (input ++ [b]).Perm (b :: input) := by simp
  have hn' : (input ++ [] ++ [b]).Nodup := by
    simpa using hswap.nodup_iff.mpr hn
  have he : output (b :: input) [] = output input [b] := by simp [output, push]
  have ha' : Avoids231 (output input ([] ++ [b])) := he ▸ ha
  have hmodel := accepted_eq_descendingOutput input [] b hn' (by simp) ha'
  obtain ⟨p, hp, hd⟩ := (output_avoids_iff_descending input b hn).mp ha
  rw [he] at hp
  have hh : descendingOutput input [] = p :=
    List.append_cancel_right (hmodel.symm.trans hp)
  have hn'' := (List.nodup_cons.mp hn).2
  apply (decreasingSort_pairwise_iff hn'').mp
  exact (hh.symm ▸ hd).imp Nat.le_of_lt

/-- In an accepting move, a low letter following a high block above a low
    letter is smaller than that earlier low letter. -/
private theorem low_below_previous_low {b x u : ℕ} {high rest input : List ℕ}
    (hne : high ≠ []) (hh : ∀ y ∈ high, b < y) (hub : u < b) (hxb : x < b)
    (hn : ((x :: input) ++ (high ++ u :: rest) ++ [b]).Nodup)
    (hd : (high ++ u :: rest).Pairwise (· > ·))
    (ha : Avoids231 (output (x :: input) ((high ++ u :: rest) ++ [b]))) : x < u := by
  by_contra! hux
  obtain ⟨p,y,rfl⟩ : ∃ p y, high = p ++ [y] :=
    ⟨high.dropLast, high.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hyb := hh y (by simp)
  have hxp : ∀ z ∈ p ++ [y], decide (x < z) = true :=
    fun z hz => decide_eq_true (hxb.trans (hh z hz))
  have htake : (p ++ [y] ++ u :: rest).takeWhile (fun z => decide (x < z)) = p ++ [y] := by
    rw [List.takeWhile_append_of_pos hxp]
    simp [not_lt_of_ge hux]
  have hdrop : (p ++ [y] ++ u :: rest).dropWhile (fun z => decide (x < z)) = u :: rest := by
    have hs := List.takeWhile_append_dropWhile
      (p := fun z => decide (x < z)) (l := p ++ [y] ++ u :: rest)
    rw [htake] at hs
    exact List.append_cancel_left hs
  have hp' : push x (p ++ y :: ((u :: rest) ++ [b])) =
      (p ++ [y], x :: ((u :: rest) ++ [b])) := by
    have h := (accepted_push_split hn hd ha).1
    rw [htake, hdrop] at h
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  have hb := (push_last_blocker hp').1
  have hsm : ∀ z ∈ u :: rest, z ≤ x := by
    have hd' := (List.pairwise_append.mp hd).2.1
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hux
    · exact ((List.pairwise_cons.mp hd').1 _ hz).le.trans hux
  have hdesc : descentAbove x (y :: ((u :: rest) ++ [b])) = false := by
    have hguard := blocks_small_body (b := b) hsm
    have hguard' : (descentAbove x ((u :: rest) ++ [b]) ||
        (decide (x < u) && (rest ++ [b]).any (fun z => decide (u < z)))) = false := hguard
    have he := (Bool.or_eq_false_iff.mp hguard').1
    rw [descentAbove_cons, he]
    simp [not_lt_of_ge hux]
  have hnr : (((u :: rest) ++ [b]).any (fun z => decide (y < z))) = false := by
    simp only [List.any_eq_false, decide_eq_true_eq]
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact not_lt_of_ge ((hsm _ hz).trans (hxb.trans hyb).le)
    · have he : z = b := by simpa using hz
      exact not_lt_of_ge (he ▸ hyb.le)
  change (descentAbove x (y :: ((u :: rest) ++ [b])) ||
      (decide (x < y) && ((u :: rest) ++ [b]).any (fun z => decide (y < z)))) = true at hb
  simp only [hdesc, hnr, Bool.and_false, Bool.or_false, Bool.false_eq_true] at hb

/-- Run a prefix up to the point at which the next unread input would enter. -/
private def snapshot : List ℕ → List ℕ → List ℕ × List ℕ
  | [], stack => ([], stack)
  | x :: input, stack =>
    let (popped,next) := push x stack
    let (out,last) := snapshot input next
    (popped ++ out,last)

private theorem output_append (pre post stack : List ℕ) :
    output (pre ++ post) stack =
      (snapshot pre stack).1 ++ output post (snapshot pre stack).2 := by
  induction pre generalizing stack with
  | nil => rfl
  | cons x pre ih =>
    obtain ⟨p,s,hp,_,_⟩ := push_split x stack
    simp only [List.cons_append, output, snapshot, hp]
    rw [ih, List.append_assoc]

private theorem snapshot_nil_output (pre stack : List ℕ) :
    output pre stack = (snapshot pre stack).1 ++ (snapshot pre stack).2 := by
  simpa only [List.append_nil, output] using output_append pre [] stack

private theorem snapshot_bottom (pre body : List ℕ) (b : ℕ) :
    ∃ p s, snapshot pre (body ++ [b]) = (p, s ++ [b]) := by
  induction pre generalizing body with
  | nil => exact ⟨[],body,rfl⟩
  | cons x pre ih =>
    obtain ⟨p,s,hp,_,_⟩ := push_bottom x b body
    obtain ⟨q,t,ht⟩ := ih (x :: s)
    exact ⟨p ++ q,t,by simp only [snapshot,hp,ht]⟩

private theorem snapshot_push_block {input body : List ℕ} {b : ℕ}
    (h : (input.reverse ++ body).Pairwise (· > ·)) :
    snapshot input (body ++ [b]) = ([], (input.reverse ++ body) ++ [b]) := by
  induction input generalizing body with
  | nil => rfl
  | cons x input ih =>
    have hh : (input.reverse ++ (x :: body)).Pairwise (· > ·) := by
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using h
    have hx : ∀ y ∈ body, y ≤ x := fun _ hy => ((List.pairwise_cons.mp
      (List.pairwise_append.mp hh).2.1).1 _ hy).le
    have hp : push x (body ++ [b]) = ([], (x :: body) ++ [b]) := by
      have hb := blocks_small_body (b := b) hx
      cases body with
      | nil => simp [push]
      | cons u body =>
        change blocks x (u :: (body ++ [b])) = false at hb
        simp only [List.cons_append, push, hb, Bool.false_eq_true, ite_false]
    simp only [snapshot, hp, ih hh, List.nil_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]

/-- At each accepted prefix the body is descending. -/
private theorem accepted_snapshot {pre post body : List ℕ} {b : ℕ}
    (hn : ((pre ++ post) ++ body ++ [b]).Nodup) (hd : body.Pairwise (· > ·))
    (ha : Avoids231 (output (pre ++ post) (body ++ [b]))) :
    ∃ emitted newBody, snapshot pre (body ++ [b]) = (emitted, newBody ++ [b]) ∧
      newBody.Pairwise (· > ·) ∧
      (post ++ newBody ++ [b]).Nodup ∧ Avoids231 (output post (newBody ++ [b])) := by
  induction pre generalizing body with
  | nil => exact ⟨[],body,rfl,hd,hn,ha⟩
  | cons x pre ih =>
    simp only [List.cons_append] at ha hn
    obtain ⟨p,s,hp,_,hds⟩ := push_accepted_preserves_dec hn hd ha
    have ho : output (x :: (pre ++ post)) (body ++ [b]) =
        p ++ output (pre ++ post) ((x :: s) ++ [b]) := by rw [output, hp]
    have hsub : (output (pre ++ post) ((x :: s) ++ [b])).Sublist
        (output (x :: (pre ++ post)) (body ++ [b])) := by
      rw [ho]
      exact List.sublist_append_right _ _
    have hnd := (output_perm (x :: (pre ++ post)) (body ++ [b])).nodup_iff.mpr
      (by simpa [List.append_assoc] using hn)
    have hf : ((pre ++ post) ++ (x :: s) ++ [b]).Nodup := by
      simpa [List.append_assoc] using (output_perm (pre ++ post) ((x :: s) ++ [b])).nodup_iff.mp
        (hsub.nodup hnd)
    obtain ⟨q,t,hq,ht,hnd',ha'⟩ := ih hf hds (ha.sublist hsub)
    exact ⟨p ++ q,t,by simp only [snapshot,hp,hq],ht,hnd',ha'⟩

/-- A low-only stack has exactly the pop rule of the ordinary descending machine. -/
private theorem low_only_push {b x : ℕ} {body p s : List ℕ}
    (hxb : x < b) (hlo : ∀ y ∈ body, y < b) (hdec : body.Pairwise (· > ·))
    (he : body = p ++ s) (hp : ∀ y ∈ p, x < y)
    (hs : s = [] ∨ ∃ y u, s = y :: u ∧ y ≤ x) :
    push x (body ++ [b]) = (p, (x :: s) ++ [b]) := by
  have hall : ∀ y ∈ s, y ≤ x := by
    cases hs with
    | inl he => simp [he]
    | inr hh =>
      obtain ⟨y,u,rfl,hy⟩ := hh
      have hsdec := hdec.sublist (he ▸ List.sublist_append_right p (y :: u))
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact ((List.pairwise_cons.mp hsdec).1 z hz).le.trans hy
  have hpbelow : ∀ y ∈ p, y < b := fun y hy => hlo y (he ▸ List.mem_append_left s hy)
  have hpdec : p.Pairwise (· > ·) := hdec.sublist (he ▸ List.sublist_append_left p s)
  rw [he]
  apply low_push_of_split hxb hpdec hp (fun h => (lt_irrefl b) (hpbelow b h)) hall
  intro hpne _
  cases p with
  | nil => contradiction
  | cons y p => exact ⟨y,by simp,hpbelow y (by simp)⟩

private theorem low_only_output (input body : List ℕ) (b : ℕ)
    (hi : ∀ y ∈ input, y < b) (hb : ∀ y ∈ body, y < b)
    (hd : body.Pairwise (· > ·)) (hn : (input ++ body).Nodup) :
    output input (body ++ [b]) = descendingOutput input body ++ [b] := by
  induction input generalizing body with
  | nil => rfl
  | cons x input ih =>
    obtain ⟨p,s,hp,he,hpgt,hs⟩ := descendingPush_split x body
    have hxb := hi x (by simp)
    have hxnd := (List.Sublist.cons_cons x (List.sublist_append_right input body)).nodup hn
    have hdnext := descendingPush_pairwise hd hxnd he hs
    have hlo : ∀ y ∈ x :: s, y < b := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hxb
      · exact hb y (he ▸ List.mem_append_right p hy)
    have hnout : (descendingOutput (x :: input) body).Nodup :=
      (decreasingSort_perm (x :: input) body).nodup_iff.mpr hn
    rw [descendingOutput_cons, hp] at hnout
    have hnnext := (decreasingSort_perm input (x :: s)).nodup_iff.mp (List.nodup_append.mp hnout).2.1
    rw [output, low_only_push hxb hb hd he hpgt hs, descendingOutput_cons, hp]
    exact (congrArg (p ++ ·) (ih (x :: s)
      (fun y hy => hi y (List.mem_cons_of_mem _ hy)) hlo hdnext hnnext)).trans
      (List.append_assoc p _ _).symm

/-- The part before the first low input is either empty or an increasing high block,
    and its entire reversal leaves when the first low enters. -/
private theorem first_low_flush {b x : ℕ} {high : List ℕ}
    (hx : x < b) (hh : ∀ y ∈ high, b < y) (hd : high.Pairwise (· > ·)) :
    push x (high ++ [b]) = (high, [x,b]) := by
  have hdx : ∀ y ∈ high, x < y := fun y hy => hx.trans (hh y hy)
  have hnb : b ∉ high := fun hy => (Nat.lt_irrefl b) (hh b hy)
  have h := low_push_of_split (p := high) (s := []) hx hd hdx hnb (by simp) (by simp)
  rw [List.append_nil] at h
  exact h

private theorem snapshot_append (pre post stack : List ℕ) :
    snapshot (pre ++ post) stack =
      ((snapshot pre stack).1 ++ (snapshot post (snapshot pre stack).2).1,
        (snapshot post (snapshot pre stack).2).2) := by
  induction pre generalizing stack with
  | nil => simp [snapshot]
  | cons x pre ih =>
    obtain ⟨p,s,hp,_,_⟩ := push_split x stack
    simp only [List.cons_append, snapshot, hp, ih, List.append_assoc]

private theorem snapshot_prefix_perm (pre stack : List ℕ) :
    ((snapshot pre stack).1 ++ (snapshot pre stack).2).Perm (pre ++ stack) := by
  rw [← snapshot_nil_output]
  exact output_perm _ _

private theorem accepted_snapshot_order {pre post body : List ℕ} {b : ℕ}
    (hn : ((pre ++ post) ++ body ++ [b]).Nodup) (hd : body.Pairwise (· > ·))
    (ha : Avoids231 (output (pre ++ post) (body ++ [b])))
    {emitted newBody : List ℕ} (hsnap : snapshot pre (body ++ [b]) = (emitted, newBody ++ [b])) :
    (∀ y ∈ emitted, ∀ z ∈ post, z < y) ∧
      (∀ y ∈ emitted, ∀ z ∈ newBody, z < y) := by
  have he : output (pre ++ post) (body ++ [b]) = emitted ++ output post (newBody ++ [b]) := by
    rw [output_append, hsnap]
  obtain ⟨front,hf,hfront⟩ := output_accepted_descending (pre ++ post) body b hn hd ha
  obtain ⟨tail,ht⟩ := output_bottom post newBody b
  have hcancel : front = emitted ++ tail := by
    rw [he, ht, ← List.append_assoc] at hf
    exact List.append_cancel_right hf.symm
  rw [hcancel] at hfront
  have hcross := (List.pairwise_append.mp hfront).2.2
  have hperm : tail.Perm (post ++ newBody) := by
    have hh := output_perm post (newBody ++ [b])
    rw [ht, ← List.append_assoc] at hh
    exact (List.perm_append_right_iff [b]).mp hh
  constructor
  · intro y hy z hz
    exact hcross y hy z (hperm.mem_iff.mpr (List.mem_append_left _ hz))
  · intro y hy z hz
    exact hcross y hy z (hperm.mem_iff.mpr (List.mem_append_right _ hz))

private theorem accepted_high_snapshot {b : ℕ} {pre post body : List ℕ}
    (hh : ∀ y ∈ pre, b < y)
    (hn : ((pre ++ post) ++ body ++ [b]).Nodup) (hd : body.Pairwise (· > ·))
    (ha : Avoids231 (output (pre ++ post) (body ++ [b]))) :
    snapshot pre (body ++ [b]) = ([], (pre.reverse ++ body) ++ [b]) ∧
      (pre.reverse ++ body).Pairwise (· > ·) := by
  induction pre generalizing body with
  | nil => exact ⟨rfl,hd⟩
  | cons x pre ih =>
    have hn' : ((x :: (pre ++ post)) ++ body ++ [b]).Nodup := hn
    have ha' : Avoids231 (output (x :: (pre ++ post)) (body ++ [b])) := ha
    obtain ⟨p,s,hp,hs,hds⟩ := push_accepted_preserves_dec hn' hd ha'
    have hpnil := high_push_no_pop (hh x (by simp)) hp hs hds
    subst p
    have hbs : body = s := hs
    subst s
    have he : output (x :: (pre ++ post)) (body ++ [b]) =
        output (pre ++ post) ((x :: body) ++ [b]) := by simp only [output,hp,List.nil_append]
    have hnd : ((pre ++ post) ++ (x :: body) ++ [b]).Nodup := by
      have hout := (output_perm (x :: (pre ++ post)) (body ++ [b])).nodup_iff.mpr
        (by simpa [List.append_assoc] using hn')
      rw [he] at hout
      simpa [List.append_assoc] using
        (output_perm (pre ++ post) ((x :: body) ++ [b])).nodup_iff.mp hout
    obtain ⟨hr,hd'⟩ := ih (body := x :: body) (fun y hy => hh y (List.mem_cons_of_mem _ hy))
      hnd hds (he ▸ ha')
    have hreverse : (x :: pre).reverse ++ body = pre.reverse ++ (x :: body) := by
      simp [List.reverse_cons,List.append_assoc]
    exact ⟨by simp only [snapshot,hp,hr,List.nil_append,hreverse], hreverse ▸ hd'⟩

private theorem snapshot_last_input {pre : List ℕ} {u b : ℕ} :
    ∃ emitted tail, snapshot (pre ++ [u]) [b] = (emitted, (u :: tail) ++ [b]) := by
  obtain ⟨emitted,body,hs⟩ := snapshot_bottom pre [] b
  have hs' : snapshot pre [b] = (emitted, body ++ [b]) := hs
  obtain ⟨p,s,hp,_,_⟩ := push_bottom u b body
  exact ⟨emitted ++ p,s,by simp only [snapshot_append,hs',snapshot,hp,
    List.append_nil]⟩

private theorem flush_has_previous_low {x b u : ℕ} {high tail input : List ℕ}
    (hxb : x < b) (hub : u < b) (hhu : ∀ y ∈ high, b < y) (hune : high ≠ [])
    (hun : ((x :: input) ++ (high ++ u :: tail) ++ [b]).Nodup)
    (hd : (high ++ u :: tail).Pairwise (· > ·))
    (ha : Avoids231 (output (x :: input) ((high ++ u :: tail) ++ [b]))) :
    u ∈ (push x ((high ++ u :: tail) ++ [b])).1 := by
  have hxu := low_below_previous_low hune hhu hub hxb hun hd ha
  rw [(accepted_push_split hun hd ha).1]
  simp only [List.takeWhile_append_of_pos (fun y hy => decide_eq_true (hxb.trans (hhu y hy))),
    List.mem_append, List.takeWhile_cons, decide_eq_true hxu, ite_true, List.mem_cons]
  exact Or.inr (Or.inl trivial)

/-- A noninitial high block is reached with its preceding low at the top
    of the older body. No element below the pivot can have exited then. -/
private theorem accepted_block_before {pre high post : List ℕ} {u b : ℕ}
    (hne : high ≠ []) (hh : ∀ y ∈ high, b < y)
    (hn : (((pre ++ [u]) ++ (high ++ post)) ++ [b]).Nodup)
    (ha : Avoids231 (output ((pre ++ [u]) ++ (high ++ post)) [b])) :
    ∃ emitted tail, snapshot (pre ++ [u]) [b] = (emitted,(u :: tail) ++ [b]) ∧
      (u :: tail).Pairwise (· > ·) ∧ (high.reverse ++ u :: tail).Pairwise (· > ·) ∧
      (∀ y ∈ emitted, b < y) ∧
      ((post ++ (high.reverse ++ u :: tail)) ++ [b]).Nodup ∧
      Avoids231 (output post ((high.reverse ++ u :: tail) ++ [b])) := by
  obtain ⟨emitted,tail,hs⟩ := snapshot_last_input (pre := pre) (u := u) (b := b)
  have hn₁ : (((pre ++ [u]) ++ (high ++ post)) ++ [] ++ [b]).Nodup := by simpa using hn
  obtain ⟨e,body,he,hdec,hnd,ha'⟩ := accepted_snapshot
    (body := []) (by exact hn₁) (by simp) ha
  change snapshot (pre ++ [u]) [b] = (e, body ++ [b]) at he
  have hpair := Prod.mk.inj (he.symm.trans hs)
  have hb : body = u :: tail := List.append_cancel_right hpair.2
  subst body
  obtain ⟨hr,hdhigh⟩ := accepted_high_snapshot hh hnd hdec ha'
  have ho : output (high ++ post) ((u :: tail) ++ [b]) =
      output post ((high.reverse ++ u :: tail) ++ [b]) := by
    simp only [output_append,hr,List.nil_append]
  have hn₃ : ((post ++ (high.reverse ++ u :: tail)) ++ [b]).Nodup := by
    have hperm := output_perm (high ++ post) ((u :: tail) ++ [b])
    have hnout := hperm.nodup_iff.mpr (by simpa [List.append_assoc] using hnd)
    rw [ho] at hnout
    simpa [List.append_assoc] using
      (output_perm post ((high.reverse ++ u :: tail) ++ [b])).nodup_iff.mp hnout
  have hord := (accepted_snapshot_order hn₁ (by simp) ha hs).1
  have hem : ∀ y ∈ emitted, b < y := by
    intro y hy
    cases high with
    | nil => exact (hne rfl).elim
    | cons z high => exact (hh z (by simp)).trans (hord y hy z (by simp))
  exact ⟨emitted,tail,hs,hdec,hdhigh,hem,hn₃,ho ▸ ha'⟩

/-- After an accepting high block followed by a low, all unread letters are
    smaller than the low letter that preceded the high block. -/
private theorem accepted_block_flush {b x u : ℕ} {high tail input : List ℕ}
    (hub : u < b) (hxb : x < b) (hh : ∀ y ∈ high, b < y) (hne : high ≠ [])
    (hn : ((x :: input) ++ (high ++ u :: tail) ++ [b]).Nodup)
    (hd : (high ++ u :: tail).Pairwise (· > ·))
    (ha : Avoids231 (output (x :: input) ((high ++ u :: tail) ++ [b]))) :
    ∀ y ∈ x :: input, y < u := by
  have hxu := low_below_previous_low hne hh hub hxb hn hd ha
  have hup := flush_has_previous_low hxb hub hh hne hn hd ha
  obtain ⟨p,s,hp,he,hdesc⟩ := push_accepted_preserves_dec hn hd ha
  rw [hp] at hup
  have hsnap : snapshot [x] ((high ++ u :: tail) ++ [b]) = (p,(x :: s) ++ [b]) := by
    simp only [snapshot,hp,List.append_nil]
  have hn' : (([x] ++ input) ++ (high ++ u :: tail) ++ [b]).Nodup := hn
  have horder := (accepted_snapshot_order hn' hd ha hsnap).1
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hxu
  · exact horder _ hup _ hy

/-- In an accepting input, any noninitial maximal high block immediately follows
    the largest low input, and every subsequent input is low. -/
private theorem accepted_second_block {pre high post : List ℕ} {u b : ℕ}
    (hu : u < b) (hne : high ≠ []) (hh : ∀ y ∈ high, b < y)
    (hpost : post = [] ∨ ∃ x input, post = x :: input ∧ x < b)
    (hn : (((pre ++ [u]) ++ (high ++ post)) ++ [b]).Nodup)
    (ha : Avoids231 (output ((pre ++ [u]) ++ (high ++ post)) [b])) :
    (∀ y ∈ pre, y < b → y < u) ∧ (∀ y ∈ post, y < u) ∧
      high.Pairwise (· < ·) := by
  obtain ⟨emitted,tail,hs,hd,hhigh,hem,hnd,ha'⟩ := accepted_block_before hne hh hn ha
  refine ⟨?_,?_,?_⟩
  · intro y hy hyb
    have hy₁ : y ∈ ((pre ++ [u]) ++ [b]) := by simp [hy]
    have hp := snapshot_prefix_perm (pre ++ [u]) [b]
    rw [hs] at hp
    have hy₂ := hp.mem_iff.mpr hy₁
    have hy₃ : y ∈ tail := by
      have hyu : y ≠ u := by
        intro he
        subst y
        have hf := (List.nodup_append.mp (List.nodup_append.mp hn).1).1
        exact (List.nodup_append.mp hf).2.2 u hy u (by simp) rfl
      simpa [List.mem_append,hyu,ne_of_lt hyb,show y ∉ emitted from
        fun he => (not_lt_of_ge hyb.le) (hem y he)] using hy₂
    exact (List.pairwise_cons.mp hd).1 y hy₃
  · rcases hpost with rfl | ⟨x,input,rfl,hxb⟩
    · simp
    · have hh' : ∀ y ∈ high.reverse, b < y := by simpa using hh
      have hne' : high.reverse ≠ [] := by simpa using hne
      exact accepted_block_flush hu hxb hh' hne' hnd hhigh ha'
  · exact List.pairwise_reverse.mp (List.pairwise_append.mp hhigh).1

/-- Split a list at its first failure of a Boolean test. -/
private theorem split_initial (test : ℕ → Bool) (word : List ℕ) :
    ∃ pre post, word = pre ++ post ∧ (∀ y ∈ pre, test y = true) ∧
      (post = [] ∨ ∃ x tail, post = x :: tail ∧ test x = false) := by
  induction word with
  | nil => exact ⟨[],[],rfl,by simp,Or.inl rfl⟩
  | cons x word ih =>
    by_cases hw : test x = true
    · obtain ⟨pre,post,he,ht,hpost⟩ := ih
      refine ⟨x :: pre, post, by simp [he], ?_, hpost⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hw
      · exact ht y hy
    · exact ⟨[],x :: word,rfl,by simp,Or.inr ⟨x,word,rfl,by simpa using hw⟩⟩

private theorem split_initial_high (b : ℕ) (word : List ℕ) (hnb : b ∉ word) :
    ∃ high post, word = high ++ post ∧ (∀ y ∈ high, b < y) ∧
      (post = [] ∨ ∃ y tail, post = y :: tail ∧ y < b) := by
  obtain ⟨high,post,he,hh,hp⟩ := split_initial (fun x => decide (b < x)) word
  refine ⟨high,post,he,fun y hy => of_decide_eq_true (hh y hy),?_⟩
  rcases hp with rfl | ⟨y,tail,rfl,hby⟩
  · exact Or.inl rfl
  · have hn : y ≠ b := by
      intro e
      subst y
      exact hnb (by simp [he])
    have h : ¬ b < y := of_decide_eq_false hby
    exact Or.inr ⟨y,tail,rfl,by omega⟩

private theorem split_initial_low (b x : ℕ) (tail : List ℕ) (hxb : x < b)
    (hnb : b ∉ x :: tail) :
    ∃ pre u high, x :: tail = (pre ++ [u]) ++ high ∧
      (∀ y ∈ pre ++ [u], y < b) ∧
      (high = [] ∨ ∃ z rest, high = z :: rest ∧ b < z) := by
  obtain ⟨low,high,he,hl,hh⟩ := split_initial (fun x => decide (x < b)) tail
  have hne : x :: low ≠ [] := by simp
  obtain ⟨pre,u,hpre⟩ : ∃ pre u, x :: low = pre ++ [u] := by
    exact ⟨(x :: low).dropLast, (x :: low).getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have he' : x :: tail = (pre ++ [u]) ++ high := by
    rw [he, ← List.cons_append, hpre]
  refine ⟨pre,u,high,he',?_,?_⟩
  · rw [← hpre]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hxb
    · exact of_decide_eq_true (hl y hy)
  · rcases hh with rfl | ⟨z,rest,rfl,hz⟩
    · exact Or.inl rfl
    · have hn : z ≠ b := by
        intro e
        subst z
        exact hnb (by simp [he'])
      have hc : ¬ z < b := of_decide_eq_false hz
      exact Or.inr ⟨z,rest,rfl,by omega⟩

/-- The initial high block is strictly increasing in any accepting run. -/
private theorem accepted_initial_high {b : ℕ} {high post : List ℕ}
    (hh : ∀ y ∈ high, b < y) (hn : ((high ++ post) ++ [b]).Nodup)
    (ha : Avoids231 (output (high ++ post) [b]))
    (hpost : post = [] ∨ ∃ x tail, post = x :: tail ∧ x < b) :
    high.Pairwise (· < ·) ∧
    (∀ y ∈ high, ∀ z ∈ post, b < z → z < y) := by
  have hn' : ((high ++ post) ++ [] ++ [b]).Nodup := by simpa using hn
  obtain ⟨hpre,hd⟩ := accepted_high_snapshot (body := []) hh hn' (by simp) ha
  have hrev : high.reverse.Pairwise (· > ·) := by simpa using hd
  refine ⟨List.pairwise_reverse.mp hrev,?_⟩
  intro y hy z hz hzb
  rcases hpost with rfl | ⟨x,post,rfl,hxb⟩
  · simp at hz
  · have hreverse : ∀ y ∈ high.reverse, b < y := by simpa using hh
    have hp := first_low_flush hxb hreverse hrev
    have hsn : snapshot (high ++ [x]) [b] = (high.reverse, [x] ++ [b]) := by
      have hr : snapshot high [b] = ([], high.reverse ++ [b]) := by simpa using hpre
      simp only [snapshot_append, hr, snapshot, hp, List.nil_append, List.append_nil]
      rfl
    have hword : (high ++ [x]) ++ post = high ++ x :: post := by simp
    rw [← hword] at hn ha
    have hn'' : (((high ++ [x]) ++ post) ++ [] ++ [b]).Nodup := by simpa using hn
    have hord := (accepted_snapshot_order (body := []) hn'' (by simp) ha hsn).1
    have hz' : z ∈ post := by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact (not_lt_of_ge hxb.le hzb).elim
      · exact hz'
    exact hord y (by simpa using hy) z hz'

/-- The shape uses an increasing initial block of high letters, a low core, and
    an increasing second block immediately above the maximum of the core. -/
def BlockShape (b : ℕ) (word : List ℕ) : Prop :=
  (word.Pairwise (· < ·) ∧ ∀ y ∈ word, b < y) ∨
  ∃ high before u inner after,
    word = high ++ ((before ++ [u]) ++ (inner ++ after)) ∧
    u < b ∧
    (∀ y ∈ before, y < u) ∧ (∀ y ∈ after, y < u) ∧
    high.Pairwise (· < ·) ∧ inner.Pairwise (· < ·) ∧
    (∀ y ∈ high, b < y) ∧ (∀ y ∈ inner, b < y) ∧
    (∀ y ∈ high, ∀ z ∈ inner, z < y) ∧
    Avoids213 ((before ++ [u]) ++ after)

/-- Every accepting input has the registered block shape. -/
private theorem accepted_block_shape (b : ℕ) (word : List ℕ)
    (hn : (b :: word).Nodup) (ha : Avoids231 (output word [b])) :
    BlockShape b word := by
  have hn' : (word ++ [b]).Nodup := by
    exact (List.perm_middle (a := b) (l₁ := word) (l₂ := [])).nodup_iff.mpr (by simpa using hn)
  have hcore : Avoids213 word :=
    accepted_input_avoids213 word b hn (by simpa [output,push] using ha)
  have hnb := (List.nodup_cons.mp hn).1
  obtain ⟨high,post,rfl,hh,hpost⟩ := split_initial_high b word hnb
  obtain ⟨hhi,hsep⟩ := accepted_initial_high hh hn' ha hpost
  rcases hpost with rfl | ⟨x,tail,rfl,hxb⟩
  · exact Or.inl ⟨by simpa using hhi,by simpa using hh⟩
  · have hnbpost : b ∉ x :: tail := fun h => hnb (List.mem_append_right _ h)
    obtain ⟨pre,u,next,hword,hlow,hnext⟩ := split_initial_low b x tail hxb hnbpost
    rw [hword] at hn hn' ha hcore hsep
    have hu := hlow u (by simp)
    rcases hnext with rfl | ⟨z,rest,rfl,hzb⟩
    · have hne : pre ++ [u] ≠ [] := by simp
      obtain ⟨m,hm,hmax⟩ : ∃ m ∈ pre ++ [u], ∀ y ∈ pre ++ [u], y ≤ m := by
        cases he : (pre ++ [u]).max? with
        | none => exact (hne (List.max?_eq_none_iff.mp he)).elim
        | some m => exact ⟨m,(List.max?_eq_some_iff.mp he).1,(List.max?_eq_some_iff.mp he).2⟩
      obtain ⟨left,right,hs⟩ := List.mem_iff_append.mp hm
      have hm' := hlow m hm
      have hnlow : (pre ++ [u]).Nodup := by
        exact (List.nodup_append.mp (show (high ++ (pre ++ [u])).Nodup by simpa using
          (List.nodup_cons.mp hn).2)).2.1
      have hhnd : (left ++ m :: right).Nodup := hs ▸ hnlow
      have hlt : ∀ y ∈ left ++ right, y < m := by
        intro y hy
        have hym : y ≠ m := by
          intro hm
          subst y
          rcases List.mem_append.mp hy with hy | hy
          · exact (List.nodup_append.mp hhnd).2.2 m hy m (by simp) rfl
          · exact (List.nodup_cons.mp (List.nodup_append.mp hhnd).2.1).1 hy
        have hyin : y ∈ pre ++ [u] := by
          rw [hs]
          rcases List.mem_append.mp hy with hy | hy
          · exact List.mem_append_left _ hy
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
        exact lt_of_le_of_ne (hmax y hyin) hym
      right
      refine ⟨high,left,m,[],right,?_,hm',?_,?_,hhi,by simp,hh,by simp,by simp,?_⟩
      · simp [hword,hs,List.append_assoc]
      · exact fun y hy => hlt y (List.mem_append_left _ hy)
      · exact fun y hy => hlt y (List.mem_append_right _ hy)
      · have hh : Avoids213 (pre ++ [u]) := hcore.sublist
          (by simp)
        simpa [hs,List.append_assoc] using hh
    · have hnbnext : b ∉ z :: rest := fun hy => (List.nodup_cons.mp hn).1
        (List.mem_append_right _ (List.mem_append_right _ hy))
      obtain ⟨inner,after,hinner,hhinner,hafter⟩ := split_initial_high b (z :: rest) hnbnext
      have hne : inner ≠ [] := by
        intro e
        subst inner
        have ha' : after = z :: rest := by simpa using hinner.symm
        rcases hafter with he | ⟨x,post,hp,hxb'⟩
        · simp [he] at ha'
        · rw [hp] at ha'
          have hhead : x = z := by simpa using congrArg List.head? ha'
          omega
      rw [hinner] at hn' ha hn hcore hsep
      have heq : high ++ ((pre ++ [u]) ++ (inner ++ after)) =
          ((high ++ pre) ++ [u]) ++ (inner ++ after) := by simp [List.append_assoc]
      have hn'' : ((((high ++ pre) ++ [u]) ++ (inner ++ after)) ++ [b]).Nodup := heq ▸ hn'
      have ha'' : Avoids231 (output (((high ++ pre) ++ [u]) ++ (inner ++ after)) [b]) := heq ▸ ha
      obtain ⟨hbefore,hpost,hinc⟩ := accepted_second_block hu hne hhinner hafter hn'' ha''
      right
      refine ⟨high,pre,u,inner,after,by rw [hword,hinner],hu,?_,hpost,hhi,hinc,hh,hhinner,?_,?_⟩
      · exact fun y hy => hbefore y (List.mem_append_right _ hy) (hlow y (by simp [hy]))
      · exact fun y hy z hz => hsep y hy z (List.mem_append_right _
          (List.mem_append_left _ hz)) (hhinner z hz)
      · apply hcore.sublist
        exact ((List.Sublist.refl (pre ++ [u])).append
          (List.sublist_append_right inner after)).trans (List.sublist_append_right high _)

private theorem prefix_increases_before_max {before after : List ℕ} {u : ℕ}
    (h : Avoids213 ((before ++ [u]) ++ after)) (hu : ∀ y ∈ before, y < u)
    (hn : before.Nodup) : (before ++ [u]).Pairwise (· < ·) := by
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_iff_forall_sublist.mpr ?_,by simp,by simpa using hu⟩
  intro x y hxy
  have hd := List.pairwise_iff_forall_sublist.mp (List.nodup_iff_pairwise_ne.mp hn) hxy
  by_contra! hyx
  have hlt : y < x := by omega
  have hx : x ∈ before := hxy.subset (by simp)
  have hpat : [x,y,u].Sublist ((before ++ [u]) ++ after) :=
    (hxy.append (List.Sublist.refl [u])).trans (List.sublist_append_left _ _)
  exact h ⟨x,y,u,hpat,hlt,hu x hx⟩

private theorem descendingOutput_increasing_prefix {pre post body : List ℕ}
    (hd : (pre.reverse ++ body).Pairwise (· > ·)) :
    descendingOutput (pre ++ post) body = descendingOutput post (pre.reverse ++ body) := by
  induction pre generalizing body with
  | nil => rfl
  | cons x pre ih =>
    have hrev : (x :: pre).reverse ++ body = pre.reverse ++ x :: body := by
      simp [List.reverse_cons,List.append_assoc]
    rw [hrev] at hd ⊢
    have hx : ∀ y ∈ body, y ≤ x :=
      fun _ hy => ((List.pairwise_cons.mp (List.pairwise_append.mp hd).2.1).1 _ hy).le
    have hp : descendingPush x body = ([], x :: body) := by
      cases body with
      | nil => rfl
      | cons y body => simp [descendingPush_eq,not_lt_of_ge (hx y (by simp))]
    simp only [List.cons_append,descendingOutput_cons,hp,List.nil_append,ih hd]

private theorem initial_high_then_increasing_low {high low : List ℕ} {b : ℕ}
    (hh : ∀ y ∈ high, b < y) (hhi : high.Pairwise (· < ·))
    (hl : ∀ y ∈ low, y < b) (hli : low.Pairwise (· < ·)) (hne : low ≠ []) :
    snapshot (high ++ low) [b] = (high.reverse, low.reverse ++ [b]) := by
  cases low with
  | nil => contradiction
  | cons x low =>
    have hr : snapshot high [b] = ([], high.reverse ++ [b]) := by
      have hp := snapshot_push_block (b := b) (body := [])
        (by simpa using (List.pairwise_reverse.mpr hhi :
          high.reverse.Pairwise (· > ·)))
      simpa using hp
    have hflush := first_low_flush (hl x (by simp)) (by simpa using hh)
      (List.pairwise_reverse.mpr hhi)
    have hlRev : (low.reverse ++ [x]).Pairwise (· > ·) := by
      rw [← List.reverse_cons]
      exact List.pairwise_reverse.mpr hli
    have hs := snapshot_push_block (b := b) hlRev
    have hs' : snapshot low [x,b] = ([], (low.reverse ++ [x]) ++ [b]) := hs
    simp only [snapshot_append,hr,snapshot,hflush,hs',List.nil_append,List.append_nil,
      List.reverse_cons]

/-- Above a nonempty low stack, a high block drains ahead of the ordinary low output
    as soon as the next low input is below the head. -/
private theorem second_high_then_low {high body unread : List ℕ} {b u : ℕ}
    (hshape : body.head? = some u) (hu : u < b)
    (hh : ∀ y ∈ high, b < y) (hhs : high.Pairwise (· > ·))
    (hlo : ∀ y ∈ body, y < b) (hdec : body.Pairwise (· > ·))
    (hi : ∀ y ∈ unread, y < u) (hn : (unread ++ body).Nodup) :
    output unread ((high ++ body) ++ [b]) =
      high ++ (descendingOutput unread body ++ [b]) := by
  cases unread with
  | nil => simp [output,descendingOutput,AdjacentPeakMachine.decreasingSort,List.append_assoc]
  | cons x unread =>
    have hxu := hi x (by simp)
    have hxb := hxu.trans hu
    obtain ⟨p,s,hp,he,hgt,hs⟩ := descendingPush_split x body
    have hxnd := (List.Sublist.cons_cons x (List.sublist_append_right unread body)).nodup hn
    have hdp := hdec.sublist (he ▸ List.sublist_append_left p s)
    have hdn := descendingPush_pairwise hdec hxnd he hs
    have huc : u ∈ p := by
      obtain ⟨tail,ht⟩ := List.head?_eq_some_iff.mp hshape
      have htake : p = (u :: tail).takeWhile (fun y => decide (x < y)) := by
        rw [← ht]
        simpa only [descendingPush_eq] using (congrArg Prod.fst hp).symm
      rw [htake]
      simp [hxu]
    have hall : ∀ y ∈ high ++ p, x < y := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hxb.trans (hh y hy)
      · exact hgt y hy
    have hbp : b ∉ high ++ p := by
      intro hy
      rcases List.mem_append.mp hy with hy | hy
      · exact lt_irrefl b (hh b hy)
      · exact lt_irrefl b (hlo b (he ▸ List.mem_append_left _ hy))
    have hpdec : (high ++ p).Pairwise (· > ·) := by
      apply List.pairwise_append.mpr
      exact ⟨hhs,hdp,fun y hy z hz => (hlo z (he ▸ List.mem_append_left _ hz)).trans (hh y hy)⟩
    have hsle : ∀ y ∈ s, y ≤ x := fun y hy => ((List.pairwise_cons.mp hdn).1 y hy).le
    have hxpush : push x ((high ++ body) ++ [b]) = (high ++ p,(x :: s) ++ [b]) := by
      rw [he, ← List.append_assoc high p s]
      exact low_push_of_split hxb hpdec hall hbp hsle (fun _ _ =>
        ⟨u,List.mem_append_right _ huc,hu⟩)
    have hlo' : ∀ y ∈ x :: s, y < b := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hxb
      · exact hlo y (he ▸ List.mem_append_right _ hy)
    have hnout : (descendingOutput (x :: unread) body).Nodup :=
      (decreasingSort_perm (x :: unread) body).nodup_iff.mpr hn
    rw [descendingOutput_cons,hp] at hnout
    have hnnext := (decreasingSort_perm unread (x :: s)).nodup_iff.mp (List.nodup_append.mp hnout).2.1
    simp only [output,hxpush,descendingOutput_cons,hp]
    simp only [
      low_only_output unread (x :: s) b (fun y hy => (hi y (List.mem_cons_of_mem _ hy)).trans hu)
        hlo' hdn hnnext, List.append_assoc]

/-- Every permutation with the registered block shape has an accepting run. -/
private theorem block_shape_accepted (b : ℕ) (word : List ℕ)
    (hn : (b :: word).Nodup) (h : BlockShape b word) :
    Avoids231 (output word [b]) := by
  rcases h with ⟨hinc,hhigh⟩ | ⟨high,before,u,inner,after,rfl,hu,hbefore,hafter,hhi,
    hii,hh,hi,hsep,hcore⟩
  · have hdec := (List.pairwise_reverse (R := (· > ·))).mpr hinc
    have hs : snapshot word [b] = ([], word.reverse ++ [b]) := by
      simpa using snapshot_push_block (b := b) (body := []) (by simpa using hdec)
    rw [snapshot_nil_output,hs]
    simpa only [List.nil_append] using avoids231_of_descending_prefix word.reverse b hdec
  · let low := before ++ [u]
    have hcore' : Avoids213 (low ++ after) := hcore
    have hsub : (low ++ after).Sublist (high ++ (low ++ (inner ++ after))) :=
      ((List.Sublist.refl low).append (List.sublist_append_right inner after)).trans
        (List.sublist_append_right high _)
    have hnlow : (low ++ after).Nodup := hsub.nodup (List.nodup_cons.mp hn).2
    have hnpre := (List.nodup_append.mp hnlow).1
    have hnBefore := (List.nodup_append.mp (show (before ++ [u]).Nodup from hnpre)).1
    have hlinc : low.Pairwise (· < ·) := prefix_increases_before_max hcore hbefore hnBefore
    have hlow : ∀ y ∈ low, y < b := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (hbefore y hy).trans hu
      · have he : y = u := by simpa using hy
        exact he ▸ hu
    have hs := initial_high_then_increasing_low hh hhi hlow hlinc (show low ≠ [] by simp [low])
    have hd : low.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hlinc
    have hinnerRev : inner.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hii
    have hall : (inner.reverse ++ low.reverse).Pairwise (· > ·) :=
      List.pairwise_append.mpr ⟨hinnerRev,hd,fun y hy z hz =>
        (hlow z (by simpa using hz)).trans (hi y (by simpa using hy))⟩
    have hs' := snapshot_push_block (b := b) hall
    have hhead : low.reverse.head? = some u := by simp [low,List.reverse_append]
    have hbounds : ∀ y ∈ low.reverse, y < b := by simpa using hlow
    have hhighBounds : ∀ y ∈ inner.reverse, b < y := by simpa using hi
    have hnlast : (after ++ low.reverse).Nodup := by
      have hperm : (after ++ low.reverse).Perm (low ++ after) :=
        ((List.perm_reverse.mp (List.Perm.refl _)).append_left after).trans List.perm_append_comm
      exact hperm.nodup_iff.mpr hnlow
    have hflush := second_high_then_low hhead hu hhighBounds hinnerRev hbounds hd hafter hnlast
    have hlowOutput :=
      descendingOutput_increasing_prefix (post := after) (body := []) (by simpa using hd)
    simp only [List.append_nil] at hlowOutput
    have hweak := (decreasingSort_pairwise_iff hnlow).mpr hcore'
    have hdistinct := (decreasingSort_perm (low ++ after) []).nodup_iff.mpr
      (by simpa using hnlow)
    have hstrict : (descendingOutput (low ++ after) []).Pairwise (· > ·) := by
      apply List.pairwise_iff_forall_sublist.mpr
      intro x y hxy
      have hle := List.pairwise_iff_forall_sublist.mp hweak hxy
      have hne := List.pairwise_iff_forall_sublist.mp
        (List.nodup_iff_pairwise_ne.mp hdistinct) hxy
      omega
    have hlowDec : (descendingOutput after low.reverse).Pairwise (· > ·) :=
      hlowOutput ▸ hstrict
    have hloBelow : ∀ y ∈ descendingOutput after low.reverse, y < b := by
      intro y hy
      rcases List.mem_append.mp ((decreasingSort_perm _ _).mem_iff.mp hy) with hy | hy
      · exact (hafter y hy).trans hu
      · exact hbounds y hy
    have hfr :
        (high.reverse ++ (inner.reverse ++ descendingOutput after low.reverse)).Pairwise
          (· > ·) := by
      refine List.pairwise_append.mpr ⟨List.pairwise_reverse.mpr hhi,?_,?_⟩
      · exact List.pairwise_append.mpr ⟨hinnerRev,hlowDec,fun y hy z hz =>
          (hloBelow z hz).trans (hhighBounds y hy)⟩
      · intro y hy z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hsep y (by simpa using hy) z (by simpa using hz)
        · exact (hloBelow z hz).trans (hh y (by simpa using hy))
    change Avoids231 (output (high ++ (low ++ (inner ++ after))) [b])
    rw [← List.append_assoc high low]
    have hresult : output ((high ++ low) ++ (inner ++ after)) [b] =
        (high.reverse ++ (inner.reverse ++ descendingOutput after low.reverse)) ++ [b] := by
      rw [output_append,hs]
      change high.reverse ++ output (inner ++ after) (low.reverse ++ [b]) = _
      rw [output_append,hs']
      change high.reverse ++ ([] ++ output after ((inner.reverse ++ low.reverse) ++ [b])) = _
      rw [List.nil_append,hflush]
      simp only [List.append_assoc]
    rw [hresult]
    exact avoids231_of_descending_prefix _ _ hfr

theorem block_shape_iff (b : ℕ) (word : List ℕ) (hn : (b :: word).Nodup) :
    Avoids231 (output word [b]) ↔ BlockShape b word :=
  ⟨accepted_block_shape b word hn,block_shape_accepted b word hn⟩

end D5.S3.Combinatorics.VincularStack.ZhaoAscentEnumeration
