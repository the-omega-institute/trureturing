/- GID: D5/S0/Rewriting/TypedSKWordProgress
   generality: I
   mirror-B: D5/B/S0/Rewriting/TypedSKWordProgress
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual typed SK word program reaches the next synchronized frame by positive local steps. -/

import D5.S0.Rewriting.TypedSKSharedPass
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Rewriting.TypedSKWordProgress

open Complexity (Tape Symbol Move Machine)
open Complexity.StackCompiler
open Complexity.StackSimulation
open Complexity.StackEncoding (homeTape)
open D5.S0.Computability.WordNetwork (Config Advances encodeConfig tick_encode)
open TypedSK (Ty Term)
open TypedSK.Normalization (step?)
open TypedSKSharedLoop (machine original compact certificate network load)
open TypedSKSharedRoot (Position tick follow)
open TypedSKSharedPass (Round frame pass_run)
open TypedSKCodec (encodeInput)

private abbrev Raw := Fin (original.states + 1)

private def label (c : Control machine) : Raw := (controlEncoding machine).encode c

private def physical (q : Raw) (t : Tape) : Config :=
  encodeConfig compact (by decide) ⟨certificate.image q, t⟩

private theorem append {n m : Nat} {a b c : Config}
    (first : Advances network n a b) (rest : Advances network m b c) :
    Advances network (n + m) a c := by
  induction first with
  | zero => simpa only [Nat.zero_add] using rest
  | @more n a a' b h _ ih =>
    rw [Nat.succ_add]
    exact .more h (ih rest)

private def Reaches (a : Raw) (t : Tape) (b : Raw) (u : Tape) : Prop :=
  certificate.live b ∧ ∃ n, 0 < n ∧ Advances network n (physical a t) (physical b u)

private theorem thenReach {a b c : Raw} {t u v : Tape}
    (first : Reaches a t b u) (next : Reaches b u c v) : Reaches a t c v := by
  obtain ⟨_, n, hn, left⟩ := first
  obtain ⟨live, m, _, right⟩ := next
  exact ⟨live, n + m, by omega, append left right⟩

private theorem move (q q' : Raw) (t : Tape) (w : Symbol) (d : Move)
    (live : certificate.live q) (code : original.code q t.read = .step w d q') :
    Reaches q t q' ((t.write w).move d) := by
  refine ⟨certificate.closed q live t.read w d q' code, 1, by decide, .more ?_ (.zero _)⟩
  have h := certificate.agrees q live t.read
  change compact.code (certificate.image q) t.read = _ at h
  rw [code] at h
  have op : compact.code (certificate.image q) t.read = .step w d (certificate.image q') := h
  have sourceStep : Complexity.step compact ⟨certificate.image q, t⟩ =
      .inr ⟨certificate.image q', (t.write w).move d⟩ := by
    simp only [Complexity.step, op]
  have encoded := tick_encode compact (by decide) ⟨certificate.image q, t⟩
  rw [sourceStep] at encoded
  exact encoded

private theorem stay (q q' : Raw) (t : Tape) (live : certificate.live q)
    (head : t.read ≠ .blank) (code : original.code q t.read = .step t.read .stay q') :
    Reaches q t q' t := by
  have hw := write_read_of_nonempty t (right_nonempty_of_read_ne_blank t head)
  simpa only [Tape.move, hw] using move q q' t t.read .stay live code

/-- A macro's successful halt becomes the exact transition to its caller.
The input and output tapes here are the represented lists of the real run. -/
private theorem redirect (P : Machine) (rename : Fin (P.states + 1) → Raw)
    (next : Raw) (code : ∀ q a, original.code (rename q) a =
      continueInstruction rename next a (P.code q a))
    (fuel : Nat) (c : Complexity.Config P) (result : Tape)
    (ran : Complexity.run P fuel c = some (true, result))
    (nonblank : result.read ≠ .blank) (live : certificate.live (rename c.state)) :
    Reaches (rename c.state) c.tape next result := by
  induction fuel generalizing c with
  | zero => simp [Complexity.run] at ran
  | succ n ih =>
    cases hc : P.code c.state c.tape.read with
    | halt b =>
      have eq : (b, c.tape) = (true, result) := by
        simpa only [Complexity.run, hc, Option.some.injEq] using ran
      have tapeEq : c.tape = result := congrArg Prod.snd eq
      rw [← tapeEq] at nonblank ⊢
      have hb : b = true := congrArg Prod.fst eq
      apply stay _ next c.tape live nonblank
      rw [code, hc, hb] <;> rfl
    | step w d q' =>
      have ht : original.code (rename c.state) c.tape.read = .step w d (rename q') := by
        rw [code, hc] <;> rfl
      have first := move _ _ c.tape w d live ht
      have rest := ih ⟨q', (c.tape.write w).move d⟩
        (by simpa only [Complexity.run, hc] using ran) first.1
      exact thenReach first rest

private theorem macroPath (P : Machine) (rename : Fin (P.states + 1) → Raw)
    (next : Raw) (code : ∀ q a, original.code (rename q) a =
      continueInstruction rename next a (P.code q a))
    (fuel : Nat) (phase : Fin (P.states + 1)) (input output actual : Tape)
    (ran : Complexity.run P fuel ⟨phase, input⟩ = some (true, output))
    (equivalent : input.Equivalent actual) (nonblank : output.read ≠ .blank)
    (live : certificate.live (rename phase)) :
    ∃ t, output.Equivalent t ∧ Reaches (rename phase) actual next t := by
  obtain ⟨t, ranActual, same⟩ :=
    Complexity.run_some_of_equivalent P fuel phase input actual equivalent true output ran
  have head : t.read ≠ .blank := by rwa [← same.read]
  exact ⟨t, same, redirect P rename next code fuel ⟨phase, actual⟩ t ranActual head live⟩

private theorem pushPath (q next : Fin 305) (r : Complexity.StackMachine.Registers 4)
    (k : Fin 5) (b : Bool) (hc : machine.code q = .push k b next)
    (actual : Tape) (eq : (homeTape r).Equivalent actual)
    (live : certificate.live (label (.main q))) :
    ∃ t, (homeTape (Complexity.StackMachine.set r k (b :: r k))).Equivalent t ∧
      Reaches (label (.main q)) actual (label (.main next)) t := by
  let before := Complexity.StackEncoding.before r k
  let right := Complexity.StackEncoding.suffix r k
  have hb : before.length ≤ machine.stacks := by
    rw [Complexity.StackEncoding.before_length]
    exact Nat.le_of_lt_succ k.isLt
  have start := stay (label (.main q)) (label (.push next b (pushStart machine k b)))
    actual live (by rw [← eq.read]; simp) (main_code_push machine q next k b hc actual.read)
  have h := push_register_run_general machine.stacks before hb b right
    (Complexity.StackEncoding.suffix_nonblank r k) (Complexity.StackEncoding.suffix_ne_nil r k)
  have ran : Complexity.run (pushMachine machine.stacks b)
      (2 * ((stackPrefix before).length + 1 + right.length) + 6)
      ⟨pushStart machine k b, regionTape before right⟩ =
      some (true, regionTape before (.bit b :: right)) := by
    have same : before.length = k.val := Complexity.StackEncoding.before_length r k
    simpa only [pushStart, same, regionTape] using h
  obtain ⟨t, same, nextPath⟩ := macroPath (pushMachine machine.stacks b)
    (fun p => label (.push next b p)) (label (.main next)) (push_code machine next b)
    _ _ _ _ actual ran (by rw [← homeTape_region r k]; exact eq) (by simp) start.1
  refine ⟨t, ?_, thenReach start nextPath⟩
  rw [homeTape_set_region]
  simpa only [before, right, List.map_cons, List.cons_append, Complexity.StackEncoding.suffix]
    using same

private theorem seekPath (q e z o : Fin 305) (r : Complexity.StackMachine.Registers 4)
    (k : Fin 5) (hc : machine.code q = .peek k e z o ∨ machine.code q = .pop k e z o)
    (actual : Tape) (eq : (homeTape r).Equivalent actual)
    (live : certificate.live (label (.main q))) :
    ∃ t, (seekedTape (Complexity.StackEncoding.before r k)
      (Complexity.StackEncoding.suffix r k)).Equivalent t ∧
      Reaches (label (.main q)) actual (label (.inspect q)) t := by
  let before := Complexity.StackEncoding.before r k
  let right := Complexity.StackEncoding.suffix r k
  let phase : Fin (machine.stacks + 2) := ⟨k.val + 1, by change k.val + 1 < 6; have := k.isLt; omega⟩
  have hc' : original.code (label (.main q)) actual.read =
      .step actual.read .stay (label (.seek q phase)) := by
    have h := main_code machine q actual.read
    rcases hc with hp | hp <;> rw [hp] at h <;> exact h
  have start := stay _ _ actual live (by rw [← eq.read]; simp) hc'
  have same : before.length = k.val := Complexity.StackEncoding.before_length r k
  have hbound : before.length + 1 < machine.stacks + 1 + 1 := by
    rw [same]
    change k.val + 1 < 6
    have := k.isLt
    omega
  have ran : Complexity.run (seekMachine machine.stacks) ((stackPrefix before).length + 2)
      ⟨phase, regionTape before right⟩ = some (true, seekedTape before right) := by
    simpa only [phase, regionTape, seekedTape, same] using
      seek_run machine.stacks before hbound [.blank] right
  have head : (seekedTape before right).read ≠ .blank := by
    change right.headD .blank ≠ .blank
    cases hs : right with
    | nil => exact False.elim (Complexity.StackEncoding.suffix_ne_nil r k hs)
    | cons a rest =>
      apply Complexity.StackEncoding.suffix_nonblank r k a
      change a ∈ right
      rw [hs]
      simp
  obtain ⟨t, ht, tail⟩ := macroPath (seekMachine machine.stacks)
    (fun p => label (.seek q p)) (label (.inspect q)) (seek_code machine q)
    _ _ _ _ actual ran (by rw [← homeTape_region r k]; exact eq) head start.1
  exact ⟨t, ht, thenReach start tail⟩

private theorem rewindPath (q next : Fin 305) (before : List (List Bool))
    (head : Symbol) (right : List Symbol) (hh : head ≠ .blank) (actual : Tape)
    (eq : (seekedTape before (head :: right)).Equivalent actual)
    (live : certificate.live (label (.inspect q)))
    (code : original.code (label (.inspect q)) actual.read =
      .step actual.read .stay (label (.rewind next 0))) :
    ∃ t, (regionTape before (head :: right)).Equivalent t ∧
      Reaches (label (.inspect q)) actual (label (.main next)) t := by
  have first := stay _ _ actual live (by rw [← eq.read]; exact hh) code
  obtain ⟨t, same, second⟩ := macroPath rewindMachine
    (fun p => label (.rewind next p)) (label (.main next)) (rewind_code machine next)
    _ 0 _ _ actual (rewind_register_run before head right hh) eq
    (by change (regionTape before (head :: right)).read ≠ .blank; simp) first.1
  exact ⟨t, same, thenReach first second⟩

private theorem deletePath (q next : Fin 305) (before : List (List Bool))
    (bit : Bool) (right : List Symbol) (hr : ∀ a ∈ right, a ≠ .blank) (actual : Tape)
    (eq : (seekedTape before (.bit bit :: right)).Equivalent actual)
    (live : certificate.live (label (.inspect q)))
    (code : original.code (label (.inspect q)) actual.read =
      .step actual.read .stay (label (.delete next deleteRewindMachine.start))) :
    ∃ t, (regionTape before right).Equivalent t ∧
      Reaches (label (.inspect q)) actual (label (.main next)) t := by
  have head : actual.read ≠ .blank := by
    rw [← eq.read]
    change Symbol.bit bit ≠ .blank
    cases bit <;> decide
  have first := stay _ _ actual live head code
  obtain ⟨t, ran, same⟩ := pop_register_of_equivalent before bit right hr actual eq
  have second := redirect deleteRewindMachine (fun p => label (.delete next p))
    (label (.main next)) (delete_code machine next) _
    ⟨deleteRewindMachine.start, actual⟩ t ran
    (by rw [same.read]; change (regionTape before right).read ≠ .blank; simp) first.1
  exact ⟨t, same.symm, thenReach first second⟩

open Complexity.StackMachine (Registers set branch)

private theorem peekPath (q e z o : Fin 305) (r : Registers 4) (k : Fin 5)
    (hc : machine.code q = .peek k e z o) (actual : Tape)
    (eq : (homeTape r).Equivalent actual) (live : certificate.live (label (.main q))) :
    ∃ t, (homeTape r).Equivalent t ∧
      Reaches (label (.main q)) actual (label (.main (branch (r k) e z o))) t := by
  obtain ⟨t, near, path⟩ := seekPath q e z o r k (Or.inl hc) actual eq live
  obtain ⟨a, rest, hs⟩ : ∃ a rest, Complexity.StackEncoding.suffix r k = a :: rest := by
    cases h : Complexity.StackEncoding.suffix r k with
    | nil => exact False.elim (Complexity.StackEncoding.suffix_ne_nil r k h)
    | cons a rest => exact ⟨a, rest, rfl⟩
  rw [hs] at near
  have head : a ≠ .blank := Complexity.StackEncoding.suffix_nonblank r k a (by simp [hs])
  have one : t.read = a := near.read.symm
  have next : readBranch a e z o = branch (r k) e z o := by
    simpa [hs] using readBranch_suffix r k e z o
  have code : original.code (label (.inspect q)) a =
      .step a .stay (label (.rewind (readBranch a e z o) 0)) :=
    inspect_code_peek machine q e z o k hc a head
  obtain ⟨u, same, tail⟩ := rewindPath q (branch (r k) e z o)
    (Complexity.StackEncoding.before r k) a rest head t near path.1
    (by rw [one, ← next]; exact code)
  exact ⟨u, by rwa [homeTape_region r k, hs], thenReach path tail⟩

private theorem popPath (q e z o : Fin 305) (r : Registers 4) (k : Fin 5)
    (hc : machine.code q = .pop k e z o) (actual : Tape)
    (eq : (homeTape r).Equivalent actual) (live : certificate.live (label (.main q))) :
    ∃ t, (homeTape (set r k (r k).tail)).Equivalent t ∧
      Reaches (label (.main q)) actual (label (.main (branch (r k) e z o))) t := by
  obtain ⟨t, near, path⟩ := seekPath q e z o r k (Or.inr hc) actual eq live
  cases hr : r k with
  | nil =>
    obtain ⟨rest, htail⟩ := Complexity.StackEncoding.tail_eq_cons r k
    have hs : Complexity.StackEncoding.suffix r k = .sep :: rest := by
      simp [Complexity.StackEncoding.suffix, hr, htail]
    rw [hs] at near
    have one : t.read = .sep := near.read.symm
    have code : original.code (label (.inspect q)) t.read =
        .step t.read .stay (label (.rewind e 0)) := by
      rw [one]
      exact inspect_code_pop machine q e z o k hc .sep
    obtain ⟨u, same, tail⟩ := rewindPath q e
      (Complexity.StackEncoding.before r k) .sep rest (by decide) t near path.1 code
    have hset : set r k [] = r := by
      rw [← hr]
      exact set_current r k
    refine ⟨u, ?_, ?_⟩
    · change (homeTape (set r k [])).Equivalent u
      rwa [hset, homeTape_region r k, hs]
    · simpa only [hr, branch] using thenReach path tail
  | cons bit rest =>
    let right := rest.map Symbol.bit ++ Complexity.StackEncoding.tail r k
    have hs : Complexity.StackEncoding.suffix r k = .bit bit :: right := by
      simp only [Complexity.StackEncoding.suffix, hr, List.map_cons, List.cons_append, right]
    rw [hs] at near
    have one : t.read = .bit bit := near.read.symm
    have nonblank : ∀ a ∈ right, a ≠ .blank := by
      intro a ha
      apply Complexity.StackEncoding.suffix_nonblank r k a
      rw [hs]
      exact List.mem_cons_of_mem _ ha
    let next := if bit then o else z
    have code : original.code (label (.inspect q)) t.read =
        .step t.read .stay (label (.delete next deleteRewindMachine.start)) := by
      rw [one]
      exact inspect_code_pop machine q e z o k hc (.bit bit)
    obtain ⟨u, same, tail⟩ := deletePath q next (Complexity.StackEncoding.before r k)
      bit right nonblank t near path.1 code
    refine ⟨u, ?_, ?_⟩
    · change (homeTape (set r k rest)).Equivalent u
      rw [homeTape_set_region]
      exact same
    · cases bit <;> simpa [hr, branch, next] using
        thenReach path tail

private theorem action (p q : Position) (hs : tick p = some q) (t : Tape)
    (eq : (homeTape p.2).Equivalent t) (live : certificate.live (label (.main p.1))) :
    ∃ u, (homeTape q.2).Equivalent u ∧ Reaches (label (.main p.1)) t (label (.main q.1)) u := by
  unfold tick at hs
  cases hc : machine.code p.1 with
  | halt b => simp [hc] at hs
  | goto next =>
    simp only [hc, Option.some.injEq] at hs
    subst q
    have op := main_code machine p.1 t.read
    rw [hc] at op
    exact ⟨t, eq, stay _ _ t live (by rw [← eq.read]; simp) op⟩
  | push k bit next =>
    simp only [hc, Option.some.injEq] at hs
    subst q
    exact pushPath p.1 next p.2 k bit hc t eq live
  | pop k e z o =>
    simp only [hc, Option.some.injEq] at hs
    subst q
    exact popPath p.1 e z o p.2 k hc t eq live
  | peek k e z o =>
    simp only [hc, Option.some.injEq] at hs
    subst q
    exact peekPath p.1 e z o p.2 k hc t eq live

private theorem followPath {n : Nat} {p q : Position} (h : follow n p = some q)
    (t : Tape) (eq : (homeTape p.2).Equivalent t)
    (live : certificate.live (label (.main p.1))) :
    ∃ u m, (homeTape q.2).Equivalent u ∧ certificate.live (label (.main q.1)) ∧
      n ≤ m ∧ Advances network m (physical (label (.main p.1)) t) (physical (label (.main q.1)) u) := by
  induction n generalizing p t with
  | zero =>
    have same : p = q := Option.some.inj h
    subst q
    exact ⟨t, 0, eq, live, Nat.le_refl _, .zero _⟩
  | succ n ih =>
    cases hs : tick p with
    | none => simp [follow, hs] at h
    | some v =>
      rw [follow, hs] at h
      obtain ⟨a, ha, hva, left, pos, first⟩ := action p v hs t eq live
      obtain ⟨b, right, hb, hqb, enough, rest⟩ := ih h a ha hva
      exact ⟨b, left + right, hb, hqb, by omega, append first rest⟩

/-- A synchronized frame is represented on the real compact program's home
head. Outer blank storage can vary, but the complete logical registers agree. -/
def Synchronized (Γ : List Ty) (t : Term) (c : Config) : Prop :=
  ∃ tape : Tape, (homeTape (frame Γ t).2).Equivalent tape ∧ c = physical original.start tape

/-- The source uses the same original bytes as the initial word controller. -/
private theorem load_synchronized (Γ : List Ty) (t : Term) :
    Synchronized Γ t (load (encodeInput Γ t)) := by
  refine ⟨homeTape (frame Γ t).2, Complexity.Tape.Equivalent.refl _, ?_⟩
  unfold load physical TypedSKSharedLoop.source frame
  rw [certificate.startZero] <;> rfl

/-- Each selected reduction is matched by positive real ticks. These ticks
advance between synchronized states and never execute a halt or a fault. -/
private theorem step_synchronized (Γ : List Ty) (t u : Term) (selected : step? t = some u)
    (c : Config) (sync : Synchronized Γ t c) :
    ∃ n next, 0 < n ∧ Advances network n c next ∧ Synchronized Γ u next := by
  have h := (pass_run Γ t).1
  unfold Round at h
  rw [selected] at h
  obtain ⟨steps, positive, path, _⟩ := h
  obtain ⟨tape, eq, rfl⟩ := sync
  have makeStart : label (.main 0) = original.start := rfl
  have live : certificate.live (label (.main (frame Γ t).1)) := by
    change certificate.live (label (.main 0))
    rw [makeStart]
    exact certificate.startLive
  obtain ⟨out, n, observed, _, enough, reached⟩ := followPath path tape eq live
  have first : label (.main (frame Γ t).1) = original.start := makeStart
  have last : label (.main (frame Γ u).1) = original.start := makeStart
  have reached' : Advances network n (physical original.start tape) (physical original.start out) := by
    simpa only [first, last] using reached
  exact ⟨n, physical original.start out, by omega, reached', out, observed, rfl⟩

/-- This relation joins the original code at the loader and at every source
step. The quantified start of a round may contain stored outer blanks. -/
def Correct (Γ : List Ty) (t : Term) (loaded : Config) : Prop :=
  Synchronized Γ t loaded ∧
  ∀ (u : Term), step? t = some u → ∀ c, Synchronized Γ t c →
    ∃ n next, 0 < n ∧ Advances network n c next ∧ Synchronized Γ u next

/-- The fixed word table implements every selected contraction in a positive
finite number of physical ticks and returns to the exact successor frame. -/
theorem word_progress (Γ : List Ty) (t : Term) :
    Correct Γ t (load (encodeInput Γ t)) :=
  ⟨load_synchronized Γ t, step_synchronized Γ t⟩

end D5.S0.Rewriting.TypedSKWordProgress
