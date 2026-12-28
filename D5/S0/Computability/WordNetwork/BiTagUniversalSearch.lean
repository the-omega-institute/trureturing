/- GID: D5/S0/Computability/WordNetwork/BiTagUniversalSearch
   generality: G
   mirror-B: none(waiver:unbounded-symbolic-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.PartrecCode]
   utility: none
   digest: A bounded evaluator expressed as syntax yields a fixed interpreter by executable increasing search. -/

import D5.S0.Computability.WordNetwork.BiTagUniversalSource
import Lean.Elab.Tactic.Omega

namespace D5.S0.Computability.WordNetwork.BiTagUniversalSearch

open Turing.ToPartrec

private def attempt (k e : Nat) : Option Nat :=
  Nat.Partrec.Code.evaln k (Nat.Partrec.Code.ofNatCode e) 0

/-- A probe receives the fuel and query. It either stops with a result or
returns the next fuel and the original query to the fixed search. -/
def ProbeSpec (probe : Code) : Prop :=
  ∀ k e, probe.eval [k, e] =
    Part.some (match attempt k e with
      | none => [1, k + 1, e]
      | some y => [0, y])

/-- Construct interpreter syntax directly from bounded-probe syntax. -/
def fromProbe (probe : Code) : Code :=
  .comp (.fix probe) (.cons Code.zero Code.head)

private def loop (probe : Code) (v : List Nat) : Part (List Nat ⊕ List Nat) :=
  (probe.eval v).map fun w => if w.headI = 0 then .inl w.tail else .inr w.tail

private theorem loop_spec {probe : Code} (spec : ProbeSpec probe) (k e : Nat) :
    loop probe [k, e] = Part.some (match attempt k e with
      | none => .inr [k + 1, e]
      | some y => .inl [y]) := by
  rw [loop, spec]
  cases attempt k e <;> rfl

private theorem eval_mem_of_attempt {k e y : Nat} (seen : attempt k e = some y) :
    y ∈ (Nat.Partrec.Code.ofNatCode e).eval 0 :=
  Nat.Partrec.Code.evaln_complete.mpr ⟨k, seen⟩

private theorem search_sound {probe : Code} (spec : ProbeSpec probe) (k e : Nat)
    (out : List Nat) (result : out ∈ PFun.fix (loop probe) [k, e]) :
    ∃ y, out = [y] ∧ y ∈ (Nat.Partrec.Code.ofNatCode e).eval 0 := by
  let valid (v : List Nat) := ∀ k e, v = [k, e] →
    ∃ y, out = [y] ∧ y ∈ (Nat.Partrec.Code.ofNatCode e).eval 0
  have invariant : valid [k, e] := by
    apply PFun.fixInduction (C := valid) result
    intro v reaches ih k e args
    subst v
    cases observed : attempt k e with
    | none =>
      have cont : Sum.inr [k + 1, e] ∈ loop probe [k, e] := by
        rw [loop_spec spec, observed]
        exact Part.mem_some _
      exact ih [k + 1, e] cont (k + 1) e rfl
    | some y =>
      have stop : Sum.inl [y] ∈ loop probe [k, e] := by
        rw [loop_spec spec, observed]
        exact Part.mem_some _
      have output : [y] ∈ PFun.fix (loop probe) [k, e] :=
        PFun.mem_fix_iff.mpr (Or.inl stop)
      exact ⟨y, Part.mem_unique reaches output, eval_mem_of_attempt observed⟩
  exact invariant k e rfl

private theorem search_complete {probe : Code} (spec : ProbeSpec probe) (e y : Nat)
    (distance k : Nat) (seen : attempt (k + distance) e = some y) :
    [y] ∈ PFun.fix (loop probe) [k, e] := by
  induction distance generalizing k with
  | zero =>
    have exactFuel : attempt k e = some y := by simpa only [Nat.add_zero] using seen
    apply PFun.mem_fix_iff.mpr
    left
    rw [loop_spec spec, exactFuel]
    exact Part.mem_some _
  | succ distance ih =>
    cases observed : attempt k e with
    | some z =>
      have equal : z = y :=
        Part.mem_unique (eval_mem_of_attempt observed) (eval_mem_of_attempt seen)
      subst z
      apply PFun.mem_fix_iff.mpr
      left
      rw [loop_spec spec, observed]
      exact Part.mem_some _
    | none =>
      have cont : Sum.inr [k + 1, e] ∈ loop probe [k, e] := by
        rw [loop_spec spec, observed]
        exact Part.mem_some _
      have offset : k + (distance + 1) = (k + 1) + distance := by omega
      rw [offset] at seen
      exact PFun.mem_fix_iff.mpr (Or.inr ⟨[k + 1, e], cont, ih (k + 1) seen⟩)

/-- This proof needs the bounded body as executable code data. The search
itself introduces no choice of a program or fuel bound. -/
theorem from_probe_universal {probe : Code} (spec : ProbeSpec probe) :
    BiTagUniversalSource.Universal (fromProbe probe) := by
  intro e
  have start : (fromProbe probe).eval [e] = PFun.fix (loop probe) [0, e] := by
    have initial : (Code.cons Code.zero Code.head).eval [e] = Part.some [0, e] := by
      calc
        _ = (Code.zero.eval [e]).bind (fun n =>
            (Code.head.eval [e]).bind (fun ns => Part.some (n.headI :: ns))) :=
          congrFun (Code.cons_eval Code.zero Code.head) [e]
        _ = Part.some [0, e] := by
          simp only [Code.zero_eval, Code.head_eval, Part.pure_eq_some,
            Part.bind_some, List.headI_cons]
    calc
      _ = ((Code.cons Code.zero Code.head).eval [e]).bind (Code.fix probe).eval :=
        congrFun (Code.comp_eval (Code.fix probe) (Code.cons Code.zero Code.head)) [e]
      _ = (Code.fix probe).eval [0, e] :=
        (congrArg (fun p : Part (List Nat) =>
          p.bind (fun v : List Nat => (Code.fix probe).eval v)) initial).trans
          (Part.bind_some [0, e] (fun v : List Nat => (Code.fix probe).eval v))
      _ = PFun.fix (loop probe) [0, e] := congrFun (Code.fix_eval probe) [0, e]
  rw [start]
  apply Part.ext
  intro out
  simp only [Part.map_eq_map, Part.mem_map_iff]
  constructor
  · intro done
    obtain ⟨y, outValue, reaches⟩ := search_sound spec 0 e out done
    exact ⟨y, reaches, outValue.symm⟩
  · rintro ⟨y, reaches, rfl⟩
    obtain ⟨fuel, observed⟩ := Nat.Partrec.Code.evaln_complete.mp reaches
    exact search_complete spec e y fuel 0 (by simpa [attempt] using observed)

end D5.S0.Computability.WordNetwork.BiTagUniversalSearch
