/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueLiteralProbe
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueLiteralProbe
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compare a signed unary literal with a saved variable and polarity. Only matched unary bits move to scratch; the probe restores the variable, preserves the clause counter and charges time to the consumed field. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueGraph
import D5.S0.Computability.BinaryMachine.StackCompile
import D5.S0.Computability.BinaryMachine.StackParse
import Mathlib.Tactic.DeriveFintype

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueLiteralProbe
open Complexity StackProgram
open StackMachine (Registers set branch)
set_option autoImplicit false

abbrev unary (n : ℕ) : Word := List.replicate n true
def bank (w : Word) (v c h : ℕ) : Registers 3 := ![w,unary v,unary c,unary h]

@[simp] theorem at0 (w : Word) (v c h : ℕ) : bank w v c h 0 = w := rfl
@[simp] theorem at1 (w : Word) (v c h : ℕ) : bank w v c h 1 = unary v := rfl
@[simp] theorem at2 (w : Word) (v c h : ℕ) : bank w v c h 2 = unary c := rfl
@[simp] theorem at3 (w : Word) (v c h : ℕ) : bank w v c h 3 = unary h := rfl
@[simp] theorem put0 (w x : Word) (v c h : ℕ) : set (bank w v c h) 0 x = bank x v c h := by
  funext j; fin_cases j <;> rfl
@[simp] theorem put1 (w : Word) (v c h n : ℕ) : set (bank w v c h) 1 (unary n) = bank w n c h := by
  funext j; fin_cases j <;> rfl
@[simp] theorem put2 (w : Word) (v c h n : ℕ) : set (bank w v c h) 2 (unary n) = bank w v n h := by
  funext j; fin_cases j <;> rfl
@[simp] theorem put3 (w : Word) (v c h n : ℕ) : set (bank w v c h) 3 (unary n) = bank w v c n := by
  funext j; fin_cases j <;> rfl

inductive Label where
  | sign | field (fit : Bool) | tick (fit : Bool) | save (fit : Bool)
  | excess | ended (fit : Bool) | restore (hit : Bool) | putBack (hit : Bool) | done (hit : Bool)
  deriving DecidableEq, Fintype

def probe (p : Bool) : Program 3 Label where
  start := .sign
  code
    | .sign => .pop 0 (.done false) (.field (!p)) (.field p)
    | .field fit => .pop 0 (.done false) (.ended fit) (.tick fit)
    | .tick fit => .pop 1 .excess (.save fit) (.save fit)
    | .save fit => .push 3 true (.field fit)
    | .excess => .pop 0 (.done false) (.restore false) .excess
    | .ended fit => .peek 1 (.restore fit) (.restore false) (.restore false)
    | .restore hit => .pop 3 (.done hit) (.putBack hit) (.putBack hit)
    | .putBack hit => .push 1 true (.restore hit)
    | .done hit => .halt hit

private theorem restoring (p hit : Bool) (w : Word) (v c h : ℕ) :
    Exec (probe p) (.restore hit) (bank w v c h) (2*h+2) (hit,bank w (v+h) c 0) := by
  induction h generalizing v with
  | zero =>
    apply Exec.next (q':=.done hit) (r':=bank w v c 0)
    · change Sum.inr (_,set _ 3 (unary 0)) = _
      rw [put3]; rfl
    · exact .halt rfl
  | succ h ih =>
    have pop : step (probe p) (.restore hit) (bank w v c (h+1)) =
        .inr (.putBack hit,bank w v c h) := congrArg (fun r => Sum.inr (_,r)) (put3 w v c (h+1) h)
    have push : step (probe p) (.putBack hit) (bank w v c h) =
        .inr (.restore hit,bank w (v+1) c h) := congrArg (fun r => Sum.inr (_,r)) (put1 w v c h (v+1))
    simpa only [Nat.succ_add,Nat.add_succ,Nat.mul_succ,Nat.add_assoc] using
      Exec.next pop (.next push (ih (v+1)))

private theorem excess_run (p : Bool) (tail : Word) (c h n : ℕ) :
    Exec (probe p) .excess (bank (SAT.writeNat n ++ tail) 0 c h) (2*h+3+n)
      (false,bank tail h c 0) := by
  induction n with
  | zero =>
    have st : step (probe p) .excess (bank (SAT.writeNat 0 ++ tail) 0 c h) =
        .inr (.restore false,bank tail 0 c h) := by simp [StackProgram.step,probe,SAT.writeNat,branch]
    exact .next st (by simpa using restoring p false tail 0 c h)
  | succ n ih =>
    exact .next (congrArg (fun r => Sum.inr (_,r)) (put0 _ (SAT.writeNat n ++ tail) 0 c h)) ih

private theorem reading (p fit : Bool) (tail : Word) (c n v h : ℕ) : ∃ t,
    t ≤ 5*n+2*h+4 ∧ Exec (probe p) (.field fit) (bank (SAT.writeNat n ++ tail) v c h) t
      (fit && decide (v=n),bank tail (v+h) c 0) := by
  induction n generalizing v h with
  | zero =>
    have st : step (probe p) (.field fit) (bank (SAT.writeNat 0 ++ tail) v c h) =
        .inr (.ended fit,bank tail v c h) := by simp [StackProgram.step,probe,SAT.writeNat,branch]
    refine ⟨2*h+4,by omega,.next st ?_⟩
    cases v with
    | zero => simpa using Exec.next (p:=probe p) (q:=.ended fit) (r:=bank tail 0 c h) rfl (restoring p fit tail 0 c h)
    | succ v => simpa using Exec.next (p:=probe p) (q:=.ended fit) (r:=bank tail (v+1) c h) rfl (restoring p false tail (v+1) c h)
  | succ n ih =>
    let rest := SAT.writeNat n ++ tail
    have first (v) : step (probe p) (.field fit) (bank (SAT.writeNat (n+1) ++ tail) v c h) =
        .inr (.tick fit,bank rest v c h) := congrArg (fun r => Sum.inr (_,r)) (put0 _ rest v c h)
    cases v with
    | zero =>
      have move : step (probe p) (.tick fit) (bank rest 0 c h) = .inr (.excess,bank rest 0 c h) :=
        congrArg (fun r => Sum.inr (_,r)) (put1 rest 0 c h 0)
      refine ⟨2*h+3+n+1+1,by omega,?_⟩
      simpa using Exec.next (first 0) (.next move (excess_run p tail c h n))
    | succ v =>
      have move : step (probe p) (.tick fit) (bank rest (v+1) c h) = .inr (.save fit,bank rest v c h) :=
        congrArg (fun r => Sum.inr (_,r)) (put1 rest (v+1) c h v)
      have save : step (probe p) (.save fit) (bank rest v c h) = .inr (.field fit,bank rest v c (h+1)) :=
        congrArg (fun r => Sum.inr (_,r)) (put3 rest v c h (h+1))
      obtain ⟨t,le,run⟩ := ih v (h+1)
      refine ⟨t+3,by omega,?_⟩
      simpa only [Nat.succ_add,Nat.add_succ,Nat.succ.injEq] using
        Exec.next (first (v+1)) (.next move (.next save run))

theorem literal_run (p : Bool) (v c : ℕ) (l : SAT.Literal) (tail : Word) : ∃ t,
    t ≤ 5*l.var+5 ∧ Exec (probe p) (probe p).start (bank (SAT.encodeLiteral l ++ tail) v c 0) t
      (decide (l = ⟨v,p⟩),bank tail v c 0) := by
  rcases l with ⟨n,b⟩
  obtain ⟨t,le,run⟩ := reading p (b == p) tail c n v 0
  refine ⟨t+1,by dsimp; omega,?_⟩
  have sign : step (probe p) .sign (bank (SAT.encodeLiteral ⟨n,b⟩ ++ tail) v c 0) =
      .inr (.field (b == p),bank (SAT.writeNat n ++ tail) v c 0) := by
    cases b <;> cases p <;> exact congrArg (fun r => Sum.inr (_,r)) (put0 _ _ v c 0)
  have eq : decide ((⟨n,b⟩ : SAT.Literal)=⟨v,p⟩) = ((b == p) && decide (v=n)) := by
    cases b <;> cases p <;> by_cases e : n=v <;> simp_all [eq_comm]
  rw [eq]
  exact Exec.next sign run

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueLiteralProbe
