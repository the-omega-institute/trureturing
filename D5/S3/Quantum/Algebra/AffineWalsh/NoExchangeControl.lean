/- GID: D5/S3/Quantum/Algebra/AffineWalsh/NoExchangeControl
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/NoExchangeControl
   mirror-E: none(waiver:fixed-affine-boolean-terms)
   anchors: []
   utility: none
   digest: Exchange-free control terms use the same packed XOR and preserve the A1 and A2 obstructions. -/

import D5.S3.Quantum.Algebra.AffineWalsh.AffineTermShift
import D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality

namespace D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl

open FiniteAffine PackedWordXor HalfwordControl AxisTermLocality AffineTerm AffineTermShift

universe u
variable {Var : Type u}

/-- Membership in the fragment with composition and XOR but no axis-preserving half swap. -/
def withoutExchange : WordTerm Var → Prop
  | .variable _ => True
  | .constant _ => True
  | .comp left right => withoutExchange left ∧ withoutExchange right
  | .xor left right => withoutExchange left ∧ withoutExchange right
  | .swap _ => False

/-- Drop exchange nodes. This preserves semantics on the exchange-free fragment. -/
def ontoAffineTerm : WordTerm Var → Term Var
  | .variable name => .var name
  | .constant value => .literal value
  | .comp left right => .comp (ontoAffineTerm left) (ontoAffineTerm right)
  | .xor left right => .xor (ontoAffineTerm left) (ontoAffineTerm right)
  | .swap body => ontoAffineTerm body

private theorem xor_code (f g : Affine) :
    affineCode.symm (affineCode f ^^^ affineCode g) = wordXor f g := by
  apply affineCode.injective
  apply Fin.ext
  rw [affineCode.apply_symm_apply, Fin.xor_val_of_two_pow (w := 12), affineCode_wordXor]

theorem eval_ontoAffineTerm (t : WordTerm Var) (h : withoutExchange t) (input : Var → Affine) :
    (ontoAffineTerm t).eval input = t.eval input := by
  induction t with
  | «variable» _ => rfl
  | constant _ => rfl
  | comp left right hl hr =>
      exact congrArg₂ comp (hl h.1) (hr h.2)
  | xor left right hl hr =>
      simp only [ontoAffineTerm, Term.eval, xor_code, WordTerm.eval, hl h.1, hr h.2]
  | swap body ih => exact h.elim

private def logicCode (b : Bool) : Fin 64 := if b then 21 else 0

private theorem ordinary_logicCode (b : Bool) : constant (cellCode.symm (logicCode b)) = logicWord b := by
  cases b <;> rfl

private theorem code_shift_logicWord (b : Bool) : cellCode (logicWord b).shift = logicCode b := by
  cases b <;> rfl

/-- The A2 four Boolean corners rule out NAND in this syntax. -/
theorem nand_unrepresentable (t : WordTerm (Fin 2)) (h : withoutExchange t) :
    ¬ ∀ x y : Bool, t.eval (fun i => ![logicWord x, logicWord y] i) = logicWord (!(x && y)) := by
  intro nandLaw
  have corner (x y : Bool) :
      cellCode (shift (ontoAffineTerm t) ![cellCode.symm (logicCode x), cellCode.symm (logicCode y)]) =
        logicCode (!(x && y)) := by
    have input : (fun i : Fin 2 => constant (![cellCode.symm (logicCode x), cellCode.symm (logicCode y)] i)) =
        (fun i : Fin 2 => ![logicWord x, logicWord y] i) := by
      funext i
      fin_cases i
      · exact ordinary_logicCode x
      · exact ordinary_logicCode y
    rw [shift, input, eval_ontoAffineTerm t h, nandLaw x y, code_shift_logicWord]
  exact no_data_nand (ontoAffineTerm t)
    ⟨corner false false, corner false true, corner true false, corner true true⟩

/-- Taking the branches zero and identity exposes the A1 scale obstruction. -/
theorem select_unrepresentable (t : WordTerm (Fin 3)) (h : withoutExchange t) :
    ¬ ∀ (c : Bool) (a b : Affine),
      t.eval (fun i => ![logicWord c, a, b] i) = if c then b else a := by
  intro selectLaw
  have sameScale (i : Fin 3) :
      (![logicWord false, logicWord false, identity] i).scale =
        (![logicWord true, logicWord false, identity] i).scale := by
    fin_cases i <;> rfl
  have output := (ontoAffineTerm t).scale_congr sameScale
  rw [eval_ontoAffineTerm t h, eval_ontoAffineTerm t h, selectLaw false (logicWord false) identity,
    selectLaw true (logicWord false) identity] at output
  exact (by decide : (logicWord false).scale ≠ identity.scale) output

end D5.S3.Quantum.Algebra.AffineWalsh.NoExchangeControl
