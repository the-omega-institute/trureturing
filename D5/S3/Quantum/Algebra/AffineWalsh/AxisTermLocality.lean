/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality
   mirror-E: none(waiver:finite-affine-term-locality)
   anchors: []
   utility: none
   digest: Fixed composition, XOR and halfword exchange preserve all three axis relations. -/

import D5.S3.Quantum.Algebra.AffineWalsh.HalfwordControl

namespace D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality

open FiniteAffine PackedWordXor HalfwordControl

universe u
variable {Var : Type u}

/-- One axis consists of the two digits in the same position in the two halves. -/
def axisPair (i : Fin 3) (f : Affine) : Fin 4 × Fin 4 :=
  ![(f.scale.1, f.shift.1), (f.scale.2.1, f.shift.2.1), (f.scale.2.2, f.shift.2.2)] i

/-- Terms have one fixed tree with arbitrary fixed affine constants. -/
inductive WordTerm (Var : Type u) where
  | «variable» (name : Var)
  | constant (word : Affine)
  | comp (left right : WordTerm Var)
  | xor (left right : WordTerm Var)
  | swap (body : WordTerm Var)

def WordTerm.eval (input : Var → Affine) : WordTerm Var → Affine
  | .variable name => input name
  | .constant word => word
  | .comp left right => FiniteAffine.comp (left.eval input) (right.eval input)
  | .xor left right => wordXor (left.eval input) (right.eval input)
  | .swap body => HalfwordControl.swap (body.eval input)

private theorem axis_comp (i : Fin 3) (g f : Affine) :
    axisPair i (comp g f) =
      (fieldMul (axisPair i g).1 (axisPair i f).1,
       fieldAdd (fieldMul (axisPair i g).1 (axisPair i f).2) (axisPair i g).2) := by
  fin_cases i <;> rfl

private theorem axis_xor (i : Fin 3) (g f : Affine) :
    axisPair i (wordXor g f) =
      (fieldAdd (axisPair i g).1 (axisPair i f).1,
       fieldAdd (axisPair i g).2 (axisPair i f).2) := by
  fin_cases i <;> rfl

private theorem axis_swap (i : Fin 3) (f : Affine) :
    axisPair i (swap f) = (axisPair i f).swap := by
  fin_cases i <;> rfl

/-- A fixed term preserves agreement on an axis between any two entire assignments. -/
theorem WordTerm.eval_axis_congr (t : WordTerm Var) (i : Fin 3) (u v : Var → Affine)
    (agree : ∀ x, axisPair i (u x) = axisPair i (v x)) :
    axisPair i (t.eval u) = axisPair i (t.eval v) := by
  induction t with
  | «variable» x => exact agree x
  | constant _ => rfl
  | comp a b ha hb => simp only [WordTerm.eval, axis_comp, ha, hb]
  | xor a b ha hb => simp only [WordTerm.eval, axis_xor, ha, hb]
  | swap body ih => simp only [WordTerm.eval, axis_swap, ih]

/-- Rewire both halves by interchanging axes zero and one. -/
def exchangeFirstTwo (f : Affine) : Affine :=
  ⟨(f.scale.2.1, f.scale.1, f.scale.2.2), (f.shift.2.1, f.shift.1, f.shift.2.2)⟩

/-- A fixed term in the original language cannot implement this axis routing. -/
theorem exchange_not_represented (t : WordTerm Unit) :
    ¬ ∀ f : Affine, t.eval (fun _ => f) = exchangeFirstTwo f := by
  intro h
  have same := t.eval_axis_congr 0
    (fun _ => constant (0, 0, 0)) (fun _ => constant (0, 1, 0)) (fun _ => rfl)
  rw [h (constant (0, 0, 0)), h (constant (0, 1, 0))] at same
  exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.snd same)

example : affineCode (exchangeFirstTwo (affineCode.symm 4)) = 1 ∧
    affineCode (exchangeFirstTwo (affineCode.symm 0)) = 0 := by
  decide +kernel

end D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
