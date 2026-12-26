/- GID: D5/S3/Quantum/Algebra/AffineWalsh/RestrictedControl
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/RestrictedControl
   mirror-E: none(waiver:restricted-affine-control)
   anchors: []
   utility: none
   digest: With only composition, exchange, and constants 0 and 21, NAND and selection are impossible. -/

import D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality

namespace D5.S3.Quantum.Algebra.AffineWalsh.RestrictedControl

open FiniteAffine HalfwordControl AxisTermLocality

universe u
variable {Var : Type u}

/-- Only composition, halfword exchange, and the two ordinary Boolean literals. -/
inductive Term (Var : Type u) where
  | «variable» (name : Var)
  | literal (value : Bool)
  | comp (left right : Term Var)
  | swap (body : Term Var)

def Term.word : Term Var → WordTerm Var
  | .variable name => .variable name
  | .literal value => .constant (logicWord value)
  | .comp left right => .comp left.word right.word
  | .swap body => .swap body.word

private inductive Marker
  | zero
  | shift
  | scale
  deriving DecidableEq

private def Marker.affine : Marker → Affine
  | .zero => logicWord false
  | .shift => logicWord true
  | .scale => identity

private def Marker.comp : Marker → Marker → Marker
  | .zero, _ => .zero
  | .shift, _ => .shift
  | .scale, inner => inner

private def Marker.swap : Marker → Marker
  | .zero => .zero
  | .shift => .scale
  | .scale => .shift

private def Marker.le (a b : Marker) : Prop := a = .zero ∨ a = b

private theorem Marker.affine_comp (a b : Marker) :
    (a.comp b).affine = FiniteAffine.comp a.affine b.affine := by
  cases a <;> cases b <;> decide +kernel

private theorem Marker.affine_swap (a : Marker) :
    a.swap.affine = HalfwordControl.swap a.affine := by
  cases a <;> rfl

private theorem Marker.comp_le {a b c d : Marker} (hab : a.le b) (hcd : c.le d) :
    (a.comp c).le (b.comp d) := by
  rcases hab with rfl | rfl
  · exact Or.inl rfl
  · cases a
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact hcd

private theorem Marker.swap_le {a b : Marker} (h : a.le b) : a.swap.le b.swap := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private def booleanMarker (b : Bool) : Marker := if b then .shift else .zero

private theorem booleanMarker_affine (b : Bool) : (booleanMarker b).affine = logicWord b := by
  cases b <;> rfl

private def Term.evalMarker (input : Var → Marker) : Term Var → Marker
  | .variable name => input name
  | .literal value => booleanMarker value
  | .comp left right => (left.evalMarker input).comp (right.evalMarker input)
  | .swap body => (body.evalMarker input).swap

private theorem Term.evalMarker_affine (t : Term Var) (input : Var → Marker) :
    (t.evalMarker input).affine = t.word.eval (fun i => (input i).affine) := by
  induction t with
  | «variable» _ => rfl
  | literal b => exact booleanMarker_affine b
  | comp _ _ ha hb => simp only [Term.evalMarker, Term.word, WordTerm.eval, Marker.affine_comp, ha, hb]
  | swap _ ih => simp only [Term.evalMarker, Term.word, WordTerm.eval, Marker.affine_swap, ih]

private theorem Term.evalMarker_le (t : Term Var) {u v : Var → Marker}
    (h : ∀ i, (u i).le (v i)) : (t.evalMarker u).le (t.evalMarker v) := by
  induction t with
  | «variable» i => exact h i
  | literal _ => exact Or.inr rfl
  | comp _ _ ha hb => exact Marker.comp_le ha hb
  | swap _ ih => exact Marker.swap_le ih

private theorem Marker.affine_injective : Function.Injective Marker.affine := by
  intro a b
  cases a <;> cases b <;> decide +kernel

private theorem not_reverses (t : Term Var) (low high : Var → Marker)
    (h : ∀ i, (low i).le (high i)) :
    ¬ (t.word.eval (fun i => (low i).affine) = logicWord true ∧
      t.word.eval (fun i => (high i).affine) = logicWord false) := by
  rintro ⟨hLow, hHigh⟩
  have lowShift : t.evalMarker low = .shift :=
    Marker.affine_injective ((t.evalMarker_affine low).trans hLow)
  have highZero : t.evalMarker high = .zero :=
    Marker.affine_injective ((t.evalMarker_affine high).trans hHigh)
  have monotone := t.evalMarker_le h
  rw [lowShift, highZero] at monotone
  rcases monotone with impossible | impossible <;> cases impossible

/-- No fixed term in the restricted language realizes NAND on the two ordinary codes. -/
theorem nand_unrepresentable (t : Term Bool) :
    ¬ ∀ x y : Bool, t.word.eval (fun i => logicWord (if i then y else x)) =
      logicWord (!(x && y)) := by
  intro h
  have hOrder (i : Bool) : (if i then Marker.shift else Marker.zero).le .shift := by
    cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  apply not_reverses t (fun i => if i then .shift else .zero) (fun _ => .shift) hOrder
  constructor
  · have inputs : (fun i : Bool => (if i then Marker.shift else Marker.zero).affine) =
        (fun i : Bool => logicWord (if i then true else false)) := by
      funext i
      cases i <;> rfl
    rw [inputs]
    exact h false true
  · have inputs : (fun _ : Bool => Marker.shift.affine) =
        (fun i : Bool => logicWord (if i then true else true)) := by
      funext i
      cases i <;> rfl
    rw [inputs]
    exact h true true

/-- No fixed term in the restricted language realizes full word selection. -/
theorem select_unrepresentable (t : Term (Fin 3)) :
    ¬ ∀ (c : Bool) (a b : Affine),
      t.word.eval (fun i => ![logicWord c, a, b] i) = if c then b else a := by
  intro h
  have hOrder (i : Fin 3) : (![(Marker.zero), .shift, .zero] i).le (![.shift, .shift, .zero] i) := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  apply not_reverses t (fun i => ![.zero, .shift, .zero] i)
    (fun i => ![.shift, .shift, .zero] i) hOrder
  constructor
  · have inputs : (fun i : Fin 3 => (![.zero, .shift, .zero] i : Marker).affine) =
        (fun i : Fin 3 => ![logicWord false, logicWord true, logicWord false] i) := by
      funext i
      fin_cases i <;> rfl
    rw [inputs]
    exact h false (logicWord true) (logicWord false)
  · have inputs : (fun i : Fin 3 => (![.shift, .shift, .zero] i : Marker).affine) =
        (fun i : Fin 3 => ![logicWord true, logicWord true, logicWord false] i) := by
      funext i
      fin_cases i <;> rfl
    rw [inputs]
    exact h true (logicWord true) (logicWord false)

end D5.S3.Quantum.Algebra.AffineWalsh.RestrictedControl
