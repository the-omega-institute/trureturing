/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm
   mirror-E: none(waiver:restricted-axis-routing)
   anchors: []
   utility: none
   digest: Composition, halfword exchange and axis cycling have independent deletion obstructions. -/

import D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality

namespace D5.S3.Quantum.Algebra.AffineWalsh.AxisRoutingTerm

open FiniteAffine AxisTermLocality HalfwordControl PackedWordXor

set_option autoImplicit false

universe u
variable {Var : Type u}

/-- Each half is ordered by output axes zero, one, and two. -/
def cycleAxes (word : Affine) : Affine :=
  ⟨(word.scale.2.2, word.scale.1, word.scale.2.1),
   (word.shift.2.2, word.shift.1, word.shift.2.1)⟩

/-- There is one fixed routing gate. Choosing its interpretation specifies the language. -/
inductive Term (Var : Type u) where
  | «variable» (name : Var)
  | constant (word : Affine)
  | comp (left right : Term Var)
  | swap (body : Term Var)
  | route (body : Term Var)

def Term.eval (routing : Affine → Affine) (input : Var → Affine) : Term Var → Affine
  | .variable name => input name
  | .constant word => word
  | .comp left right => FiniteAffine.comp (left.eval routing input) (right.eval routing input)
  | .swap body => HalfwordControl.swap (body.eval routing input)
  | .route body => routing (body.eval routing input)

/-- An operation that can be removed from the fixed language. -/
inductive Gate where
  | comp
  | swap
  | route

def Term.omits (gate : Gate) : Term Var → Prop
  | .variable _ | .constant _ => True
  | .comp left right => gate ≠ .comp ∧ (left.omits gate ∧ right.omits gate)
  | .swap body => gate ≠ .swap ∧ body.omits gate
  | .route body => gate ≠ .route ∧ body.omits gate

private def zeroWord : Affine := affineCode.symm 0
private def oneWord : Affine := affineCode.symm 1

private theorem one_leaf (routing : Affine → Affine) (t : Term Var) (h : t.omits .comp) :
    ∃ leaf : Option Var, ∀ a b : Var → Affine,
      (∀ v, leaf = some v → a v = b v) → t.eval routing a = t.eval routing b := by
  induction t with
  | «variable» v =>
    exact ⟨some v, fun a b agree => agree v rfl⟩
  | constant _ =>
    exact ⟨none, fun _ _ _ => rfl⟩
  | comp _ _ _ _ =>
    exact (h.1 rfl).elim
  | swap t ih =>
    obtain ⟨leaf, depends⟩ := ih h.2
    exact ⟨leaf, fun a b agree => congrArg HalfwordControl.swap (depends a b agree)⟩
  | route t ih =>
    obtain ⟨leaf, depends⟩ := ih h.2
    exact ⟨leaf, fun a b agree => congrArg routing (depends a b agree)⟩

/-- With no composition node, a fixed term cannot represent binary packed XOR. -/
theorem xor_not_represented_without_comp (t : Term (Fin 2)) (h : t.omits .comp) :
    ¬ ∀ a : Fin 2 → Affine, t.eval cycleAxes a = wordXor (a 0) (a 1) := by
  intro computes
  obtain ⟨leaf, depends⟩ := one_leaf cycleAxes t h
  let origin : Fin 2 → Affine := ![zeroWord, zeroWord]
  let left : Fin 2 → Affine := ![oneWord, zeroWord]
  let right : Fin 2 → Affine := ![zeroWord, oneWord]
  have left_diff : wordXor (origin 0) (origin 1) ≠ wordXor (left 0) (left 1) := by
    decide +kernel
  have right_diff : wordXor (origin 0) (origin 1) ≠ wordXor (right 0) (right 1) := by
    decide +kernel
  cases leaf with
  | none =>
    exact left_diff ((computes origin).symm.trans
      ((depends origin left (fun _ hv => nomatch hv)).trans (computes left)))
  | some v =>
    fin_cases v
    · have same := depends origin right (by
        intro w hw
        have eq := Option.some.inj hw
        subst w
        rfl)
      exact right_diff ((computes origin).symm.trans (same.trans (computes right)))
    · have same := depends origin left (by
        intro w hw
        have eq := Option.some.inj hw
        subst w
        rfl)
      exact left_diff ((computes origin).symm.trans (same.trans (computes left)))

private theorem eval_scale_congr (t : Term Var) (h : t.omits .swap)
    (a b : Var → Affine) (agree : ∀ v, (a v).scale = (b v).scale) :
    (t.eval cycleAxes a).scale = (t.eval cycleAxes b).scale := by
  induction t with
  | «variable» v => exact agree v
  | constant _ => rfl
  | comp l r hl hr =>
    exact congrArg₂ mulCell (hl h.2.1) (hr h.2.2)
  | swap _ _ => exact (h.1 rfl).elim
  | route t ih =>
    exact congrArg (fun x : Cell => (x.2.2, x.1, x.2.1)) (ih h.2)

/-- The words coded zero and one have the same scale and different swapped scales. -/
theorem swap_not_represented_without_swap (t : Term Unit) (h : t.omits .swap) :
    ¬ ∀ a : Affine, t.eval cycleAxes (fun _ => a) = swap a := by
  intro computes
  have eq := eval_scale_congr t h (fun _ => zeroWord) (fun _ => oneWord) (fun _ => rfl)
  rw [computes zeroWord, computes oneWord] at eq
  exact (by decide +kernel : (swap zeroWord).scale ≠ (swap oneWord).scale) eq

private def eraseRouting : Term Var → WordTerm Var
  | .variable name => .variable name
  | .constant word => .constant word
  | .comp left right => .comp (eraseRouting left) (eraseRouting right)
  | .swap body => .swap (eraseRouting body)
  | .route body => eraseRouting body

private theorem eval_eraseRouting (routing : Affine → Affine) (t : Term Var) (h : t.omits .route)
    (a : Var → Affine) : (eraseRouting t).eval a = t.eval routing a := by
  induction t with
  | «variable» _ => rfl
  | constant _ => rfl
  | comp l r hl hr => exact congrArg₂ comp (hl h.2.1) (hr h.2.2)
  | swap t ih => exact congrArg HalfwordControl.swap (ih h.2)
  | route _ _ => exact (h.1 rfl).elim

/-- Cycling carries the input's third axis to the first, unlike every term with no routing gate. -/
theorem cycle_not_represented_without_route (t : Term Unit) (h : t.omits .route) :
    ¬ ∀ a : Affine, t.eval cycleAxes (fun _ => a) = cycleAxes a := by
  intro computes
  let third : Affine := affineCode.symm 16
  have same := (eraseRouting t).eval_axis_congr 0
    (fun _ => zeroWord) (fun _ => third) (fun _ => rfl)
  rw [eval_eraseRouting cycleAxes t h (fun _ => zeroWord),
    eval_eraseRouting cycleAxes t h (fun _ => third), computes zeroWord, computes third] at same
  exact (by decide +kernel : axisPair 0 (cycleAxes zeroWord) ≠ axisPair 0 (cycleAxes third)) same

private theorem exchange_axis_two (a : Affine) :
    axisPair 2 (exchangeFirstTwo a) = axisPair 2 a := rfl

private theorem eval_exchange_axis_two (t : Term Var) (a b : Var → Affine)
    (agree : ∀ v, axisPair 2 (a v) = axisPair 2 (b v)) :
    axisPair 2 (t.eval exchangeFirstTwo a) = axisPair 2 (t.eval exchangeFirstTwo b) := by
  induction t with
  | «variable» v => exact agree v
  | constant _ => rfl
  | comp left right hl hr =>
    let gate : WordTerm (Fin 2) := .comp (.variable 0) (.variable 1)
    exact gate.eval_axis_congr 2
      ![left.eval exchangeFirstTwo a, right.eval exchangeFirstTwo a]
      ![left.eval exchangeFirstTwo b, right.eval exchangeFirstTwo b]
      (by
        intro v
        fin_cases v
        · exact hl
        · exact hr)
  | swap body ih =>
    let gate : WordTerm Unit := .swap (.variable ())
    exact gate.eval_axis_congr 2
      (fun _ => body.eval exchangeFirstTwo a) (fun _ => body.eval exchangeFirstTwo b) (fun _ => ih)
  | route body ih =>
    simpa only [Term.eval, exchange_axis_two] using ih

/-- Exchanging only axes zero and one leaves axis two isolated, so cycling is unavailable. -/
theorem cycle_not_represented_with_first_two_exchange (t : Term Unit) :
    ¬ ∀ a : Affine, t.eval exchangeFirstTwo (fun _ => a) = cycleAxes a := by
  intro computes
  let middle : Affine := affineCode.symm 4
  have same := eval_exchange_axis_two t (fun _ => zeroWord) (fun _ => middle) (fun _ => rfl)
  rw [computes zeroWord, computes middle] at same
  exact (by decide +kernel : axisPair 2 (cycleAxes zeroWord) ≠ axisPair 2 (cycleAxes middle)) same

end D5.S3.Quantum.Algebra.AffineWalsh.AxisRoutingTerm
