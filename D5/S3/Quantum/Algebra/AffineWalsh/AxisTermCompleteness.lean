/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AxisTermCompleteness
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AxisTermCompleteness
   mirror-E: none(waiver:affine-word-term-completeness)
   anchors: []
   utility: none
   digest: Fixed XOR-free affine word terms represent exactly the axis-local functions of any finite arity. -/

import D5.S3.Quantum.Algebra.AffineWalsh.XorFromComposition
import Mathlib.Data.Fintype.Pi

namespace D5.S3.Quantum.Algebra.AffineWalsh.AxisTermCompleteness

open FiniteAffine PackedWordXor HalfwordControl AxisTermLocality XorFromComposition

variable {n : ℕ}

private abbrev Row (n : ℕ) := Fin n → Fin 4 × Fin 4

private def row (u : Fin n → Affine) (k : Fin 3) : Row n :=
  fun x => axisPair k (u x)

/-- Three tables share the same row domain. Each axis looks up its own row. -/
private def digits (g : Fin 3 → Row n → Fin 4) (u : Fin n → Affine) : Cell :=
  (g 0 (row u 0), g 1 (row u 1), g 2 (row u 2))

private def Ordinary (g : Fin 3 → Row n → Fin 4) : Prop :=
  ∃ t : WordTerm (Fin n), ∀ u, t.eval u = constant (digits g u)

private theorem literal (v : Fin 3 → Fin 4) : Ordinary (n := n) (fun k _ => v k) :=
  ⟨.constant (constant (v 0, v 1, v 2)), fun _ => rfl⟩

private theorem project (f : Affine) :
    comp f (constant (0, 0, 0)) = constant f.shift := by
  have z : ∀ a b : Fin 4, fieldAdd (fieldMul a 0) b = b := by decide +kernel
  rw [comp_constant]
  simp only [eval, addCell, mulCell, z]

private theorem high (x : Fin n) : Ordinary (n := n) (fun _ p => (p x).1) := by
  refine ⟨.comp (.swap (.variable x)) (.constant (constant (0, 0, 0))), fun u => ?_⟩
  exact project (swap (u x))

private theorem low (x : Fin n) : Ordinary (n := n) (fun _ p => (p x).2) := by
  refine ⟨.comp (.variable x) (.constant (constant (0, 0, 0))), fun u => ?_⟩
  exact project (u x)

private theorem plus {g h : Fin 3 → Row n → Fin 4} (hg : Ordinary g) (hh : Ordinary h) :
    Ordinary (fun k p => fieldAdd (g k p) (h k p)) := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hh
  refine ⟨.xor a b, fun u => ?_⟩
  rw [WordTerm.eval, ha, hb]
  rfl

private theorem add_zero (a : Fin 4) : fieldAdd a 0 = a := by
  revert a
  decide +kernel

private theorem zero_add (a : Fin 4) : fieldAdd 0 a = a := by
  revert a
  decide +kernel

private theorem times {g h : Fin 3 → Row n → Fin 4} (hg : Ordinary g) (hh : Ordinary h) :
    Ordinary (fun k p => fieldMul (g k p) (h k p)) := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hh
  refine ⟨.comp (.swap a) b, fun u => ?_⟩
  rw [WordTerm.eval, WordTerm.eval, ha, hb, comp_constant]
  simp only [eval, swap, constant, addCell, mulCell, add_zero, digits]

/-- Over the four digits the cube of a nonzero difference is one. -/
private theorem testDigit {g : Fin 3 → Row n → Fin 4} (hg : Ordinary g) (a : Fin 4) :
    Ordinary (fun k p => if g k p = a then 1 else 0) := by
  have cube : ∀ x y : Fin 4, fieldAdd 1 (fieldMul (fieldAdd x y)
      (fieldMul (fieldAdd x y) (fieldAdd x y))) = if x = y then 1 else 0 := by
    decide +kernel
  have d := plus hg (literal (fun _ => a))
  simpa only [cube] using plus (literal (fun _ => 1)) (times d (times d d))

private theorem conjunction {P Q : Row n → Prop} [DecidablePred P] [DecidablePred Q]
    (hp : Ordinary (fun _ p => if P p then 1 else 0))
    (hq : Ordinary (fun _ p => if Q p then 1 else 0)) :
    Ordinary (fun _ p => if P p ∧ Q p then 1 else 0) := by
  convert times hp hq using 1
  funext k p
  by_cases a : P p <;> by_cases b : Q p <;> simp only [a, b, if_true, if_false,
    true_and, false_and] <;> rfl

/-- Multiply the two comparisons for each variable, starting with the empty product. -/
private theorem point (a : Row n) : Ordinary (fun _ p => if p = a then 1 else 0) := by
  classical
  have allTests (s : Finset (Fin n)) :
      Ordinary (fun _ p => if ∀ x ∈ s, p x = a x then 1 else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using (literal (n := n) (fun _ => 1))
    | @insert x s _ ih =>
      have pair := conjunction (P := fun p : Row n => (p x).1 = (a x).1)
        (Q := fun p => (p x).2 = (a x).2) (testDigit (high x) (a x).1) (testDigit (low x) (a x).2)
      have both := conjunction (P := fun p : Row n => (p x).1 = (a x).1 ∧ (p x).2 = (a x).2)
        (Q := fun p => ∀ y ∈ s, p y = a y) pair ih
      simpa only [Finset.forall_mem_insert, Prod.ext_iff] using both
  simpa only [Finset.mem_univ, forall_const, forall_true_left, funext_iff] using
    allTests Finset.univ

/-- XOR the rows. A word can match different rows on its three axes. -/
private theorem table (g : Fin 3 → Row n → Fin 4) : Ordinary g := by
  classical
  have partialTable (s : Finset (Row n)) :
      Ordinary (fun k p => if p ∈ s then g k p else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using (literal (n := n) (fun _ => 0))
    | @insert a s ha ih =>
      convert plus (times (point a) (literal (fun k => g k a))) ih using 1
      funext k p
      have one : ∀ a : Fin 4, fieldMul 1 a = a := by decide +kernel
      have zero : ∀ a : Fin 4, fieldMul 0 a = 0 := by decide +kernel
      by_cases e : p = a
      · subst p
        simp [ha, one, add_zero]
      · simp [e, zero, zero_add]
  simpa using partialTable Finset.univ

private def rep (k : Fin 3) (p : Row n) (x : Fin n) : Affine :=
  let atAxis := fun (v : Fin 4) (i : Fin 3) => if i = k then v else 0
  let fill := fun v => (atAxis v 0, atAxis v 1, atAxis v 2)
  ⟨fill (p x).1, fill (p x).2⟩

private theorem recover (k : Fin 3) (p : Row n) (x : Fin n) :
    axisPair k (rep k p x) = p x := by
  fin_cases k <;> rfl

private theorem join_halves (f : Affine) :
    wordXor (swap (constant f.scale)) (constant f.shift) = f := by
  simp only [wordXor, swap, constant, addCell, add_zero, zero_add]

/-- A single term works on every assignment, including the empty assignment at arity zero. -/
theorem representable_iff_axis_local (n : ℕ) (f : (Fin n → Affine) → Affine) :
    (∃ t : WordTerm (Fin n), withoutXor t ∧ ∀ u, t.eval u = f u) ↔
      ∀ (k : Fin 3) (u v : Fin n → Affine),
        (∀ x, axisPair k (u x) = axisPair k (v x)) → axisPair k (f u) = axisPair k (f v) := by
  constructor
  · rintro ⟨t, _, ht⟩ k u v huv
    rw [← ht, ← ht v]
    exact t.eval_axis_congr k u v huv
  · intro h
    let g := fun k (p : Row n) => axisPair k (f (rep k p))
    have read (k : Fin 3) (u : Fin n → Affine) : g k (row u k) = axisPair k (f u) :=
      h k _ u (fun x => recover k (row u k) x)
    obtain ⟨a, ha⟩ := table (n := n) (fun k p => (g k p).1)
    obtain ⟨b, hb⟩ := table (n := n) (fun k p => (g k p).2)
    let t : WordTerm (Fin n) := .xor (.swap a) b
    refine ⟨eliminateXor t, (eliminating_xor t).1, fun u => ?_⟩
    rw [(eliminating_xor t).2 u]
    simp only [t, WordTerm.eval, ha, hb, digits, read]
    exact join_halves (f u)

end D5.S3.Quantum.Algebra.AffineWalsh.AxisTermCompleteness
