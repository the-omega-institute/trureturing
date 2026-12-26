/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AffineTermShift
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AffineTermShift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact ordinary-input shift functions for composition and for composition with XOR. -/

import D5.S3.Quantum.Algebra.AffineWalsh.AffineTerm
import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffineCharts
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! Ordinary-input low halves have affine normal forms determined by the allowed operations. -/

namespace D5.S3.Quantum.Algebra.AffineWalsh.AffineTermShift

open FiniteAffine FiniteAffineCharts AffineTerm

variable {n : Nat}

/-- The sublanguage generated without XOR. -/
def CompOnly {ι : Type*} : Term ι → Prop
  | .var _ | .literal _ => True
  | .comp g f => CompOnly g ∧ CompOnly f
  | .xor _ _ => False

/-- Input cells enter the expression as constant maps. -/
def shift (t : Term (Fin n)) (x : Fin n → Cell) : Cell :=
  (t.eval (fun i => constant (x i))).shift

private theorem comp_only_form (t : Term (Fin n)) (ht : CompOnly t) :
    (∃ c, ∀ x : Fin n → Cell, t.eval (fun i => constant (x i)) = c) ∨
    ∃ i : Fin n, ∃ f, ∀ x : Fin n → Cell,
      t.eval (fun j => constant (x j)) = constant (eval f (x i)) := by
  induction t with
  | var i => exact Or.inr ⟨i, identity, fun x => by rw [eval_identity]; rfl⟩
  | literal c => exact Or.inl ⟨c, fun _ => rfl⟩
  | xor _ _ _ _ => exact False.elim ht
  | comp g f hg hf =>
    rcases hg ht.1 with ⟨a, ha⟩ | ⟨i, a, ha⟩
    · rcases hf ht.2 with ⟨b, hb⟩ | ⟨i, b, hb⟩
      · exact Or.inl ⟨comp a b, fun x => by rw [Term.eval, ha, hb]⟩
      · exact Or.inr ⟨i, comp a b, fun x => by
          rw [Term.eval, ha, hb, comp_constant, eval_comp]⟩
    · exact Or.inr ⟨i, a, fun x => by
        rw [Term.eval, ha]
        exact (left_zero_iff _).2 ⟨eval a (x i), rfl⟩ _⟩

/-- With composition alone, all three axes use the same variable, if any. -/
theorem comp_only_shift_iff (f : (Fin n → Cell) → Cell) :
    (∃ t : Term (Fin n), CompOnly t ∧ ∀ x, shift t x = f x) ↔
    (∃ b, ∀ x, f x = b) ∨ ∃ i : Fin n, ∃ a b, ∀ x, f x = addCell (mulCell a (x i)) b := by
  constructor
  · rintro ⟨t, ht, he⟩
    rcases comp_only_form t ht with ⟨c, hc⟩ | ⟨i, c, hc⟩
    · exact Or.inl ⟨c.shift, fun x => by rw [← he, shift, hc]⟩
    · exact Or.inr ⟨i, c.scale, c.shift, fun x => by rw [← he, shift, hc]; rfl⟩
  · rintro (⟨b, hb⟩ | ⟨i, a, b, hb⟩)
    · exact ⟨.literal (constant b), trivial, fun x => (hb x).symm⟩
    · refine ⟨.comp (.literal ⟨a, b⟩) (.var i), ⟨trivial, trivial⟩, fun x => ?_⟩
      exact (hb x).symm

private theorem add_comm (x y : Cell) : addCell x y = addCell y x := by
  have h : ∀ a b : Fin 4, fieldAdd a b = fieldAdd b a := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  simp only [addCell, h]

private theorem add_assoc (x y z : Cell) :
    addCell (addCell x y) z = addCell x (addCell y z) := by
  have h : ∀ a b c : Fin 4, fieldAdd (fieldAdd a b) c = fieldAdd a (fieldAdd b c) := by
    decide +kernel
  simp only [addCell, h]

private theorem cellCommutative : Std.Commutative addCell := ⟨add_comm⟩
private theorem cellAssociative : Std.Associative addCell := ⟨add_assoc⟩

attribute [local instance] cellCommutative cellAssociative

private theorem add_zero (x : Cell) : addCell x (0, 0, 0) = x := by
  have h : ∀ a : Fin 4, fieldAdd a 0 = a := by decide +kernel
  simp only [addCell, h]

private theorem mul_zero (x : Cell) : mulCell (0, 0, 0) x = (0, 0, 0) := by
  have h : ∀ a : Fin 4, fieldMul 0 a = 0 := by decide +kernel
  simp only [mulCell, h]

private theorem mul_one (x : Cell) : mulCell (1, 1, 1) x = x := by
  have h : ∀ a : Fin 4, fieldMul 1 a = a := by decide +kernel
  simp only [mulCell, h]

private theorem mul_add (a x y : Cell) :
    mulCell a (addCell x y) = addCell (mulCell a x) (mulCell a y) := by
  have h : ∀ a x y : Fin 4, fieldMul a (fieldAdd x y) = fieldAdd (fieldMul a x) (fieldMul a y) := by
    decide +kernel
  simp only [mulCell, addCell, h]

private theorem add_mul (a b x : Cell) :
    mulCell (addCell a b) x = addCell (mulCell a x) (mulCell b x) := by
  have h : ∀ a b x : Fin 4, fieldMul (fieldAdd a b) x = fieldAdd (fieldMul a x) (fieldMul b x) := by
    decide +kernel
  simp only [mulCell, addCell, h]

private theorem mul_assoc (a b x : Cell) :
    mulCell (mulCell a b) x = mulCell a (mulCell b x) := by
  have h : ∀ a b x : Fin 4, fieldMul (fieldMul a b) x = fieldMul a (fieldMul b x) := by
    decide +kernel
  simp only [mulCell, h]

/-- A finite coordinatewise sum with the constant term as the initial value. -/
def affineSum (a : Fin n → Cell) (b : Cell) (x : Fin n → Cell) : Cell :=
  Finset.univ.fold addCell b (fun i => mulCell (a i) (x i))

private theorem add_sum (a c : Fin n → Cell) (b d : Cell) (x : Fin n → Cell) :
    affineSum (fun i => addCell (a i) (c i)) (addCell b d) x =
      addCell (affineSum a b x) (affineSum c d x) := by
  simp only [affineSum, add_mul, Finset.fold_op_distrib]

private theorem mul_sum (s : Cell) (a : Fin n → Cell) (b : Cell) (x : Fin n → Cell) :
    affineSum (fun i => mulCell s (a i)) (mulCell s b) x = mulCell s (affineSum a b x) := by
  simp only [affineSum, mul_assoc]
  exact Finset.fold_hom (op := addCell) (op' := addCell) (mul_add s)

private theorem zero_sum (s : Finset (Fin n)) (b : Cell) (x : Fin n → Cell) :
    s.fold addCell b (fun i => mulCell (0, 0, 0) (x i)) = b := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih => rw [Finset.fold_insert hi, ih, mul_zero, add_comm, add_zero]

private theorem variable_sum (i : Fin n) (x : Fin n → Cell) :
    affineSum (fun j => if j = i then (1, 1, 1) else (0, 0, 0)) (0, 0, 0) x = x i := by
  let s := Finset.univ.erase i
  have hs : insert i s = (Finset.univ : Finset (Fin n)) := Finset.insert_erase (Finset.mem_univ i)
  have hi : i ∉ s := Finset.notMem_erase i _
  unfold affineSum
  rw [← hs, Finset.fold_insert hi]
  simp only [ite_true, mul_one]
  have h : s.fold addCell (0, 0, 0)
      (fun j => mulCell (if j = i then (1, 1, 1) else (0, 0, 0)) (x j)) = (0, 0, 0) := by
    refine Eq.trans (Finset.fold_congr ?_) (zero_sum s _ x)
    intro j hj
    simp only [(Finset.mem_erase.mp hj).1, ite_false]
  rw [h, add_zero]

private theorem packed_shift (f : Affine) : (affineCode f).val % 64 = (cellCode f.shift).val := by
  change ((cellCode f.shift).val + 64 * (cellCode f.scale).val) % 64 = _
  have h := (cellCode f.shift).isLt
  omega

private theorem add_word (x y : Cell) : cellWord (addCell x y) = cellWord x ^^^ cellWord y := by
  have h := xor_chart_as_affine (cellWord y ^^^ 42) (cellWord x)
  dsimp only at h
  have hc : affineCode ⟨(1, 1, 1), y⟩ = ⟨1344 + (cellWord y).toNat, by
      have hy := (cellWord y).isLt
      omega⟩ := by
    apply Fin.ext
    change (cellCode y).val + 64 * 21 = 1344 + (cellCode y).val
    omega
  simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, ← hc,
    affineCode.symm_apply_apply, cellWord.symm_apply_apply] at h
  change cellWord (addCell (mulCell (1, 1, 1) x) y) = _ at h
  rw [mul_one] at h
  exact h

private theorem xor_shift (g f : Affine) :
    (affineCode.symm (affineCode g ^^^ affineCode f)).shift = addCell g.shift f.shift := by
  apply cellWord.injective
  rw [add_word]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor]
  change (cellCode _).val = (cellCode _).val ^^^ (cellCode _).val
  rw [← packed_shift, affineCode.apply_symm_apply, Fin.xor_val_of_two_pow (w := 12)]
  rw [Nat.xor_mod_two_pow (n := 6), packed_shift, packed_shift]

private theorem shift_form (t : Term (Fin n)) :
    ∃ a b, ∀ x, shift t x = affineSum a b x := by
  induction t with
  | var i => exact ⟨fun j => if j = i then (1, 1, 1) else (0, 0, 0),
      (0, 0, 0), fun x => (variable_sum i x).symm⟩
  | literal c => exact ⟨fun _ => (0, 0, 0), c.shift, fun x => (zero_sum _ _ x).symm⟩
  | comp g f hg hf =>
    obtain ⟨a, b, ha⟩ := hg
    obtain ⟨c, d, hc⟩ := hf
    let s := (g.eval (fun _ => constant (0, 0, 0))).scale
    refine ⟨fun i => addCell (mulCell s (c i)) (a i), addCell (mulCell s d) b, fun x => ?_⟩
    have hs : (g.eval (fun i => constant (x i))).scale = s := g.scale_congr (fun _ => rfl)
    change addCell (mulCell (g.eval (fun i => constant (x i))).scale (shift f x))
      (shift g x) = _
    rw [hs, hc, ha, add_sum, mul_sum]
  | xor g f hg hf =>
    obtain ⟨a, b, ha⟩ := hg
    obtain ⟨c, d, hc⟩ := hf
    refine ⟨fun i => addCell (a i) (c i), addCell b d, fun x => ?_⟩
    rw [shift, Term.eval, xor_shift, add_sum, ← ha, ← hc]
    rfl

private theorem realize_sum (s : Finset (Fin n)) (a : Fin n → Cell) (b : Cell) :
    ∃ t : Term (Fin n), ∀ x, shift t x = s.fold addCell b (fun i => mulCell (a i) (x i)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.literal (constant b), fun _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨.xor (.comp (.literal ⟨a i, (0, 0, 0)⟩) (.var i)) t, fun x => ?_⟩
    rw [Finset.fold_insert hi, ← ht]
    unfold shift
    rw [Term.eval, xor_shift]
    change addCell (addCell (mulCell (a i) (x i)) (0, 0, 0)) _ = _
    rw [add_zero]

/-- Adding full-word XOR gives precisely the coordinatewise affine sums. -/
theorem xor_shift_iff (f : (Fin n → Cell) → Cell) :
    (∃ t : Term (Fin n), ∀ x, shift t x = f x) ↔ ∃ a b, ∀ x, f x = affineSum a b x := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨a, b, h⟩ := shift_form t
    exact ⟨a, b, fun x => (ht x).symm.trans (h x)⟩
  · rintro ⟨a, b, h⟩
    obtain ⟨t, ht⟩ := realize_sum Finset.univ a b
    exact ⟨t, fun x => (ht x).trans (h x).symm⟩

private theorem four_corners (a : Fin 2 → Cell) (b x y : Cell) :
    addCell (affineSum a b ![x, x]) (affineSum a b ![y, y]) =
      addCell (affineSum a b ![x, y]) (affineSum a b ![y, x]) := by
  simp only [affineSum, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    Finset.fold_insert (show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide),
    Finset.fold_singleton]
  change addCell (addCell (mulCell (a 0) x) (addCell (mulCell (a 1) x) b))
      (addCell (mulCell (a 0) y) (addCell (mulCell (a 1) y) b)) =
    addCell (addCell (mulCell (a 0) x) (addCell (mulCell (a 1) y) b))
      (addCell (mulCell (a 0) y) (addCell (mulCell (a 1) x) b))
  ac_rfl

/-- Even just the low six bits of NAND on the ordinary data words 0 and 21 are impossible. -/
theorem no_data_nand (t : Term (Fin 2)) :
    ¬ (cellCode (shift t ![cellCode.symm 0, cellCode.symm 0]) = 21 ∧
      cellCode (shift t ![cellCode.symm 0, cellCode.symm 21]) = 21 ∧
      cellCode (shift t ![cellCode.symm 21, cellCode.symm 0]) = 21 ∧
      cellCode (shift t ![cellCode.symm 21, cellCode.symm 21]) = 0) := by
  rintro ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩
  obtain ⟨a, b, hab⟩ := shift_form t
  have h := four_corners a b (cellCode.symm 0) (cellCode.symm 21)
  rw [← hab, ← hab, ← hab, ← hab] at h
  rw [cellCode.eq_symm_apply.mpr h₀₀, cellCode.eq_symm_apply.mpr h₀₁,
    cellCode.eq_symm_apply.mpr h₁₀, cellCode.eq_symm_apply.mpr h₁₁] at h
  exact (by decide +kernel : addCell (cellCode.symm 21) (cellCode.symm 0) ≠
    addCell (cellCode.symm 21) (cellCode.symm 21)) h

end D5.S3.Quantum.Algebra.AffineWalsh.AffineTermShift
