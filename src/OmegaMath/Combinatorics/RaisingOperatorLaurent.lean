module

public import OmegaMath.Combinatorics.RaisingOperatorDeterminant

/-!
Omega original.

Additive evaluation of Laurent products of raising roots and of the determinant
factorization for cross roots at a rectangular block.
-/

compile_only_with_mathlib

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace Omega.RaisingOperatorDeterminant

variable {R : Type*} [CommRing R] {G : Type*} [AddCommMonoid G]

/-- Additive evaluation sending a Laurent monomial with exponent `e` and
coefficient `c` to `c * g e`. -/
noncomputable def exteriorEval (g : G → R) : AddMonoidAlgebra R G →+ R :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id R) (fun e => g e.toAdd)

private theorem exteriorEval_mul_scalar (g : G → R) (p : AddMonoidAlgebra R G) (r : R) :
    exteriorEval g (p * AddMonoidAlgebra.single 0 r) = exteriorEval g p * r := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | single a b =>
    simp only [exteriorEval, AddMonoidAlgebra.single_mul_single, add_zero,
      AddMonoidAlgebra.liftNC_single, AddMonoidHom.id_apply]
    ring
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]

/-- The coefficient-one monomial at an exterior exponent. -/
noncomputable def exponentMonomial (e : G) : AddMonoidAlgebra R G :=
  AddMonoidAlgebra.single e 1

/-- The monomial for a present exponent, or zero for an omitted index. -/
noncomputable def optionalMonomial (e : Option G) : AddMonoidAlgebra R G :=
  e.elim 0 exponentMonomial

private theorem optionalMonomial_prod (O : Finset ℕ) (y : ℕ → Option G) :
    (∏ j ∈ O, optionalMonomial (R := R) (y j)) =
      if ∀ j ∈ O, (y j).isSome then
        exponentMonomial (∑ j ∈ O, (y j).getD 0)
      else 0 := by
  classical
  by_cases h : ∀ j ∈ O, (y j).isSome
  · rw [ite_eq_left h]
    calc
      _ = ∏ j ∈ O, exponentMonomial (R := R) ((y j).getD 0) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        specialize h j hj
        cases hy : y j <;> simp_all [optionalMonomial]
      _ = _ := by simp [exponentMonomial, AddMonoidAlgebra.prod_single]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j, hj, hnone⟩ := h
    apply Finset.prod_eq_zero hj
    cases hy : y j <;> simp_all [optionalMonomial]

private theorem crossWeight_eq_single {ι : Type*} {n : ℕ}
    (x : Fin n → ι → G) (y : Fin n → ℕ → Option G) (C : Fin n → Finset ι × Finset ℕ) :
    (∏ a : Fin n, ((-1 : AddMonoidAlgebra R G) ^ ((C a).1.card + (C a).2.card) *
      (∏ u ∈ (C a).1, exponentMonomial (R := R) (x a u)) *
      (∏ j ∈ (C a).2, optionalMonomial (R := R) (y a j)))) =
      if ∀ a, ∀ j ∈ (C a).2, (y a j).isSome then
        AddMonoidAlgebra.single
          (∑ a : Fin n, ((∑ u ∈ (C a).1, x a u) + (∑ j ∈ (C a).2, (y a j).getD 0)))
          ((-1 : R) ^ ∑ a : Fin n, ((C a).1.card + (C a).2.card))
      else 0 := by
  classical
  by_cases h : ∀ a, ∀ j ∈ (C a).2, (y a j).isSome
  · rw [ite_eq_left h]
    have hterm (a : Fin n) :
        ((-1 : AddMonoidAlgebra R G) ^ ((C a).1.card + (C a).2.card) *
          (∏ u ∈ (C a).1, exponentMonomial (R := R) (x a u)) *
          (∏ j ∈ (C a).2, optionalMonomial (R := R) (y a j))) =
        AddMonoidAlgebra.single
          (((∑ u ∈ (C a).1, x a u) + (∑ j ∈ (C a).2, (y a j).getD 0)))
          ((-1 : R) ^ ((C a).1.card + (C a).2.card)) := by
      rw [optionalMonomial_prod, ite_eq_left (h a)]
      have hs (m : ℕ) : (-1 : AddMonoidAlgebra R G) ^ m =
          AddMonoidAlgebra.single 0 ((-1 : R) ^ m) := by
        let c : R →+* AddMonoidAlgebra R G := AddMonoidAlgebra.singleZeroRingHom
        change _ = c _
        simp only [map_pow, map_neg, map_one]
      simp only [hs, exponentMonomial, AddMonoidAlgebra.prod_single, Finset.prod_const_one,
        AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    simp_rw [hterm, AddMonoidAlgebra.prod_single, Finset.prod_pow_eq_pow_sum]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨a, ha⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    obtain ⟨j, hj, hy⟩ := ha
    rw [optionalMonomial_prod, ite_eq_right (fun h' => hy (h' j hj)), mul_zero]

/-- Evaluating the cross-root factorization against an arbitrary exterior exponent
function. An omitted exterior row contributes no selected term. -/
theorem sum_rectangle_cross_at {ι : Type*} {n : ℕ} (s : Fin n → Finset ι)
    (x : ι → G) (y : ℕ → Option G) (h : ∀ a, (s a).card < n - a.val)
    (f : ℤ → R) (g : G → R) (w : ℤ) :
    (∑ C ∈ Fintype.piFinset (fun a : Fin n => (s a).powerset ×ˢ (range a.val).powerset),
      if ∀ a, ∀ j ∈ (C a).2, (y j).isSome then
        ((-1 : R) ^ ∑ a : Fin n, ((C a).1.card + (C a).2.card)) *
        g (∑ a : Fin n, ((∑ u ∈ (C a).1, x u) + (∑ j ∈ (C a).2, (y j).getD 0))) *
        (Matrix.of fun a b : Fin n => f (w + b.val -
          ((a.val : ℤ) + (C a).1.card - (C a).2.card))).det
      else 0) =
    (exteriorEval g (∏ a : Fin n, ∏ u ∈ s a,
      (1 - exponentMonomial (R := R) (x u) * optionalMonomial (R := R) (y a.val)))) *
      (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det := by
  classical
  let c : R →+* AddMonoidAlgebra R G := AddMonoidAlgebra.singleZeroRingHom
  have hd (M : Matrix (Fin n) (Fin n) R) :
      (c.mapMatrix M).det = AddMonoidAlgebra.single 0 M.det := by
    exact (RingHom.map_det c M).symm
  have hsum := congrArg (exteriorEval g)
    (sum_det_crossRaisingRows s
      (exponentMonomial (R := R) ∘ x) (optionalMonomial (R := R) ∘ y) h (c ∘ f) w)
  change _ = _ at hsum
  rw [map_sum] at hsum
  convert hsum using 1
  · refine Finset.sum_congr rfl fun C _ => ?_
    let M := Matrix.of fun a b : Fin n => f (w + b.val -
      ((a.val : ℤ) + (C a).1.card - (C a).2.card))
    change _ = exteriorEval g (_ * (c.mapMatrix M).det)
    rw [hd]
    simp only [Function.comp_apply]
    rw [crossWeight_eq_single (fun _ => x) (fun _ => y) C]
    split
    · simp only [exteriorEval, AddMonoidAlgebra.single_mul_single, add_zero,
        AddMonoidAlgebra.liftNC_single, AddMonoidHom.id_apply, Multiplicative.toAdd, Equiv.symm_apply_apply, M]
      ac_rfl
    · simp
  · let M := Matrix.of fun a b : Fin n => f (w + b.val - a.val)
    change _ = exteriorEval g (_ * (c.mapMatrix M).det)
    rw [hd, exteriorEval_mul_scalar]
    rfl

/-- A root acts by incrementing its first index and decrementing its second index. -/
noncomputable def rootMonomial {α : Type*} [DecidableEq α] (p : α × α) :
    AddMonoidAlgebra R (α → ℤ) :=
  AddMonoidAlgebra.single (Pi.single p.1 1 - Pi.single p.2 1) 1

/-- Additive evaluation of the formal product over any finite set of raising roots. -/
theorem eval_rootProduct {α : Type*} [DecidableEq α]
    (g : (α → ℤ) → R) (E : Finset (α × α)) :
    AddMonoidAlgebra.liftNC (AddMonoidHom.id R) (fun e => g e.toAdd)
      (∏ p ∈ E, (1 - rootMonomial (R := R) p)) =
      ∑ U ∈ E.powerset, (-1 : R) ^ U.card *
        g (fun a => ((U.filter fun p => p.1 = a).card : ℤ) -
          ((U.filter fun p => p.2 = a).card : ℤ)) := by
  rw [Finset.prod_sub, map_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hsign :
      (-1 : AddMonoidAlgebra R (α → ℤ)) ^ U.card =
        AddMonoidAlgebra.single 0 ((-1 : R) ^ U.card) := by
    let C : R →+* AddMonoidAlgebra R (α → ℤ) := AddMonoidAlgebra.singleZeroRingHom
    change _ = C _
    rw [map_pow, map_neg, map_one]
  rw [hsign]
  simp only [Finset.prod_const_one, rootMonomial, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.liftNC_single,
    AddMonoidHom.id_apply]
  congr 2
  funext a
  change (∑ p ∈ U, (Pi.single p.1 1 - Pi.single p.2 1 : α → ℤ)) a = _
  simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply,
    eq_comm (a := a), Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum,
    apply_ite (fun n : ℕ => (n : ℤ)), Nat.cast_one, Nat.cast_zero]

private abbrev BlockExp (n : ℕ) := Fin n → ℤ
private abbrev Joint (R : Type*) [Semiring R] (G : Type*) (n : ℕ) := AddMonoidAlgebra R (G × BlockExp n)

/-- The product of the internal raising factors of a full rectangular block. -/
noncomputable def blockRootProduct (R : Type*) [CommRing R]
    (G : Type*) [AddCommMonoid G] (n : ℕ) : Joint R G n :=
  ∏ p ∈ upperPairs n, (1 - exponentMonomial ((0 : G), Pi.single p.1 1 - Pi.single p.2 1))

/-- Evaluate the exterior exponent and each of the shifted internal rows. -/
def jointEval {n : ℕ} (g : G → R) (f : ℤ → R) (w : ℤ)
    (e : G × BlockExp n) : R :=
  g e.1 * ∏ a : Fin n, f (w + e.2 a)

private theorem sum_single_coordinate {α : Type*} [DecidableEq α] {ι : Type*}
    (s : Finset ι) (i : ι → α) (a : α) :
    (∑ p ∈ s, (Pi.single (i p) 1 : α → ℤ)) a =
      ((s.filter fun p => i p = a).card : ℤ) := by
  simp only [Finset.sum_apply, Pi.single_apply, eq_comm (a := a), Finset.sum_filter,
    Finset.card_eq_sum_ones, Nat.cast_sum, apply_ite (fun n : ℕ => (n : ℤ)),
    Nat.cast_one, Nat.cast_zero]

private theorem neg_one_pow {M : Type*} [AddMonoid M] (d : ℕ) :
    (-1 : AddMonoidAlgebra R M) ^ d = AddMonoidAlgebra.single 0 ((-1 : R) ^ d) := by
  let C : R →+* AddMonoidAlgebra R M := AddMonoidAlgebra.singleZeroRingHom
  change _ = C _
  rw [map_pow, map_neg, map_one]

private theorem eval_single_mul_block {n : ℕ} (g : G → R) (f : ℤ → R) (w : ℤ)
    (e : G × BlockExp n) (c : R) :
    exteriorEval (jointEval g f w)
      (AddMonoidAlgebra.single e c * blockRootProduct R G n) =
      c * g e.1 * (Matrix.of fun a b : Fin n => f (w + e.2 a + b.val - a.val)).det := by
  rw [← allPairs_rows_eq_det f (fun a => w + e.2 a), Finset.mul_sum]
  unfold blockRootProduct
  rw [Finset.prod_sub, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [neg_one_pow, exponentMonomial, Finset.prod_const_one, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one, exteriorEval,
    AddMonoidAlgebra.liftNC_single, AddMonoidHom.id_apply, jointEval, Multiplicative.toAdd,
    Equiv.symm_apply_apply]
  have houter :
      (e + ∑ p ∈ U, (((0 : G), Pi.single p.1 1 - Pi.single p.2 1) : G × BlockExp n)).1 =
        e.1 := by
    change e.1 + AddMonoidHom.fst G (BlockExp n) (∑ p ∈ U, (0, _)) = e.1
    rw [map_sum]
    simp
  have hrow (a : Fin n) :
      (e + ∑ p ∈ U, (((0 : G), Pi.single p.1 1 - Pi.single p.2 1) : G × BlockExp n)).2 a =
        e.2 a + (((U.filter fun p => p.1 = a).card : ℤ) -
          ((U.filter fun p => p.2 = a).card : ℤ)) := by
    change e.2 a + (AddMonoidHom.snd G (BlockExp n) (∑ p ∈ U, (0, _))) a = _
    rw [map_sum]
    change e.2 a + (∑ p ∈ U, (Pi.single p.1 1 - Pi.single p.2 1 : BlockExp n)) a = _
    rw [Finset.sum_sub_distrib, Pi.sub_apply, sum_single_coordinate, sum_single_coordinate]
  rw [houter]
  have hproducts :
      (∏ a : Fin n, f (w +
        (e + ∑ p ∈ U, (((0 : G), Pi.single p.1 1 - Pi.single p.2 1) : G × BlockExp n)).2 a)) =
        ∏ a : Fin n, f (w + e.2 a + ((U.filter fun p => p.1 = a).card : ℤ) -
          ((U.filter fun p => p.2 = a).card : ℤ)) := by
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hrow]
    congr 1
    ring
  rw [hproducts]
  ac_rfl

/-- Raising factors for roots entering and leaving the rectangular block. -/
noncomputable def jointCrossProduct {ι : Type*} {n : ℕ}
    (s : Fin n → Finset ι) (x : ι → G) (y : ℕ → Option G) : Joint R G n :=
  ∏ a : Fin n,
    (∏ u ∈ s a, (1 - exponentMonomial (x u, -Pi.single a 1))) *
      ∏ j ∈ range a.val, (1 - optionalMonomial ((y j).map fun e => (e, Pi.single a 1)))

private theorem jointCrossProduct_expansion {ι : Type*} {n : ℕ}
    (s : Fin n → Finset ι) (x : ι → G) (y : ℕ → Option G) :
    jointCrossProduct (R := R) s x y =
      ∑ C ∈ Fintype.piFinset (fun a : Fin n => (s a).powerset ×ˢ (range a.val).powerset),
        ∏ a : Fin n,
          ((-1 : Joint R G n) ^ ((C a).1.card + (C a).2.card) *
            (∏ u ∈ (C a).1, exponentMonomial (x u, -Pi.single a 1)) *
            (∏ j ∈ (C a).2, optionalMonomial ((y j).map fun e => (e, Pi.single a 1)))) := by
  classical
  unfold jointCrossProduct
  let T (a : Fin n) := (s a).powerset ×ˢ (range a.val).powerset
  let V (a : Fin n) (C : Finset ι × Finset ℕ) : Joint R G n :=
    (-1) ^ (C.1.card + C.2.card) *
      (∏ u ∈ C.1, exponentMonomial (x u, -Pi.single a 1)) *
      (∏ j ∈ C.2, optionalMonomial ((y j).map fun e => (e, Pi.single a 1)))
  refine Eq.trans ?_ (Finset.prod_univ_sum T V)
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_sub (fun _ => (1 : Joint R G n)),
    Finset.prod_sub (fun _ => (1 : Joint R G n)), Finset.sum_mul]
  dsimp only [T, V]
  simp_rw [Finset.mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun O _ => ?_
  simp only [Finset.prod_const_one, pow_add]
  ac_rfl

private theorem jointCrossExponent_snd {ι : Type*} {n : ℕ}
    (x : ι → G) (y : ℕ → Option G) (C : Fin n → Finset ι × Finset ℕ)
    (hy : ∀ a, ∀ j ∈ (C a).2, (y j).isSome) (a : Fin n) :
    (∑ b : Fin n, ((∑ u ∈ (C b).1, (x u, -(Pi.single b 1 : BlockExp n))) +
      (∑ j ∈ (C b).2, (((y j).map fun e => (e, (Pi.single b 1 : BlockExp n))).getD 0)))).2 a =
      ((C a).2.card : ℤ) - (C a).1.card := by
  change AddMonoidHom.snd G (BlockExp n) (∑ b : Fin n,
    ((∑ u ∈ (C b).1, (x u, -(Pi.single b 1 : BlockExp n))) +
      (∑ j ∈ (C b).2, (((y j).map fun e => (e, (Pi.single b 1 : BlockExp n))).getD 0)))) a = _
  simp only [map_sum, map_add, Finset.sum_apply, Pi.add_apply]
  rw [Finset.sum_eq_single a]
  · have hs (j : ℕ) (hj : j ∈ (C a).2) :
        AddMonoidHom.snd G (BlockExp n) (((y j).map fun e => (e, (Pi.single a 1 : BlockExp n))).getD 0) a =
          (1 : ℤ) := by
      have hh := hy a j hj
      cases h : y j <;> simp_all [AddMonoidHom.snd]
    rw [Finset.sum_congr rfl hs]
    simp [AddMonoidHom.snd]
    ring
  · intro b _ hb
    have hs (j : ℕ) (hj : j ∈ (C b).2) :
        AddMonoidHom.snd G (BlockExp n) (((y j).map fun e => (e, (Pi.single b 1 : BlockExp n))).getD 0) a =
          (0 : ℤ) := by
      have hh := hy b j hj
      cases h : y j <;> simp_all [AddMonoidHom.snd, Ne.symm hb]
    rw [Finset.sum_congr rfl hs]
    simp [AddMonoidHom.snd, Ne.symm hb]
  · simp

private theorem jointCrossExponent_fst {ι : Type*} {n : ℕ}
    (x : ι → G) (y : ℕ → Option G) (C : Fin n → Finset ι × Finset ℕ) :
    (∑ b : Fin n, ((∑ u ∈ (C b).1, (x u, -(Pi.single b 1 : BlockExp n))) +
      (∑ j ∈ (C b).2, (((y j).map fun e => (e, (Pi.single b 1 : BlockExp n))).getD 0)))).1 =
      ∑ a : Fin n, ((∑ u ∈ (C a).1, x u) + (∑ j ∈ (C a).2, (y j).getD 0)) := by
  change AddMonoidHom.fst G (BlockExp n) (∑ b : Fin n,
    ((∑ u ∈ (C b).1, (x u, -(Pi.single b 1 : BlockExp n))) +
      (∑ j ∈ (C b).2, (((y j).map fun e => (e, (Pi.single b 1 : BlockExp n))).getD 0)))) = _
  simp only [map_sum, map_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  cases y j <;> rfl

/-- Evaluating the full block and its cross roots leaves the old cross factors,
times the Jacobi–Trudi determinant of the rectangle. -/
theorem eval_jointRectangle {ι : Type*} {n : ℕ}
    (s : Fin n → Finset ι) (x : ι → G) (y : ℕ → Option G)
    (h : ∀ a, (s a).card < n - a.val) (g : G → R) (f : ℤ → R) (w : ℤ) :
    exteriorEval (jointEval g f w) (jointCrossProduct s x y * blockRootProduct R G n) =
      exteriorEval g (∏ a : Fin n, ∏ u ∈ s a,
        (1 - exponentMonomial (R := R) (x u) * optionalMonomial (R := R) (y a.val))) *
      (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det := by
  classical
  rw [jointCrossProduct_expansion, Finset.sum_mul, map_sum]
  rw [← sum_rectangle_cross_at s x y h f g w]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [crossWeight_eq_single (fun a u => (x u, -Pi.single a 1))
    (fun a j => (y j).map fun e => (e, Pi.single a 1)) C]
  have hm : (∀ a : Fin n, ∀ j ∈ (C a).2,
      ((y j).map fun e => (e, (Pi.single a 1 : BlockExp n))).isSome) ↔
      (∀ a : Fin n, ∀ j ∈ (C a).2, (y j).isSome) := by
    simp only [Option.isSome_map]
  rw [if_congr hm rfl rfl]
  split
  · rename_i hy
    rw [eval_single_mul_block, jointCrossExponent_fst]
    simp_rw [jointCrossExponent_snd x y C hy]
    have he (a b : Fin n) :
        w + ((C a).2.card - (C a).1.card : ℤ) + b.val - a.val =
          w + b.val - ((a.val : ℤ) + (C a).1.card - (C a).2.card) := by ring
    simp_rw [he]
  · simp

end Omega.RaisingOperatorDeterminant
