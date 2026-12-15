/- GID: D5/S3/Algebra/FiniteRings/Telveenus/PolynomialCounts
   generality: G
   mirror-B: D5/B/S3/Algebra/FiniteRings/Telveenus/PolynomialCounts
   mirror-E: none(waiver:no-computational-evidence)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Fin, mathlib/module/Mathlib.Algebra.BigOperators.Pi, mathlib/module/Mathlib.Algebra.Polynomial.Degree.SmallDegree, mathlib/module/Mathlib.Algebra.Polynomial.Eval.Defs, mathlib/module/Mathlib.Data.Fin.VecNotation, mathlib/module/Mathlib.Data.Fintype.Pi, mathlib/module/Mathlib.GroupTheory.Index, mathlib/module/Mathlib.Logic.Equiv.Basic, mathlib/module/Mathlib.SetTheory.Cardinal.Finite, mathlib/module/Mathlib.Tactic.FinCases, mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: Chinese remaindering expresses exact degree-three permutation and complete permutation counts as differences of prime-power products. -/

import D5.S3.Algebra.FiniteRings.Telveenus.Quadratic
import D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Index
import Mathlib.Logic.Equiv.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Coefficient vectors, formal cubic polynomials, and CRT counts. -/

namespace D5.S3.Algebra.FiniteRings.Telveenus.CoefficientVectors

open scoped BigOperators

/-- Coefficients in increasing order of exponent, with degree bounded by `d`. -/
abbrev Coefficients (d : ℕ) (R : Type*) := Fin (d + 1) → R

def eval {R : Type*} [CommRing R] {d : ℕ} (a : Coefficients d R) (x : R) : R :=
  ∑ k : Fin (d + 1), a k * x ^ k.val

def IsPermutation {R : Type*} [CommRing R] {d : ℕ} (a : Coefficients d R) : Prop :=
  Function.Bijective (eval a)

def IsComplete {R : Type*} [CommRing R] {d : ℕ} (a : Coefficients d R) : Prop :=
  IsPermutation a ∧ Function.Bijective (fun x => eval a x + x)

variable {ι : Type*} {R : ι → Type*} {d : ℕ}

/-- Project each coefficient to the same factor. -/
def coordinate (a : Coefficients d (∀ i, R i)) (i : ι) : Coefficients d (R i) :=
  fun k => a k i

/-- Transpose the coefficient and factor indices. -/
def coefficientsEquiv : Coefficients d (∀ i, R i) ≃ (∀ i, Coefficients d (R i)) where
  toFun := coordinate
  invFun a k i := a i k
  left_inv a := by rfl
  right_inv a := by rfl

variable [∀ i, CommRing (R i)]

theorem eval_coordinate (a : Coefficients d (∀ i, R i)) (x : ∀ i, R i) (i : ι) :
    eval a x i = eval (coordinate a i) (x i) :=
  Finset.sum_apply i Finset.univ (fun k => a k * x ^ k.val)

theorem eval_add_id_coordinate (a : Coefficients d (∀ i, R i)) (x : ∀ i, R i) (i : ι) :
    (eval a x + x) i = eval (coordinate a i) (x i) + x i := by
  change eval a x i + x i = _
  rw [eval_coordinate]

theorem leading_eq_zero_iff (a : Coefficients d (∀ i, R i)) :
    a (Fin.last d) = 0 ↔ ∀ i, coordinate a i (Fin.last d) = 0 :=
  ⟨fun h i => congrFun h i, fun h => funext h⟩

private theorem bijective_piMap_iff (base : ∀ i, R i) (g : ∀ i, R i → R i) :
    Function.Bijective (Pi.map g) ↔ ∀ i, Function.Bijective (g i) := by
  classical
  constructor
  · intro h i
    constructor
    · intro x y hxy
      have hmap : Pi.map g (Function.update base i x) =
          Pi.map g (Function.update base i y) := by
        funext j
        by_cases hj : j = i
        · subst j
          simpa only [Pi.map, Function.update_self] using hxy
        · simp only [Pi.map, Function.update_of_ne hj]
      simpa only [Function.update_self] using congrFun (h.1 hmap) i
    · intro y
      obtain ⟨x, hx⟩ := h.2 (Function.update base i y)
      refine ⟨x i, ?_⟩
      simpa only [Pi.map, Function.update_self] using congrFun hx i
  · exact Function.Bijective.piMap

theorem isPermutation_iff (a : Coefficients d (∀ i, R i)) :
    IsPermutation a ↔ ∀ i, IsPermutation (coordinate a i) := by
  have hEval : eval a = Pi.map (fun i => eval (coordinate a i)) :=
    funext fun x => funext fun i => eval_coordinate a x i
  change Function.Bijective (eval a) ↔ ∀ i, Function.Bijective (eval (coordinate a i))
  rw [hEval, bijective_piMap_iff (0 : ∀ i, R i)]

theorem isComplete_iff (a : Coefficients d (∀ i, R i)) :
    IsComplete a ↔ ∀ i, IsComplete (coordinate a i) := by
  have hEval : (fun x => eval a x + x) =
      Pi.map (fun i x => eval (coordinate a i) x + x) :=
    funext fun x => funext fun i => eval_add_id_coordinate a x i
  unfold IsComplete
  rw [isPermutation_iff, hEval, bijective_piMap_iff (0 : ∀ i, R i)]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private theorem card_subtype_and_not {α : Type*} [Finite α] (p z : α → Prop) :
    Nat.card {a : α // ¬ z a ∧ p a} =
      Nat.card {a : α // p a} - Nat.card {a : α // z a ∧ p a} := by
  classical
  let flatten (r : α → Prop) : {a : Subtype p // r a.val} ≃ {a : α // r a ∧ p a} := {
    toFun := fun a => ⟨a.val.val, ⟨a.property, a.val.property⟩⟩
    invFun := fun a => ⟨⟨a.val, a.property.2⟩, a.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have h := Nat.card_congr (Equiv.sumCompl (fun a : Subtype p => z a.val))
  rw [Nat.card_sum, Nat.card_congr (flatten z), Nat.card_congr (flatten fun a => ¬ z a)] at h
  rw [← h, Nat.add_sub_cancel_left]

variable [Fintype ι]

private theorem card_coordinatewise
    (Q : Coefficients d (∀ i, R i) → Prop) (P : ∀ i, Coefficients d (R i) → Prop)
    (h : ∀ a, Q a ↔ ∀ i, P i (coordinate a i)) :
    Nat.card (Subtype Q) = ∏ i, Nat.card (Subtype (P i)) := by
  let e : Subtype Q ≃ (∀ i, Subtype (P i)) :=
    (coefficientsEquiv.subtypeEquiv (q := fun a => ∀ i, P i (a i)) h).trans
      Equiv.subtypePiEquivPi
  exact (Nat.card_congr e).trans Nat.card_pi

variable [finiteFactors : ∀ i, Finite (R i)]

include finiteFactors

private theorem card_exact_degree
    (Q : Coefficients d (∀ i, R i) → Prop) (P : ∀ i, Coefficients d (R i) → Prop)
    (h : ∀ a, Q a ↔ ∀ i, P i (coordinate a i)) :
    Nat.card {a : Coefficients d (∀ i, R i) // a (Fin.last d) ≠ 0 ∧ Q a} =
      (∏ i, Nat.card (Subtype (P i))) -
        ∏ i, Nat.card {a : Coefficients d (R i) // a (Fin.last d) = 0 ∧ P i a} := by
  classical
  letI : ∀ i, Fintype (R i) := fun i => Fintype.ofFinite (R i)
  have hzero (a : Coefficients d (∀ i, R i)) :
      (a (Fin.last d) = 0 ∧ Q a) ↔
        ∀ i, coordinate a i (Fin.last d) = 0 ∧ P i (coordinate a i) := by
    rw [leading_eq_zero_iff, h a]
    exact ⟨fun ha i => ⟨ha.1 i, ha.2 i⟩, fun ha => ⟨fun i => (ha i).1, fun i => (ha i).2⟩⟩
  rw [card_subtype_and_not Q (fun a => a (Fin.last d) = 0), card_coordinatewise Q P h,
    card_coordinatewise (fun a => a (Fin.last d) = 0 ∧ Q a)
      (fun (i : ι) (a : Coefficients d (R i)) => a (Fin.last d) = 0 ∧ P i a) hzero]

/-- The exact-degree permutation count excludes tuples whose top coefficient is zero
in every factor. -/
theorem exact_degree_permutation_card (d : ℕ) :
    Nat.card {a : Coefficients d (∀ i, R i) // a (Fin.last d) ≠ 0 ∧ IsPermutation a} =
      (∏ i, Nat.card {a : Coefficients d (R i) // IsPermutation a}) -
        ∏ i, Nat.card {a : Coefficients d (R i) // a (Fin.last d) = 0 ∧ IsPermutation a} :=
  card_exact_degree IsPermutation (fun _ => IsPermutation) isPermutation_iff

/-- The complete count makes the same exclusion among tuples for which evaluation and
evaluation plus the identity are both bijective. -/
theorem exact_degree_complete_card (d : ℕ) :
    Nat.card {a : Coefficients d (∀ i, R i) // a (Fin.last d) ≠ 0 ∧ IsComplete a} =
      (∏ i, Nat.card {a : Coefficients d (R i) // IsComplete a}) -
        ∏ i, Nat.card {a : Coefficients d (R i) // a (Fin.last d) = 0 ∧ IsComplete a} :=
  card_exact_degree IsComplete (fun _ => IsComplete) isComplete_iff

end D5.S3.Algebra.FiniteRings.Telveenus.CoefficientVectors

namespace D5.S3.Algebra.FiniteRings.Telveenus.PolynomialTuples

open Polynomial

noncomputable section

variable {R : Type*} [Semiring R]

/-- Coefficients in descending order of exponent. -/
abbrev Coefficients (R : Type*) := R × R × R × R

def toPolynomial (q : Coefficients R) : Polynomial R :=
  C q.1 * X ^ 3 + C q.2.1 * X ^ 2 + C q.2.2.1 * X + C q.2.2.2

def coefficients (p : Polynomial R) : Coefficients R :=
  (p.coeff 3, p.coeff 2, p.coeff 1, p.coeff 0)

def eval (q : Coefficients R) (x : R) : R :=
  q.1 * x ^ 3 + q.2.1 * x ^ 2 + q.2.2.1 * x + q.2.2.2

@[simp]
theorem eval_toPolynomial (q : Coefficients R) (x : R) :
    (toPolynomial q).eval x = eval q x := by
  simp only [toPolynomial, eval, Polynomial.eval_add, Polynomial.eval_C_mul,
    Polynomial.eval_X_pow, Polynomial.eval_X, Polynomial.eval_C]

@[simp]
theorem eval_toPolynomial_add_X (q : Coefficients R) (x : R) :
    (toPolynomial q + X).eval x = eval q x + x := by
  simp only [Polynomial.eval_add, Polynomial.eval_X, eval_toPolynomial]

/-- Exact cubic degree corresponds to a nonzero first coefficient. -/
def cubicEquiv (R : Type*) [Semiring R] :
    {q : Coefficients R // q.1 ≠ 0} ≃ {p : Polynomial R // p.natDegree = 3} where
  toFun q := ⟨toPolynomial q.val, Polynomial.natDegree_cubic q.property⟩
  invFun p := ⟨coefficients p.val, by
    change p.val.coeff 3 ≠ 0
    have hcoeff : p.val.leadingCoeff = p.val.coeff 3 :=
      congrArg (fun n => p.val.coeff n) p.property
    intro hzero
    have hp : p.val = 0 := Polynomial.leadingCoeff_eq_zero.mp (hcoeff.trans hzero)
    have hdegree := p.property
    rw [hp, Polynomial.natDegree_zero] at hdegree
    exact (by decide : (0 : ℕ) ≠ 3) hdegree⟩
  left_inv q := by
    apply Subtype.ext
    rcases q with ⟨⟨a, b, c, d⟩, _⟩
    change coefficients (toPolynomial (a, b, c, d)) = (a, b, c, d)
    simp [coefficients, toPolynomial, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  right_inv p := by
    apply Subtype.ext
    change toPolynomial (coefficients p.val) = p.val
    apply Polynomial.ext
    intro n
    rcases n with _ | _ | _ | _ | n
    · simp [coefficients, toPolynomial, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    · simp [coefficients, toPolynomial, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    · simp [coefficients, toPolynomial, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    · simp [coefficients, toPolynomial, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    · have hn : 3 < n.succ.succ.succ.succ :=
        Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ n)))
      have hCubic : (toPolynomial (coefficients p.val)).natDegree ≤ 3 :=
        Polynomial.natDegree_cubic_le
      have hp : p.val.natDegree < n.succ.succ.succ.succ := by
        simpa only [p.property] using hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hCubic.trans_lt hn),
        Polynomial.coeff_eq_zero_of_natDegree_lt hp]

private def qualifiedEquiv (P : Coefficients R → Prop) (Q : Polynomial R → Prop)
    (h : ∀ q, P q ↔ Q (toPolynomial q)) :
    {q : Coefficients R // q.1 ≠ 0 ∧ P q} ≃ {p : Polynomial R // p.natDegree = 3 ∧ Q p} := by
  let left := Equiv.subtypeSubtypeEquivSubtypeInter (fun q : Coefficients R => q.1 ≠ 0) P
  let right := Equiv.subtypeSubtypeEquivSubtypeInter (fun p : Polynomial R => p.natDegree = 3) Q
  refine left.symm.trans (((cubicEquiv R).subtypeEquiv ?_).trans right)
  intro q
  exact h q.val

private theorem cubic_permutation_tuple_card_eq_polynomial_card :
    Nat.card {q : Coefficients R // q.1 ≠ 0 ∧ Function.Bijective (eval q)} =
      Nat.card {p : Polynomial R // p.natDegree = 3 ∧ Function.Bijective (fun x => p.eval x)} := by
  refine Nat.card_congr (qualifiedEquiv _ _ ?_)
  intro q
  simp only [eval_toPolynomial]

private theorem cubic_complete_tuple_card_eq_polynomial_card :
    Nat.card {q : Coefficients R // q.1 ≠ 0 ∧ Function.Bijective (eval q) ∧
      Function.Bijective (fun x => eval q x + x)} =
      Nat.card {p : Polynomial R // p.natDegree = 3 ∧ Function.Bijective (fun x => p.eval x) ∧
        Function.Bijective (fun x => (p + X).eval x)} := by
  refine Nat.card_congr (qualifiedEquiv _ _ ?_)
  intro q
  simp only [eval_toPolynomial, eval_toPolynomial_add_X]

end

end D5.S3.Algebra.FiniteRings.Telveenus.PolynomialTuples

namespace D5.S3.Algebra.FiniteRings.Telveenus.CoefficientCRT

open scoped BigOperators
open D5.S3.Algebra.FiniteRings.Telveenus.CoefficientVectors (Coefficients eval IsPermutation IsComplete)
open D5.S3.Algebra.FiniteRings.Telveenus.Quadratic (S Factor equivPi)

section CoefficientTransport

variable {R T : Type*} [CommRing R] [CommRing T] {d : ℕ}

/-- Apply a ring equivalence at every coefficient index. -/
def mapCoefficients (e : R ≃+* T) : Coefficients d R ≃+* Coefficients d T :=
  RingEquiv.piCongrRight (fun _ : Fin (d + 1) => e)

@[simp]
theorem mapCoefficients_apply (e : R ≃+* T) (a : Coefficients d R) (k : Fin (d + 1)) :
    mapCoefficients e a k = e (a k) :=
  rfl

theorem map_eval (e : R ≃+* T) (a : Coefficients d R) (x : R) :
    e (eval a x) = eval (mapCoefficients e a) (e x) := by
  simp only [eval, map_sum, map_mul, map_pow, mapCoefficients_apply]

theorem map_eval_add_id (e : R ≃+* T) (a : Coefficients d R) (x : R) :
    e (eval a x + x) = eval (mapCoefficients e a) (e x) + e x := by
  rw [map_add, map_eval]

private theorem bijective_conjugate_iff (e : R ≃ T) {f : R → R} {g : T → T}
    (h : ∀ x, e (f x) = g (e x)) : Function.Bijective f ↔ Function.Bijective g := by
  have hcomp : e ∘ f = g ∘ e := funext h
  rw [← Equiv.comp_bijective f e, hcomp, Equiv.bijective_comp e g]

theorem isPermutation_map_iff (e : R ≃+* T) (a : Coefficients d R) :
    IsPermutation a ↔ IsPermutation (mapCoefficients e a) := by
  unfold IsPermutation
  exact bijective_conjugate_iff e.toEquiv (map_eval e a)

theorem isComplete_map_iff (e : R ≃+* T) (a : Coefficients d R) :
    IsComplete a ↔ IsComplete (mapCoefficients e a) := by
  unfold IsComplete
  exact and_congr (isPermutation_map_iff e a)
    (bijective_conjugate_iff e.toEquiv (map_eval_add_id e a))

private def exactDegreeEquiv (e : R ≃+* T) (P : Coefficients d R → Prop)
    (Q : Coefficients d T → Prop) (h : ∀ a, P a ↔ Q (mapCoefficients e a)) :
    {a : Coefficients d R // a (Fin.last d) ≠ 0 ∧ P a} ≃
      {a : Coefficients d T // a (Fin.last d) ≠ 0 ∧ Q a} := by
  refine (mapCoefficients e).toEquiv.subtypeEquiv ?_
  intro a
  exact and_congr (e.map_ne_zero_iff (x := a (Fin.last d))).symm (h a)

end CoefficientTransport

private theorem factorFinite {n : ℕ} (p : n.primeFactors) : Finite (Factor p) := by
  letI : NeZero ((p : ℕ) ^ n.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  exact Finite.of_equiv _
    (QuadraticAlgebra.equivProd (-3 : ZMod ((p : ℕ) ^ n.factorization p)) 0).symm

/-- Count exact-degree permutations over the quadratic ring using its prime-power factors. -/
theorem exact_degree_permutation_card {n : ℕ} (hn : n ≠ 0) (d : ℕ) :
    Nat.card {a : Coefficients d (S n) // a (Fin.last d) ≠ 0 ∧ IsPermutation a} =
      (∏ p : n.primeFactors, Nat.card {a : Coefficients d (Factor p) // IsPermutation a}) -
        ∏ p : n.primeFactors,
          Nat.card {a : Coefficients d (Factor p) // a (Fin.last d) = 0 ∧ IsPermutation a} := by
  calc
    _ = Nat.card {a : Coefficients d (∀ p : n.primeFactors, Factor p) //
          a (Fin.last d) ≠ 0 ∧ IsPermutation a} :=
      Nat.card_congr (exactDegreeEquiv (d := d) (equivPi hn) IsPermutation IsPermutation
        (isPermutation_map_iff (equivPi hn)))
    _ = _ := CoefficientVectors.exact_degree_permutation_card
      (R := fun p : n.primeFactors => Factor p) (finiteFactors := factorFinite (n := n)) d

/-- Count exact-degree coefficient vectors for which evaluation and evaluation plus the
identity both permute the quadratic ring. -/
theorem exact_degree_complete_card {n : ℕ} (hn : n ≠ 0) (d : ℕ) :
    Nat.card {a : Coefficients d (S n) // a (Fin.last d) ≠ 0 ∧ IsComplete a} =
      (∏ p : n.primeFactors, Nat.card {a : Coefficients d (Factor p) // IsComplete a}) -
        ∏ p : n.primeFactors,
          Nat.card {a : Coefficients d (Factor p) // a (Fin.last d) = 0 ∧ IsComplete a} := by
  calc
    _ = Nat.card {a : Coefficients d (∀ p : n.primeFactors, Factor p) //
          a (Fin.last d) ≠ 0 ∧ IsComplete a} :=
      Nat.card_congr (exactDegreeEquiv (d := d) (equivPi hn) IsComplete IsComplete
        (isComplete_map_iff (equivPi hn)))
    _ = _ := CoefficientVectors.exact_degree_complete_card
      (R := fun p : n.primeFactors => Factor p) (finiteFactors := factorFinite (n := n)) d

end D5.S3.Algebra.FiniteRings.Telveenus.CoefficientCRT

namespace D5.S3.Algebra.FiniteRings.Telveenus.CubicCoefficients

open scoped BigOperators
open D5.S3.Algebra.FiniteRings.Telveenus.LocalCubic (f)
open D5.S3.Algebra.FiniteRings.Telveenus.CoefficientVectors (Coefficients eval IsPermutation IsComplete)
open D5.S3.Algebra.FiniteRings.Telveenus.Quadratic (S Factor)
section CoefficientTransport

variable {R : Type*}

abbrev CubicTuple (R : Type*) := R × R × R × R

/-- Read the coefficients in descending degree, as in the local cubic counts. -/
private def coeffTupleEquiv (R : Type*) : Coefficients 3 R ≃ CubicTuple R where
  toFun a := (a 3, a 2, a 1, a 0)
  invFun t := ![t.2.2.2, t.2.2.1, t.2.1, t.1]
  left_inv a := by
    funext i
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨A, B, C, D⟩
    rfl

variable [CommRing R]

abbrev tupleEval (t : CubicTuple R) (x : R) : R :=
  f t.1 t.2.1 t.2.2.1 x + t.2.2.2

private theorem eval_eq_tuple (a : Coefficients 3 R) :
    eval a = tupleEval (coeffTupleEquiv R a) := by
  funext x
  unfold eval
  rw [Fin.sum_univ_four]
  change a 0 * x ^ 0 + a 1 * x ^ 1 + a 2 * x ^ 2 + a 3 * x ^ 3 =
    a 3 * x ^ 3 + a 2 * x ^ 2 + a 1 * x + a 0
  ring

/-- Transport any count specified by the leading coefficient and evaluation map. -/
theorem coefficient_card_eq_tuple_card (P : R → (R → R) → Prop) :
    Nat.card {a : Coefficients 3 R // P (a (Fin.last 3)) (eval a)} =
      Nat.card {t : CubicTuple R // P t.1 (tupleEval t)} :=
  Nat.card_congr ((coeffTupleEquiv R).subtypeEquiv fun a => by
    change P (a (Fin.last 3)) (eval a) ↔
      P (a (Fin.last 3)) (tupleEval (coeffTupleEquiv R a))
    rw [eval_eq_tuple])

end CoefficientTransport

noncomputable abbrev permCount (R : Type*) [CommRing R] :=
  Nat.card {a : Coefficients 3 R // IsPermutation a}

noncomputable abbrev permZeroLeadingCount (R : Type*) [CommRing R] :=
  Nat.card {a : Coefficients 3 R // a (Fin.last 3) = 0 ∧ IsPermutation a}

noncomputable abbrev completeCount (R : Type*) [CommRing R] :=
  Nat.card {a : Coefficients 3 R // IsComplete a}

noncomputable abbrev completeZeroLeadingCount (R : Type*) [CommRing R] :=
  Nat.card {a : Coefficients 3 R // a (Fin.last 3) = 0 ∧ IsComplete a}

variable {R : Type*} [CommRing R]

/-- Exact cubic permutation polynomials have the same count as the qualifying
coefficient vectors with nonzero coefficient at index three. -/
private theorem cubic_permutation_polynomial_card_eq_vector_card :
    Nat.card {p : Polynomial R // p.natDegree = 3 ∧ Function.Bijective (fun x => p.eval x)} =
      Nat.card {a : Coefficients 3 R // a (Fin.last 3) ≠ 0 ∧ IsPermutation a} := by
  calc
    _ = Nat.card {q : PolynomialTuples.Coefficients R //
          q.1 ≠ 0 ∧ Function.Bijective (PolynomialTuples.eval q)} :=
      PolynomialTuples.cubic_permutation_tuple_card_eq_polynomial_card.symm
    _ = _ := (coefficient_card_eq_tuple_card (R := R)
      (fun a g => a ≠ 0 ∧ Function.Bijective g)).symm

/-- The same count transport applies when both evaluation and evaluation plus the
identity are bijective. -/
private theorem cubic_complete_polynomial_card_eq_vector_card :
    Nat.card {p : Polynomial R // p.natDegree = 3 ∧ Function.Bijective (fun x => p.eval x) ∧
      Function.Bijective (fun x => (p + Polynomial.X).eval x)} =
      Nat.card {a : Coefficients 3 R // a (Fin.last 3) ≠ 0 ∧ IsComplete a} := by
  calc
    _ = Nat.card {q : PolynomialTuples.Coefficients R //
          q.1 ≠ 0 ∧ Function.Bijective (PolynomialTuples.eval q) ∧
          Function.Bijective (fun x => PolynomialTuples.eval q x + x)} :=
      PolynomialTuples.cubic_complete_tuple_card_eq_polynomial_card.symm
    _ = _ := (coefficient_card_eq_tuple_card (R := R)
      (fun a g => a ≠ 0 ∧ Function.Bijective g ∧ Function.Bijective (fun x => g x + x))).symm

/-- The prime-power vector formula counts formal cubic permutation polynomials over `S n`. -/
theorem cubic_permutation_crt_card {n : ℕ} (hn : n ≠ 0) :
    Nat.card {p : Polynomial (S n) // p.natDegree = 3 ∧ Function.Bijective (fun x => p.eval x)} =
      (∏ p : n.primeFactors, Nat.card {a : Coefficients 3 (Factor p) // IsPermutation a}) -
        ∏ p : n.primeFactors,
          Nat.card {a : Coefficients 3 (Factor p) // a (Fin.last 3) = 0 ∧ IsPermutation a} :=
  (cubic_permutation_polynomial_card_eq_vector_card (R := S n)).trans
    (CoefficientCRT.exact_degree_permutation_card hn 3)

/-- The prime-power vector formula counts formal complete cubic polynomials over `S n`. -/
theorem cubic_complete_crt_card {n : ℕ} (hn : n ≠ 0) :
    Nat.card {p : Polynomial (S n) // p.natDegree = 3 ∧ Function.Bijective (fun x => p.eval x) ∧
      Function.Bijective (fun x => (p + Polynomial.X).eval x)} =
      (∏ p : n.primeFactors, Nat.card {a : Coefficients 3 (Factor p) // IsComplete a}) -
        ∏ p : n.primeFactors,
          Nat.card {a : Coefficients 3 (Factor p) // a (Fin.last 3) = 0 ∧ IsComplete a} :=
  (cubic_complete_polynomial_card_eq_vector_card (R := S n)).trans
    (CoefficientCRT.exact_degree_complete_card hn 3)

end D5.S3.Algebra.FiniteRings.Telveenus.CubicCoefficients
