/- GID: D5/S3/Algebra/OrderedNullPolynomialRefutation
   generality: I
   mirror-B: D5/B/S3/Algebra/OrderedNullPolynomialRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Algebra/OrderedNullPolynomialRefutation.Question58; result=D5/S3/Algebra/OrderedNullPolynomialRefutation.result; claim=D5/S3/Algebra/OrderedNullPolynomialRefutation.Question58
   digest: Ordered scalar null polynomials fail ideal closure in a three-variable path algebra example. -/

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Basic

/-!
Question 5.8 of Al-Maktry and Günay (arXiv:2612.15468v1, p. 18)
asks whether scalar null polynomials for ordered evaluation form an ideal.

The counterexample uses a two-vertex path algebra over `ZMod 2` with one loop
and an arrow in each direction. Its basis keeps the proper factors of two
length-eight paths and gives their common top path one coordinate.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.OrderedNullPolynomialRefutation

open MvPolynomial

/-! ## The finite path algebra -/

private abbrev F := ZMod 2
private abbrev Path := Fin 43

private def P := "uuabuuab".toList
private def Q := "uabababu".toList

/-- The vertex paths, the distinct proper factors of the two words, and their common top path. -/
private def words : List (List Char) := [
    "0", "1",
    "a", "b", "u",
    "ab", "ba", "bu", "ua", "uu",
    "aba", "abu", "bab", "buu", "uab", "uua",
    "abab", "abuu", "baba", "babu", "buua", "uaba", "uabu", "uuab",
    "ababa", "ababu", "abuua", "babab", "buuab", "uabab", "uabuu", "uuabu",
    "ababab", "abuuab", "bababu", "uababa", "uabuua", "uuabuu",
    "abababu", "uababab", "uabuuab", "uuabuua",
    "uuabuuab"].map String.toList

private theorem words_length : words.length = 43 := by decide

private def word (i : Path) : List Char :=
  words[i.val]'(words_length.symm ▸ i.isLt)
private def index (w : List Char) : Path := Fin.ofNat 43 (words.idxOf w)
private def pathIndex (label : String) : Path := index label.toList

private def e0Index : Path := index "0".toList
private def e1Index : Path := index "1".toList
private def aIndex : Path := index "a".toList
private def bIndex : Path := index "b".toList
private def uIndex : Path := index "u".toList
private def topIndex : Path := index P

private def degree (i : Path) : ℕ :=
  if i = e0Index ∨ i = e1Index then 0 else (word i).length

private def source (w : List Char) : Path :=
  if w.head? = some 'b' then e1Index else e0Index

private def target (w : List Char) : Path :=
  if w.getLast? = some 'a' then e1Index else e0Index

private def cuts (w : List Char) : List (Path × Path) :=
  (List.range (w.length + 1)).map fun n =>
    (if n = 0 then source w else index (w.take n),
     if n = w.length then target w else index (w.drop n))

/-- Each cut contributes one term to the coefficient of its output path.
The common top path has one cut at each endpoint. Its interior cuts come from both words. -/
private def pairs (i : Path) : List (Path × Path) :=
  if degree i = 0 then [(i, i)]
  else if i = topIndex then cuts P ++ ((cuts Q).drop 1).dropLast else cuts (word i)

set_option maxRecDepth 4096 in
private theorem pairs_assoc (i : Path) :
    ((pairs i).flatMap fun jk => (pairs jk.1).map fun ab => (ab.1, ab.2, jk.2)).Perm
      ((pairs i).flatMap fun jk => (pairs jk.2).map fun bc => (jk.1, bc.1, bc.2)) := by
  revert i
  decide +kernel

private theorem pairs_degree (i : Path) (j : Path × Path) (hj : j ∈ pairs i) :
    degree j.1 + degree j.2 = degree i := by
  have h : ∀ i : Path, (pairs i).all (fun j => decide (degree j.1 + degree j.2 = degree i)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (h i) j hj)

private def leftVertex (i : Path) : Path :=
  if degree i = 0 then i else source (word i)

private def rightVertex (i : Path) : Path :=
  if degree i = 0 then i else target (word i)

private theorem left_vertex_pairs (i : Path) :
    (pairs i).filter (fun j => decide (degree j.1 = 0)) = [(leftVertex i, i)] ∧
      degree (leftVertex i) = 0 := by
  revert i
  decide +kernel

private theorem right_vertex_pairs (i : Path) :
    (pairs i).filter (fun j => decide (degree j.2 = 0)) = [(i, rightVertex i)] ∧
      degree (rightVertex i) = 0 := by
  revert i
  decide +kernel

private theorem degree_zero_pairs (i : Path) (hi : degree i = 0) : pairs i = [(i, i)] := by
  simp [pairs, hi]

private def A := Path → F

private local instance : AddCommGroup A := inferInstanceAs (AddCommGroup (Path → F))

private def coeff (x : A) (i : Path) : F := x i

private theorem coeff_ext {x y : A} (h : ∀ i, coeff x i = coeff y i) : x = y := funext h

@[local simp] private theorem coeff_zero (i : Path) : coeff (0 : A) i = 0 := rfl
@[local simp] private theorem coeff_add (x y : A) (i : Path) :
    coeff (x + y) i = coeff x i + coeff y i := rfl

private def basis (i : Path) : A := fun j => if i = j then 1 else 0

@[local simp] private theorem coeff_basis (i j : Path) : coeff (basis i) j = if i = j then 1 else 0 := rfl

private def unit : A := fun i => if degree i = 0 then 1 else 0

private def prod (x y : A) : A :=
  fun i => ((pairs i).map fun (j, k) => coeff x j * coeff y k).sum

private theorem sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → F) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem sum_filter_of_zero {α : Type*} (l : List α) (p : α → Bool) (f : α → F)
    (h : ∀ x ∈ l, p x = false → f x = 0) :
    (l.map f).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · simp [hp, hl, h a (by simp) hp]
    · simp [hp, hl]

private theorem prod_assoc (x y z : A) : prod (prod x y) z = prod x (prod y z) := by
  apply coeff_ext
  intro i
  let f : Path × Path × Path → F := fun (a, b, c) => coeff x a * coeff y b * coeff z c
  have h := ((pairs_assoc i).map f).sum_eq
  simp only [sum_flatMap, List.map_map, Function.comp_def, f] at h
  simp only [List.sum_map_mul_right] at h
  simp only [mul_assoc, List.sum_map_mul_left] at h
  exact h

private theorem unit_prod (x : A) : prod unit x = x := by
  apply coeff_ext
  intro i
  change ((pairs i).map (fun j => coeff unit j.1 * coeff x j.2)).sum = coeff x i
  rw [sum_filter_of_zero _ (fun j => decide (degree j.1 = 0)), (left_vertex_pairs i).1]
  · simp [coeff, unit, (left_vertex_pairs i).2]
  · intro j _ hj
    simp [coeff, unit, of_decide_eq_false hj]

private theorem prod_unit (x : A) : prod x unit = x := by
  apply coeff_ext
  intro i
  change ((pairs i).map (fun j => coeff x j.1 * coeff unit j.2)).sum = coeff x i
  rw [sum_filter_of_zero _ (fun j => decide (degree j.2 = 0)), (right_vertex_pairs i).1]
  · simp [coeff, unit, (right_vertex_pairs i).2]
  · intro j _ hj
    simp [coeff, unit, of_decide_eq_false hj]

private local instance : Ring A where
  __ := (inferInstance : AddCommGroup A)
  mul := prod
  one := unit
  mul_assoc := prod_assoc
  one_mul := unit_prod
  mul_one := prod_unit
  zero_mul x := by
    apply coeff_ext
    intro i
    change ((pairs i).map (fun j => coeff 0 j.1 * coeff x j.2)).sum = 0
    simp
  mul_zero x := by
    apply coeff_ext
    intro i
    change ((pairs i).map (fun j => coeff x j.1 * coeff 0 j.2)).sum = 0
    simp
  left_distrib x y z := by
    apply coeff_ext
    intro i
    change ((pairs i).map (fun j => coeff x j.1 * coeff (y + z) j.2)).sum =
      coeff (prod x y + prod x z) i
    simp only [coeff_add, mul_add, List.sum_map_add]
    rfl
  right_distrib x y z := by
    apply coeff_ext
    intro i
    change ((pairs i).map (fun j => coeff (x + y) j.1 * coeff z j.2)).sum =
      coeff (prod x z + prod y z) i
    simp only [coeff_add, add_mul, List.sum_map_add]
    rfl

private theorem coeff_mul (x y : A) (i : Path) :
    coeff (x * y) i = ((pairs i).map fun j => coeff x j.1 * coeff y j.2).sum := rfl

private local instance : CharP A 2 := by
  apply CharTwo.of_one_ne_zero_of_two_eq_zero
  · intro h
    have := congrArg (fun x : A => coeff x e0Index) h
    change (if degree e0Index = 0 then (1 : F) else 0) = 0 at this
    rw [ite_eq_left (by decide)] at this
    exact one_ne_zero this
  · rw [← one_add_one_eq_two]
    apply coeff_ext
    intro i
    exact CharTwo.add_self_eq_zero (coeff (1 : A) i)

private local instance : Algebra F A := ZMod.algebra A 2

private def e0 : A := basis e0Index

private theorem coeff_e0_mul (x : A) (i : Path) :
    coeff (e0 * x) i = if e0Index = leftVertex i then coeff x i else 0 := by
  rw [coeff_mul, sum_filter_of_zero _ (fun j => decide (degree j.1 = 0)), (left_vertex_pairs i).1]
  · simp [e0, ite_mul]
  · intro j _ hj
    have hne : e0Index ≠ j.1 := by
      intro heq
      exact of_decide_eq_false hj (heq ▸ (show degree e0Index = 0 by decide))
    simp [e0, hne]

private theorem coeff_mul_e0 (x : A) (i : Path) :
    coeff (x * e0) i = if e0Index = rightVertex i then coeff x i else 0 := by
  rw [coeff_mul, sum_filter_of_zero _ (fun j => decide (degree j.2 = 0)), (right_vertex_pairs i).1]
  · simp [e0, mul_ite]
  · intro j _ hj
    have hne : e0Index ≠ j.2 := by
      intro heq
      exact of_decide_eq_false hj (heq ▸ (show degree e0Index = 0 by decide))
    simp [e0, hne]

private theorem noncommutative : ∃ x y : A, x * y ≠ y * x := by
  refine ⟨e0, basis aIndex, fun h => ?_⟩
  have hh := congrArg (fun x : A => coeff x aIndex) h
  rw [coeff_e0_mul, ite_eq_left (by decide), coeff_mul_e0, ite_eq_right (by decide),
    coeff_basis, ite_eq_left rfl] at hh
  exact one_ne_zero hh

private theorem top_ne_zero : basis topIndex ≠ 0 := by
  intro h
  have hh := congrArg (fun x : A => coeff x topIndex) h
  rw [coeff_basis, ite_eq_left rfl, coeff_zero] at hh
  exact one_ne_zero hh

/-! ## The degree filtration and the separating insertion -/

private def AtLeast (n : ℕ) (x : A) : Prop :=
  ∀ i, degree i < n → coeff x i = 0

private def gradedPairs (n m : ℕ) (i : Path) : List (Path × Path) :=
  (pairs i).filter fun j => decide (n ≤ degree j.1 ∧ m ≤ degree j.2)

private theorem coeff_mul_graded {n m : ℕ} {x y : A} (hx : AtLeast n x) (hy : AtLeast m y)
    (i : Path) :
    coeff (x * y) i = ((gradedPairs n m i).map fun j => coeff x j.1 * coeff y j.2).sum := by
  rw [coeff_mul, gradedPairs]
  apply sum_filter_of_zero
  intro j _ h
  by_cases hj : n ≤ degree j.1
  · have hk : degree j.2 < m := Nat.lt_of_not_ge fun hk => of_decide_eq_false h ⟨hj, hk⟩
    rw [hy _ hk, mul_zero]
  · rw [hx _ (Nat.lt_of_not_ge hj), zero_mul]

private theorem AtLeast.mul {n m : ℕ} {x y : A} (hx : AtLeast n x) (hy : AtLeast m y) :
    AtLeast (n + m) (x * y) := by
  intro i hi
  have h : gradedPairs n m i = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj h
    obtain ⟨h₁, h₂⟩ := of_decide_eq_true h
    have hd := pairs_degree i j hj
    omega
  rw [coeff_mul_graded hx hy i, h]
  rfl

private theorem sq_mul_self (c : F) : c * c = c := by
  simpa only [pow_two] using ZMod.pow_card c

private theorem quadratic_grade (s : A) : AtLeast 1 (s ^ 2 + s) := by
  intro i hi
  have hz : degree i = 0 := by omega
  rw [coeff_add, pow_two, coeff_mul, degree_zero_pairs i hz]
  change coeff s i * coeff s i + 0 + coeff s i = 0
  rw [add_zero, sq_mul_self, CharTwo.add_self_eq_zero]

/-- The fourth power of the quadratic on the path algebra. -/
private def p (s : A) : A := (s ^ 2 + s) ^ 4

private theorem charTwo_quadratic_pow {B : Type*} [Ring B] [CharP B 2] (x : B) :
    (x ^ 2 + x) ^ 4 = x ^ 8 + x ^ 4 := by
  have h := add_pow_char_pow_of_commute 2 2 ((Commute.refl x).pow_left 2)
  change (x ^ 2 + x) ^ 4 = (x ^ 2) ^ 4 + x ^ 4 at h
  rwa [← pow_mul] at h

private theorem fourth_as_squares (x : A) : x ^ 4 = (x * x) * (x * x) := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  simp only [pow_two]

private theorem p_grade (s : A) : AtLeast 4 (p s) := by
  have h := (quadratic_grade s).mul (quadratic_grade s)
  unfold p
  rw [fourth_as_squares]
  exact h.mul h

private theorem coeff_single_cut {n m : ℕ} {x y : A} {i j k : Path}
    (hx : AtLeast n x) (hy : AtLeast m y) (h : gradedPairs n m i = [(j, k)]) :
    coeff (x * y) i = coeff x j * coeff y k := by
  rw [coeff_mul_graded hx hy i, h]
  simp

private theorem coeff_fourth_of_cuts {x : A} (hx : AtLeast 1 x) {i j k a b c d : Path}
    (h : gradedPairs 2 2 i = [(j, k)])
    (hj : gradedPairs 1 1 j = [(a, b)]) (hk : gradedPairs 1 1 k = [(c, d)]) :
    coeff (x ^ 4) i = (coeff x a * coeff x b) * (coeff x c * coeff x d) := by
  rw [fourth_as_squares, coeff_single_cut (hx.mul hx) (hx.mul hx) h,
    coeff_single_cut hx hx hj, coeff_single_cut hx hx hk]

private abbrev uuab := pathIndex "uuab"
private abbrev uaba := pathIndex "uaba"
private abbrev babu := pathIndex "babu"

private def arrowProduct (x : A) : F :=
  coeff x uIndex * coeff x aIndex * coeff x bIndex

/-- Each of the contributing halves gives the same product of the three arrow coefficients.
The repeated arrow contributes the same coefficient as a single copy over the two-element field. -/
private theorem p_cut_coeffs (s : A) :
    coeff (p s) uuab = arrowProduct (s ^ 2 + s) ∧
    coeff (p s) uaba = arrowProduct (s ^ 2 + s) ∧
    coeff (p s) babu = arrowProduct (s ^ 2 + s) := by
  let x := s ^ 2 + s
  have hx : AtLeast 1 x := quadratic_grade s
  change coeff (x ^ 4) uuab = arrowProduct x ∧
    coeff (x ^ 4) uaba = arrowProduct x ∧ coeff (x ^ 4) babu = arrowProduct x
  have hP := coeff_fourth_of_cuts (x := x) hx (i := uuab) (j := pathIndex "uu") (k := pathIndex "ab")
    (a := uIndex) (b := uIndex) (c := aIndex) (d := bIndex) (by decide) (by decide) (by decide)
  have hQ₁ := coeff_fourth_of_cuts (x := x) hx (i := uaba) (j := pathIndex "ua") (k := pathIndex "ba")
    (a := uIndex) (b := aIndex) (c := bIndex) (d := aIndex) (by decide) (by decide) (by decide)
  have hQ₂ := coeff_fourth_of_cuts (x := x) hx (i := babu) (j := pathIndex "ba") (k := pathIndex "bu")
    (a := bIndex) (b := aIndex) (c := bIndex) (d := uIndex) (by decide) (by decide) (by decide)
  rw [hP, hQ₁, hQ₂]
  unfold arrowProduct
  constructor
  · rw [sq_mul_self, mul_assoc]
  constructor
  · calc
      _ = (coeff x uIndex * (coeff x aIndex * coeff x aIndex)) * coeff x bIndex := by ac_rfl
      _ = _ := by rw [sq_mul_self]
  · calc
      _ = (coeff x uIndex * coeff x aIndex) * (coeff x bIndex * coeff x bIndex) := by ac_rfl
      _ = _ := by rw [sq_mul_self]

set_option maxRecDepth 4096 in
private theorem two_middle_cuts (i : Path) :
    gradedPairs 4 4 i = if i = topIndex then [(uuab, uuab), (uaba, babu)] else [] := by
  revert i
  decide +kernel

private theorem coeff_product44 {x y : A} (hx : AtLeast 4 x) (hy : AtLeast 4 y) (i : Path) :
    coeff (x * y) i =
      if i = topIndex then coeff x uuab * coeff y uuab + coeff x uaba * coeff y babu else 0 := by
  rw [coeff_mul_graded hx hy i, two_middle_cuts]
  split <;> simp

private theorem p_mul_p (s t : A) : p s * p t = 0 := by
  apply coeff_ext
  intro i
  rw [coeff_product44 (p_grade s) (p_grade t), coeff_zero]
  split
  · rw [(p_cut_coeffs s).1, (p_cut_coeffs s).2.1, (p_cut_coeffs t).1, (p_cut_coeffs t).2.2,
      CharTwo.add_self_eq_zero]
  · rfl

private def witness : A := basis uIndex + basis aIndex + basis bIndex

private theorem witness_grade : AtLeast 1 witness := by
  intro i hi
  have h (j : Path) (hj : 1 ≤ degree j) : j ≠ i := by
    rintro rfl
    omega
  simp [witness, h uIndex (by decide), h aIndex (by decide), h bIndex (by decide)]

private theorem witness_arrow (i : Path) (hi : degree i = 1) :
    coeff (witness ^ 2 + witness) i = coeff witness i := by
  rw [coeff_add, pow_two, witness_grade.mul witness_grade i (by omega), zero_add]

private theorem witness_arrowProduct : arrowProduct (witness ^ 2 + witness) = 1 := by
  unfold arrowProduct
  rw [witness_arrow uIndex (by decide), witness_arrow aIndex (by decide),
    witness_arrow bIndex (by decide)]
  rfl

/-- The middle idempotent keeps the first word's cut and deletes the second's. -/
private theorem inserted_witness : p witness * e0 * p witness = basis topIndex := by
  have hg : AtLeast 4 (e0 * p witness) := by
    exact (show AtLeast 0 e0 from fun i hi => (Nat.not_lt_zero (degree i) hi).elim).mul
      (p_grade witness)
  rw [mul_assoc]
  apply coeff_ext
  intro i
  rw [coeff_product44 (p_grade witness) hg, coeff_basis]
  have hP : coeff (e0 * p witness) uuab = coeff (p witness) uuab := by
    rw [coeff_e0_mul]
    exact ite_eq_left (by decide)
  have hQ : coeff (e0 * p witness) babu = 0 := by
    rw [coeff_e0_mul]
    exact ite_eq_right (by decide)
  rw [hP, hQ]
  rw [(p_cut_coeffs witness).1, witness_arrowProduct]
  by_cases hi : i = topIndex <;> simp [hi, eq_comm]

/-! ## Ordered evaluation and Question 5.8 -/

noncomputable section

/-- Convention 5.1, with the variable powers multiplied from index 0 to index k - 1. -/
private def orderedEval {k : ℕ} {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (x : Fin k → B) (p : MvPolynomial (Fin k) R) : B :=
  p.coeff.sum fun m c => algebraMap R B c * (List.ofFn fun i => x i ^ m i).prod

private theorem orderedEval_add {k : ℕ} {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (x : Fin k → B) (p q : MvPolynomial (Fin k) R) :
    orderedEval x (p + q) = orderedEval x p + orderedEval x q := by
  change (p.coeff + q.coeff).sum _ = _
  apply Finsupp.sum_add_index'
  · simp
  · simp [add_mul]

private theorem orderedEval_monomial {k : ℕ} {R B : Type*}
    [CommRing R] [Ring B] [Algebra R B] (x : Fin k → B) (m : Fin k →₀ ℕ) (c : R) :
    orderedEval x (monomial m c) = algebraMap R B c * (List.ofFn fun i => x i ^ m i).prod := by
  change (Finsupp.single m c).sum _ = _
  apply Finsupp.sum_single_index
  simp

/-- The ideal assertion in Question 5.8. Definition 5.6 quantifies over every tuple. -/
def Question58 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (R B : Type) [CommRing R] [Ring B] [Algebra R B],
    (∃ x y : B, x * y ≠ y * x) →
    ∃ I : Ideal (MvPolynomial (Fin k) R),
      (I : Set (MvPolynomial (Fin k) R)) = {p | ∀ x : Fin k → B, orderedEval x p = 0}

private theorem eval_three_monomial {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (x : Fin 3 → B) (i j l : ℕ) :
    orderedEval x
      (monomial (Finsupp.single 1 j + (Finsupp.single 0 i + Finsupp.single 2 l)) (1 : R)) =
        x 0 ^ i * x 1 ^ j * x 2 ^ l := by
  rw [orderedEval_monomial, map_one, one_mul]
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  change (x 0 ^ _ :: x 1 ^ _ :: x 2 ^ _ :: []).prod = _
  simp [mul_assoc]

private def nullCandidate : MvPolynomial (Fin 3) F :=
  (X 0 ^ 2 + X 0) ^ 4 * (X 2 ^ 2 + X 2) ^ 4

private theorem nullCandidate_expand :
    nullCandidate = (X 0 ^ 8 + X 0 ^ 4) * (X 2 ^ 8 + X 2 ^ 4) := by
  let _ : CharP (MvPolynomial (Fin 3) F) 2 :=
    charP_of_injective_ringHom (C_injective (Fin 3) F) 2
  simp [nullCandidate, charTwo_quadratic_pow]

/-- Multiplication by a middle-variable power inserts that power between the two factors. -/
private theorem eval_middle_pow (x : Fin 3 → A) (j : ℕ) :
    orderedEval x (X 1 ^ j * nullCandidate) =
      (x 0 ^ 8 + x 0 ^ 4) * x 1 ^ j * (x 2 ^ 8 + x 2 ^ 4) := by
  simp only [nullCandidate_expand, mul_add, add_mul, X_pow_eq_monomial,
    monomial_mul_monomial, one_mul, orderedEval_add, eval_three_monomial]

private theorem candidate_null (x : Fin 3 → A) : orderedEval x nullCandidate = 0 := by
  have h := eval_middle_pow x 0
  rw [← charTwo_quadratic_pow, ← charTwo_quadratic_pow] at h
  rw [show orderedEval x nullCandidate = p (x 0) * p (x 2) by
    simpa [p] using h]
  exact p_mul_p (x 0) (x 2)

private def substitution (i : Fin 3) : A := if i = 1 then e0 else witness

private theorem multiple_value :
    orderedEval substitution (X 1 * nullCandidate) = basis topIndex := by
  have h := eval_middle_pow substitution 1
  rw [← charTwo_quadratic_pow, ← charTwo_quadratic_pow] at h
  calc
    _ = p witness * e0 * p witness := by simpa [substitution, p] using h
    _ = basis topIndex := inserted_witness

/-- Refutation of Question 5.8 by the three-variable path algebra over `ZMod 2`. -/
theorem result : ¬ Question58 := by
  intro h
  obtain ⟨I, hI⟩ := h 3 (by decide) F A noncommutative
  have hF : nullCandidate ∈ I := by
    change nullCandidate ∈ (I : Set _)
    rw [hI]
    exact candidate_null
  have hXF := I.mul_mem_left (X 1) hF
  change X 1 * nullCandidate ∈ (I : Set _) at hXF
  rw [hI] at hXF
  exact top_ne_zero (multiple_value.symm.trans (hXF substitution))

end

end D5.S3.Algebra.OrderedNullPolynomialRefutation
