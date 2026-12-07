/- GID: D5/S3/Combinatorics/Permutation/ExcedanceMatrixDifferences
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/ExcedanceMatrixDifferences
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two forward differences give the entries of the excedance matrix. -/

import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Finite differences for the excedance matrix

The generators `false` and `true` represent `a` and `b`. The integral
quotient and the word sum are equation (8.1) and Definition 8.1 of
Ehrenborg, Happ, Hedmark and Hettle, arXiv:1708.09804v1, pp. 18–19.
The two unit forward differences give a finite construction for Question 9.10.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MvPolynomial
open scoped BigOperators

namespace D5.S3.Combinatorics.Permutation.ExcedanceMatrixDifferences

variable (R : Type*) [CommRing R]

abbrev Poly := MvPolynomial Bool R

abbrev Xp : Poly R := X false
abbrev Yp : Poly R := X true

def shiftArg (v : Bool) (w : Bool) : Poly R :=
  if w = v then X w + 1 else X w

def shift (v : Bool) : Poly R →ₐ[R] Poly R :=
  aeval (shiftArg R v)

@[simp] private theorem shift_X (v w : Bool) :
    shift R v (X w) = if w = v then X w + 1 else X w := by
  simp [shift, shiftArg]

def shiftLinear (v : Bool) : Module.End R (Poly R) :=
  (shift R v).toLinearMap

def dx (v : Bool) : Module.End R (Poly R) :=
  shiftLinear R v - LinearMap.id

@[simp] private theorem dx_apply (v : Bool) (p : Poly R) :
    dx R v p = shift R v p - p := rfl

def leftOp (v : Bool) : Module.End R (Poly R) :=
  match v with
  | false => LinearMap.mulLeft R (Xp R)
  | true => LinearMap.mulLeft R (Yp R) + (LinearMap.mulLeft R (Xp R + Yp R)).comp (dx R false)

def rightOp (v : Bool) : Module.End R (Poly R) :=
  match v with
  | false => LinearMap.mulLeft R (Xp R) + (LinearMap.mulLeft R (Xp R + Yp R)).comp (dx R true)
  | true => LinearMap.mulLeft R (Yp R)

@[simp] private theorem left_a (p : Poly R) : leftOp R false p = Xp R * p := rfl
@[simp] private theorem left_b (p : Poly R) :
    leftOp R true p = Yp R * p + (Xp R + Yp R) * (shift R false p - p) := rfl
@[simp] private theorem right_a (p : Poly R) :
    rightOp R false p = Xp R * p + (Xp R + Yp R) * (shift R true p - p) := rfl
@[simp] private theorem right_b (p : Poly R) : rightOp R true p = Yp R * p := rfl

private theorem left_relation :
    leftOp R true * leftOp R false =
      leftOp R false * leftOp R true + leftOp R false + leftOp R true := by
  apply LinearMap.ext
  intro p
  simp only [Module.End.mul_apply, LinearMap.add_apply, left_a, left_b, map_mul]
  rw [show shift R false (Xp R) = Xp R + 1 by simp]
  ring

private abbrev gen (v : Bool) : FreeAlgebra R Bool := FreeAlgebra.ι R v

/-- The single defining relation of the integral excedance algebra and its scalar extensions. -/
inductive Relation : FreeAlgebra R Bool → FreeAlgebra R Bool → Prop
  | ba : Relation (gen R true * gen R false)
      (gen R false * gen R true + gen R false + gen R true)

abbrev Algebra := RingQuot (Relation R)

def quotient : FreeAlgebra R Bool →ₐ[R] Algebra R := RingQuot.mkAlgHom R _

def A (v : Bool) : Algebra R := quotient R (gen R v)

private theorem relation : A R true * A R false =
    A R false * A R true + A R false + A R true := by
  simpa only [A, ← map_mul, ← map_add, quotient] using
    RingQuot.mkAlgHom_rel R (Relation.ba (R := R))

def act : Algebra R →ₐ[R] Module.End R (Poly R) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (leftOp R), by
    intro p q h
    cases h
    simpa only [map_mul, map_add, FreeAlgebra.lift_ι_apply] using left_relation R⟩

@[simp] private theorem act_A (v : Bool) : act R (A R v) = leftOp R v := by
  simp [act, A, quotient]

/-- Read the quotient's action on the constant polynomial one. -/
def normal : Algebra R →ₗ[R] Poly R :=
  (LinearMap.applyₗ (1 : Poly R)).comp (act R).toLinearMap

@[simp] private theorem normal_one : normal R 1 = 1 := by
  change act R 1 1 = 1
  rw [show act R (1 : Algebra R) = 1 from (act R).map_one]
  rfl

private theorem sum_commutes_left :
    (A R false + A R true) * A R false = (A R false + 1) * (A R false + A R true) := by
  rw [add_mul, relation]
  noncomm_ring

private theorem sum_commutes_right :
    A R true * (A R false + A R true) = (A R false + A R true) * (A R true + 1) := by
  rw [mul_add, relation]
  noncomm_ring

private theorem b_mul_a_pow (i : ℕ) :
    A R true * A R false ^ i =
      A R false ^ i * A R true + ((A R false + 1) ^ i - A R false ^ i) *
        (A R false + A R true) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ (A R false), ← mul_assoc, ih]
    conv_lhs => rw [add_mul, mul_assoc (A R false ^ i), relation,
      mul_assoc (((A R false + 1) ^ i - A R false ^ i)), sum_commutes_left]
    rw [pow_succ (A R false + 1)]
    simp only [sub_mul, add_mul, mul_add, mul_one, ← mul_assoc]
    abel

private theorem b_pow_mul_a (j : ℕ) :
    A R true ^ j * A R false =
      A R false * A R true ^ j + (A R false + A R true) *
        ((A R true + 1) ^ j - A R true ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' (A R true), mul_assoc, ih]
    conv_lhs => rw [mul_add, ← mul_assoc (A R true), relation,
      ← mul_assoc (A R true), sum_commutes_right]
    rw [pow_succ' (A R true + 1)]
    simp only [mul_sub, add_mul, mul_add, one_mul, mul_assoc]
    abel

def exponent (i j : ℕ) : Bool →₀ ℕ :=
  Finsupp.single false i + Finsupp.single true j

@[simp] private theorem exponent_false (i j : ℕ) : exponent i j false = i := by
  simp [exponent]

@[simp] private theorem exponent_true (i j : ℕ) : exponent i j true = j := by
  simp [exponent]

private theorem monomial_exponent (i j : ℕ) (r : R) :
    monomial (exponent i j) r = r • (Xp R ^ i * Yp R ^ j) := by
  rw [← C_mul', X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial]
  simp [exponent]

private theorem normal_mul (q q' : Algebra R) :
    normal R (q * q') = act R q (normal R q') := by
  change act R (q * q') 1 = act R q (act R q' 1)
  rw [map_mul, Module.End.mul_apply]

@[simp] private theorem normal_ordered (i j : ℕ) :
    normal R (A R false ^ i * A R true ^ j) = Xp R ^ i * Yp R ^ j := by
  have hb (k : ℕ) : normal R (A R true ^ k) = Yp R ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', normal_mul, act_A, ih, pow_succ', left_b, map_pow]
      simp [show shift R false (Yp R) = Yp R by simp]
  induction i with
  | zero => simpa using hb j
  | succ i ih =>
    rw [pow_succ', mul_assoc, normal_mul, act_A, left_a, ih,
      pow_succ' (Xp R), mul_assoc]

/-- Send each monomial back to the corresponding ordered word in the quotient. -/
private def orderedCoeffs : ((Bool →₀ ℕ) →₀ R) →ₗ[R] Algebra R :=
  Finsupp.lsum R fun e : Bool →₀ ℕ =>
    (LinearMap.id : R →ₗ[R] R).smulRight (A R false ^ e false * A R true ^ e true)

def ordered : Poly R →ₗ[R] Algebra R :=
  (orderedCoeffs R).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp] private theorem ordered_monomial (e : Bool →₀ ℕ) (r : R) :
    ordered R (monomial e r) = r • (A R false ^ e false * A R true ^ e true) := by
  change orderedCoeffs R (Finsupp.single e r) = _
  rw [orderedCoeffs, Finsupp.lsum_single]
  rfl

@[simp] private theorem ordered_powers (i j : ℕ) :
    ordered R (Xp R ^ i * Yp R ^ j) = A R false ^ i * A R true ^ j := by
  simpa [monomial_exponent] using ordered_monomial R (exponent i j) 1

@[simp] private theorem ordered_one : ordered R 1 = 1 := by
  simpa using ordered_powers R 0 0

private theorem powers_induction {P : Poly R → Prop} (p : Poly R)
    (hmono : ∀ (i j : ℕ) (r : R), P (r • (Xp R ^ i * Yp R ^ j)))
    (hadd : ∀ p q, P p → P q → P (p + q)) : P p := by
  refine MvPolynomial.induction_on' p (fun e r => ?_) hadd
  have he : exponent (e false) (e true) = e := by
    ext v
    cases v <;> simp
  rw [← he, monomial_exponent]
  exact hmono _ _ _

private theorem normal_ordered_inverse (p : Poly R) : normal R (ordered R p) = p := by
  induction p using powers_induction R with
  | hmono i j r => simp
  | hadd p q hp hq => simp [hp, hq]

private theorem ordered_left_x (p : Poly R) :
    ordered R (Xp R * p) = A R false * ordered R p := by
  induction p using powers_induction R with
  | hmono i j r =>
    rw [mul_smul_comm, ← mul_assoc, ← pow_succ', map_smul, ordered_powers,
      map_smul, ordered_powers, mul_smul_comm, pow_succ', mul_assoc]
  | hadd p q hp hq => simp [mul_add, hp, hq]

private theorem ordered_right_y (p : Poly R) :
    ordered R (p * Yp R) = ordered R p * A R true := by
  induction p using powers_induction R with
  | hmono i j r =>
    rw [smul_mul_assoc, mul_assoc, ← pow_succ, map_smul, ordered_powers,
      map_smul, ordered_powers, smul_mul_assoc, pow_succ, mul_assoc]
  | hadd p q hp hq => simp [add_mul, hp, hq]

private theorem ordered_left_a_pow (i : ℕ) (p : Poly R) :
    ordered R (Xp R ^ i * p) = A R false ^ i * ordered R p := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, ordered_left_x, ih, pow_succ', mul_assoc]

private theorem ordered_right_b_pow (j : ℕ) (p : Poly R) :
    ordered R (p * Yp R ^ j) = ordered R p * A R true ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mul_assoc, ordered_right_y, ih, pow_succ, ← mul_assoc]

private theorem ordered_left_x_shift_pow (i : ℕ) (p : Poly R) :
    ordered R ((Xp R + 1) ^ i * p) = (A R false + 1) ^ i * ordered R p := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, add_mul, one_mul, map_add, ordered_left_x, ih,
      pow_succ', mul_assoc, add_mul, one_mul]

private theorem ordered_right_y_shift_pow (j : ℕ) (p : Poly R) :
    ordered R (p * (Yp R + 1) ^ j) = ordered R p * (A R true + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, mul_add, mul_one, map_add, ordered_right_y, ih,
      pow_succ, ← mul_assoc, mul_add, mul_one]

private theorem ordered_X_add_Y :
    ordered R (Xp R + Yp R) = A R false + A R true := by
  have hx : ordered R (Xp R) = A R false := by simpa using ordered_powers R 1 0
  have hy : ordered R (Yp R) = A R true := by simpa using ordered_powers R 0 1
  rw [map_add, hx, hy]

private theorem ordered_left (v : Bool) (p : Poly R) :
    ordered R (leftOp R v p) = A R v * ordered R p := by
  cases v
  · exact ordered_left_x R p
  · induction p using powers_induction R with
    | hmono i j r =>
      rw [map_smul, map_smul, map_smul, mul_smul_comm]
      congr 1
      rw [ordered_powers, left_b, map_mul, map_pow, map_pow]
      rw [show shift R false (Xp R) = Xp R + 1 by simp,
        show shift R false (Yp R) = Yp R by simp]
      rw [show Yp R * (Xp R ^ i * Yp R ^ j) +
          (Xp R + Yp R) * ((Xp R + 1) ^ i * Yp R ^ j - Xp R ^ i * Yp R ^ j) =
          (Xp R ^ i * Yp R + (((Xp R + 1) ^ i - Xp R ^ i) * (Xp R + Yp R))) *
            Yp R ^ j by ring]
      rw [ordered_right_b_pow, map_add, sub_mul, map_sub,
        ordered_left_a_pow, ordered_left_a_pow, ordered_left_x_shift_pow,
        ordered_X_add_Y, ← sub_mul]
      have hy : ordered R (Yp R) = A R true := by simpa using ordered_powers R 0 1
      rw [hy, ← b_mul_a_pow, mul_assoc]
    | hadd p q hp hq => simp only [map_add, hp, hq, mul_add]

private theorem ordered_right (v : Bool) (p : Poly R) :
    ordered R (rightOp R v p) = ordered R p * A R v := by
  cases v
  · induction p using powers_induction R with
    | hmono i j r =>
      rw [map_smul, map_smul, map_smul, smul_mul_assoc]
      congr 1
      rw [ordered_powers, right_a, map_mul, map_pow, map_pow]
      rw [show shift R true (Xp R) = Xp R by simp,
        show shift R true (Yp R) = Yp R + 1 by simp]
      rw [show Xp R * (Xp R ^ i * Yp R ^ j) +
          (Xp R + Yp R) * (Xp R ^ i * (Yp R + 1) ^ j - Xp R ^ i * Yp R ^ j) =
          Xp R ^ i * (Xp R * Yp R ^ j +
            (Xp R + Yp R) * ((Yp R + 1) ^ j - Yp R ^ j)) by ring]
      rw [ordered_left_a_pow, map_add, mul_sub, map_sub,
        ordered_right_b_pow, ordered_right_y_shift_pow, ordered_right_b_pow,
        ordered_X_add_Y, ← mul_sub]
      have hx : ordered R (Xp R) = A R false := by simpa using ordered_powers R 1 0
      rw [hx, ← b_pow_mul_a, mul_assoc]
    | hadd p q hp hq => simp only [map_add, hp, hq, add_mul]
  · simpa only [right_b, mul_comm] using ordered_right_y R p

private theorem ordered_act (z : FreeAlgebra R Bool) (p : Poly R) :
    ordered R (act R (quotient R z) p) = quotient R z * ordered R p := by
  induction z generalizing p with
  | grade0 r =>
    rw [(quotient R).commutes, (act R).commutes]
    change ordered R (r • p) = _
    rw [map_smul, Algebra.smul_def]
  | grade1 v => exact (show ordered R (act R (A R v) p) = A R v * ordered R p by
      rw [act_A, ordered_left])
  | add _ _ hf hg =>
    simp only [map_add, LinearMap.add_apply, hf, hg, add_mul]
  | mul _ _ hf hg =>
    simp only [map_mul, Module.End.mul_apply, hf, hg, mul_assoc]

private theorem ordered_normal_inverse (q : Algebra R) : ordered R (normal R q) = q := by
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective R (Relation R) q
  change ordered R (act R (quotient R z) 1) = quotient R z
  rw [ordered_act, ordered_one, mul_one]

/-- The genuine ordered-word coordinates of the quotient. -/
def normalEquiv : Algebra R ≃ₗ[R] Poly R where
  toLinearMap := normal R
  invFun := ordered R
  left_inv := ordered_normal_inverse R
  right_inv := normal_ordered_inverse R

private theorem normal_left (v : Bool) (q : Algebra R) :
    normal R (A R v * q) = leftOp R v (normal R q) := by
  rw [normal_mul, act_A]

private theorem normal_right (v : Bool) (q : Algebra R) :
    normal R (q * A R v) = rightOp R v (normal R q) := by
  apply (normalEquiv R).symm.injective
  change ordered R (normal R (q * A R v)) = ordered R (rightOp R v (normal R q))
  rw [ordered_normal_inverse, ordered_right, ordered_normal_inverse]

/-- Enumerate all binary words of a fixed length, exactly once. -/
def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => (words k).image (false :: ·) ∪ (words k).image (true :: ·)

@[simp] private theorem mem_words (k : ℕ) (w : List Bool) : w ∈ words k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons v w => cases v <;> simp [words, ih]

private theorem length_eq_counts (w : List Bool) :
    w.length = w.count false + w.count true := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    cases v <;> simp [ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The words of Definition 8.1. -/
def wordsOfCounts (m n : ℕ) : Finset (List Bool) :=
  (words (m + n)).filter fun w => w.count false = m ∧ w.count true = n

private theorem mem_wordsOfCounts (m n : ℕ) (w : List Bool) :
    w ∈ wordsOfCounts m n ↔ w.count false = m ∧ w.count true = n := by
  rw [wordsOfCounts, Finset.mem_filter, mem_words, length_eq_counts]
  exact ⟨And.right, fun h => ⟨congrArg₂ (· + ·) h.1 h.2, h⟩⟩

def evalWord (R : Type*) [CommRing R] : List Bool → Algebra R
  | [] => 1
  | v :: w => A R v * evalWord R w

def wordSum (R : Type*) [CommRing R] (m n : ℕ) : Algebra R :=
  ∑ w ∈ wordsOfCounts m n, evalWord R w

abbrev Weight := Poly ℚ

def weight (w : List Bool) : Weight :=
  Xp ℚ ^ w.count false * Yp ℚ ^ w.count true

private theorem weight_cons (v : Bool) (w : List Bool) :
    weight (v :: w) = X v * weight w := by
  cases v <;> simp [weight, pow_succ'] <;> ring

def base : Algebra Weight := Xp ℚ • A Weight false + Yp ℚ • A Weight true

private theorem base_pow (k : ℕ) :
    base ^ k = ∑ w ∈ words k, weight w • evalWord Weight w := by
  induction k with
  | zero => simp [words, weight, evalWord]
  | succ k ih =>
    have hdis : Disjoint ((words k).image (false :: ·)) ((words k).image (true :: ·)) := by
      simp only [Finset.disjoint_left, Finset.mem_image]
      rintro _ ⟨u, _, rfl⟩ ⟨v, _, hv⟩
      cases hv
    simp only [words, Finset.sum_union hdis, pow_succ', ih, Finset.mul_sum]
    rw [Finset.sum_image (by intro x _ y _ h; exact (List.cons.inj h).2),
      Finset.sum_image (by intro x _ y _ h; exact (List.cons.inj h).2), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    simp only [base, add_mul, weight_cons, evalWord, smul_mul_smul_comm]

private def half : Weight := C (1 / 2 : ℚ)

/-- The literal difference operator, with coefficient variables s and t in `Weight`. -/
def difference : Module.End Weight (Poly Weight) :=
  LinearMap.mulLeft Weight (C (Xp ℚ) * Xp Weight + C (Yp ℚ) * Yp Weight) +
    half •
      ((LinearMap.mulLeft Weight (Xp Weight + Yp Weight)).comp
        (Xp ℚ • dx Weight true + Yp ℚ • dx Weight false))

private theorem difference_apply (p : Poly Weight) :
    difference p =
      (C (Xp ℚ) * Xp Weight + C (Yp ℚ) * Yp Weight) * p +
      C half * (Xp Weight + Yp Weight) *
        (C (Xp ℚ) * (shift Weight true p - p) +
          C (Yp ℚ) * (shift Weight false p - p)) := by
  simp [difference, ← C_mul', mul_assoc]

private theorem difference_pow (k : ℕ) :
    (difference ^ k) 1 = normal Weight (base ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' difference, Module.End.mul_apply, ih, difference_apply]
    let p := normal Weight (base ^ k)
    have hleft : normal Weight (base ^ (k + 1)) =
        C (Xp ℚ) * (Xp Weight * p) +
          C (Yp ℚ) * (Yp Weight * p + (Xp Weight + Yp Weight) * (shift Weight false p - p)) := by
      rw [pow_succ' base]
      simp only [base, add_mul, smul_mul_assoc, map_add, map_smul, normal_left,
        left_a, left_b, ← C_mul', p]
    have hright : normal Weight (base ^ (k + 1)) =
        C (Xp ℚ) * (Xp Weight * p + (Xp Weight + Yp Weight) * (shift Weight true p - p)) +
          C (Yp ℚ) * (Yp Weight * p) := by
      rw [pow_succ base]
      simp only [base, mul_add, mul_smul_comm, map_add, map_smul, normal_right,
        right_a, right_b, ← C_mul', p]
    have hhalf : C half + C half = (1 : Poly Weight) := by
      rw [← map_add, ← map_one (C : Weight →+* Poly Weight)]
      rw [half, ← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]
    change _ = normal Weight (base ^ (k + 1))
    calc
      _ = C half * (normal Weight (base ^ (k + 1)) +
          normal Weight (base ^ (k + 1))) := by
        nth_rw 1 [hleft]
        rw [hright]
        linear_combination (-(C (Xp ℚ) * Xp Weight + C (Yp ℚ) * Yp Weight) * p) * hhalf
      _ = normal Weight (base ^ (k + 1)) := by
        rw [← two_mul, ← mul_assoc, mul_two, hhalf, one_mul]

private theorem shift_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Bool) (p : Poly R) :
    MvPolynomial.map f (shift R v p) = shift S v (MvPolynomial.map f p) := by
  have heq : (MvPolynomial.map f).comp (shift R v).toRingHom =
      (shift S v).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [shift]
    · intro w
      by_cases h : w = v <;> simp [h]
  exact congrArg (fun (g : Poly R →+* Poly S) => g p) heq

private theorem normal_word_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (w : List Bool) :
    MvPolynomial.map f (normal R (evalWord R w)) = normal S (evalWord S w) := by
  induction w with
  | nil => simp [evalWord]
  | cons v w ih =>
    cases v <;> simp [evalWord, normal_left, shift_map, ih]

/-- Coefficient extraction in the inner polynomial, leaving X and Y as variables. -/
def extract (m n : ℕ) : Poly Weight →+ Poly ℚ where
  toFun p := AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange (fun c : Weight => c.coeff (exponent m n)) (by simp) p.coeff)
  map_zero' := by
    apply MvPolynomial.ext
    intro e
    rfl
  map_add' p q := by
    apply MvPolynomial.ext
    intro e
    exact (MvPolynomial.coeffAddMonoidHom (exponent m n)).map_add _ _

@[simp] private theorem coeff_extract (m n : ℕ) (p : Poly Weight) (e : Bool →₀ ℕ) :
    (extract m n p).coeff e = (p.coeff e).coeff (exponent m n) := rfl

private theorem extract_weight (m n : ℕ) (w : List Bool) (p : Poly ℚ) :
    extract m n (weight w • MvPolynomial.map C p) =
      if w.count false = m ∧ w.count true = n then p else 0 := by
  have hweight : weight w = monomial (exponent (w.count false) (w.count true)) 1 := by
    rw [monomial_exponent, one_smul]
    rfl
  have heq : exponent (w.count false) (w.count true) = exponent m n ↔
      w.count false = m ∧ w.count true = n := by
    constructor
    · intro h
      exact ⟨by simpa using congrArg (fun e : Bool →₀ ℕ => e false) h,
        by simpa using congrArg (fun e : Bool →₀ ℕ => e true) h⟩
    · rintro ⟨ha, hb⟩
      rw [ha, hb]
  apply MvPolynomial.ext
  intro e
  rw [coeff_extract, ← C_mul', coeff_C_mul, coeff_map,
    mul_comm (weight w), hweight, C_mul_monomial, mul_one, coeff_monomial]
  by_cases h : w.count false = m ∧ w.count true = n
  · rw [ite_eq_left (heq.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (heq.mp h')), ite_eq_right h]
    rfl

/-- A polynomial built solely from shifts, multiplication, iteration and coefficient extraction. -/
def differencePolynomial (m n : ℕ) : Poly ℚ :=
  extract m n ((difference ^ (m + n)) 1)

/-- Every normal-order polynomial of Definition 8.1 is produced by the two differences. -/
private theorem wordSum_difference (m n : ℕ) :
    normal ℚ (wordSum ℚ m n) = differencePolynomial m n := by
  unfold differencePolynomial wordSum
  rw [difference_pow, base_pow, map_sum, map_sum, map_sum]
  simp only [map_smul]
  calc
    _ = ∑ w ∈ wordsOfCounts m n, extract m n (weight w • normal Weight (evalWord Weight w)) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [← normal_word_map (C : ℚ →+* Weight), extract_weight,
        if_pos ((mem_wordsOfCounts m n w).mp hw)]
    _ = _ := Finset.sum_subset
      (fun w hw => (Finset.mem_filter.mp hw).1) (by
        intro w _ hw
        rw [← normal_word_map (C : ℚ →+* Weight), extract_weight,
          if_neg (fun h => hw ((mem_wordsOfCounts m n w).mpr h))])

/-- The integer matrix in Definition 8.1, with row `i` and column `j` counting powers
of `a` and `b` respectively in the ordered basis. -/
def excedanceMatrix (m n : ℕ) : Fin (m + 1) → Fin (n + 1) → ℤ :=
  fun i j => (normal ℤ (wordSum ℤ m n)).coeff (exponent i j)

/-- Apply the averaged difference `m + n` times to one and select the indicated coefficient.
The two inner indices count powers of the weight variables. -/
def differenceEntry (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) : ℚ :=
  (differencePolynomial m n).coeff (exponent i j)

/-- The two forward differences give every entry of the integral excedance matrix. -/
theorem matrix_entry (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (excedanceMatrix m n i j : ℚ) = differenceEntry m n i j := by
  have h : MvPolynomial.map (Int.castRingHom ℚ) (normal ℤ (wordSum ℤ m n)) =
      normal ℚ (wordSum ℚ m n) := by
    simp only [wordSum, map_sum, normal_word_map]
  unfold excedanceMatrix differenceEntry
  rw [← wordSum_difference, ← h, coeff_map]
  rfl

end D5.S3.Combinatorics.Permutation.ExcedanceMatrixDifferences
