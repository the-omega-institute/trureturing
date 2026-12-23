/- GID: D5/S3/Calculus/DividedPowerJets
   generality: G
   mirror-B: D5/B/S3/Calculus/DividedPowerJets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite jets over a commutative ring read Hasse derivatives, with units and chain rule. -/

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.SetTheory.Cardinal.Finite

/-! Truncated jets of arbitrary order over an arbitrary commutative ring, without division. -/

namespace D5.S3.Calculus.DividedPowerJets

open Polynomial Finset
open scoped Nat

set_option autoImplicit false

/-- Jets of order `n`: tuples of the coefficients in degrees `0, …, n`. -/
@[ext] structure Jet (R : Type*) (n : ℕ) where
  /-- The coefficient in the given degree. -/
  coeff : Fin (n + 1) → R

variable {R : Type*} [CommRing R] {n : ℕ}

namespace Jet

instance : Zero (Jet R n) := ⟨⟨fun _ => 0⟩⟩
instance : One (Jet R n) := ⟨⟨fun i => if (i : ℕ) = 0 then 1 else 0⟩⟩
instance : Add (Jet R n) := ⟨fun a b => ⟨fun i => a.coeff i + b.coeff i⟩⟩
instance : Neg (Jet R n) := ⟨fun a => ⟨fun i => -a.coeff i⟩⟩
instance : Sub (Jet R n) := ⟨fun a b => ⟨fun i => a.coeff i - b.coeff i⟩⟩

/-- The Cauchy product, with the coefficients in degrees above `n` discarded. -/
instance : Mul (Jet R n) := ⟨fun a b => ⟨fun k =>
  ∑ i : Fin (k + 1), a.coeff ⟨i, by omega⟩ * b.coeff ⟨k - i, by omega⟩⟩⟩

instance : SMul R (Jet R n) := ⟨fun r a => ⟨fun i => r * a.coeff i⟩⟩
instance : SMul ℕ (Jet R n) := ⟨fun m a => ⟨fun i => m • a.coeff i⟩⟩
instance : SMul ℤ (Jet R n) := ⟨fun m a => ⟨fun i => m • a.coeff i⟩⟩
instance : Pow (Jet R n) ℕ := ⟨fun a m => npowRec m a⟩
instance : NatCast (Jet R n) := ⟨fun m => ⟨fun i => if (i : ℕ) = 0 then m else 0⟩⟩
instance : IntCast (Jet R n) := ⟨fun m => ⟨fun i => if (i : ℕ) = 0 then m else 0⟩⟩

/-- The nilpotent increment: the jet whose only nonzero entry is a one in degree one. -/
def increment : Jet R n := ⟨fun i => if (i : ℕ) = 1 then 1 else 0⟩

end Jet

open Jet

/-- The polynomial with the entries of a jet as coefficients. -/
private noncomputable def toPoly (a : Jet R n) : R[X] := ∑ i : Fin (n + 1), monomial (i : ℕ) (a.coeff i)

private theorem coeff_toPoly (a : Jet R n) (i : Fin (n + 1)) :
    (toPoly a).coeff i = a.coeff i := by
  simp [toPoly, finsetSum_coeff, coeff_monomial, Fin.val_inj]

/-- The class of a jet in the truncated polynomial ring. -/
private noncomputable def toQuotient (a : Jet R n) :
    R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)} :=
  Ideal.Quotient.mk _ (toPoly a)

private theorem mk_eq_mk_iff {P Q : R[X]} :
    Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (n + 1)}) P = Ideal.Quotient.mk _ Q ↔
      ∀ i : Fin (n + 1), P.coeff i = Q.coeff i := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_pow_dvd_iff, Fin.forall_iff]
  simp only [coeff_sub, sub_eq_zero]

private theorem toQuotient_eq_mk {a : Jet R n} {P : R[X]}
    (h : ∀ i : Fin (n + 1), a.coeff i = P.coeff i) : toQuotient a = Ideal.Quotient.mk _ P :=
  mk_eq_mk_iff.mpr fun i => (coeff_toPoly a i).trans (h i)

private theorem toQuotient_injective : Function.Injective (toQuotient : Jet R n → _) :=
  fun a b h => Jet.ext <| funext fun i => by
    simpa only [coeff_toPoly] using mk_eq_mk_iff.mp h i

/-- The truncated Cauchy product becomes multiplication of residue classes. -/
private theorem toQuotient_mul (a b : Jet R n) :
    toQuotient (a * b) = toQuotient a * toQuotient b := by
  rw [toQuotient, toQuotient, toQuotient, ← map_mul]
  refine toQuotient_eq_mk fun k => ?_
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (toPoly a).coeff i * (toPoly b).coeff j), Finset.sum_range]
  change ∑ i : Fin (k + 1), a.coeff ⟨i, _⟩ * b.coeff ⟨k - i, _⟩ = _
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) < n + 1 := by omega
  have hj : (k : ℕ) - i < n + 1 := by omega
  exact congrArg₂ (· * ·) (coeff_toPoly a ⟨i, hi⟩).symm (coeff_toPoly b ⟨k - i, hj⟩).symm

private theorem toQuotient_one : toQuotient (1 : Jet R n) = 1 :=
  toQuotient_eq_mk (P := 1) fun i => by
    rw [coeff_one]; rfl

private theorem toQuotient_add (a b : Jet R n) :
    toQuotient (a + b) = toQuotient a + toQuotient b :=
  (toQuotient_eq_mk (P := toPoly a + toPoly b) fun i => by
    rw [coeff_add, coeff_toPoly, coeff_toPoly]; rfl).trans (map_add _ _ _)

noncomputable instance : CommRing (Jet R n) :=
  toQuotient_injective.commRing toQuotient
    (toQuotient_eq_mk (P := 0) fun _ => rfl)
    toQuotient_one toQuotient_add toQuotient_mul
    (fun a => (toQuotient_eq_mk (P := -toPoly a) fun i => by
      rw [coeff_neg, coeff_toPoly]; rfl).trans (map_neg _ _))
    (fun a b => (toQuotient_eq_mk (P := toPoly a - toPoly b) fun i => by
      rw [coeff_sub, coeff_toPoly, coeff_toPoly]; rfl).trans (map_sub _ _ _))
    (fun m a => (toQuotient_eq_mk (P := m • toPoly a) fun i => by
      rw [coeff_smul, coeff_toPoly]; rfl).trans (map_nsmul _ _ _))
    (fun m a => (toQuotient_eq_mk (P := m • toPoly a) fun i => by
      rw [coeff_smul, coeff_toPoly]; rfl).trans (map_zsmul _ _ _))
    (fun a m => by
      induction m with
      | zero => exact toQuotient_one.trans (pow_zero _).symm
      | succ m ih =>
        exact (toQuotient_mul _ _).trans ((congrArg (· * _) ih).trans (pow_succ _ _).symm))
    (fun m => (toQuotient_eq_mk (P := (m : R[X])) fun i => by
      rw [← C_eq_natCast, coeff_C]; rfl).trans (map_natCast _ _))
    (fun m => (toQuotient_eq_mk (P := (m : R[X])) fun i => by
      rw [← C_eq_intCast, coeff_C]; rfl).trans (map_intCast _ _))

private theorem toQuotient_const (r : R) :
    toQuotient (⟨fun i => if (i : ℕ) = 0 then r else 0⟩ : Jet R n) =
      Ideal.Quotient.mk _ (C r) :=
  toQuotient_eq_mk fun i => by rw [coeff_C]

/-- Scalars act coordinatewise and embed as constant terms. -/
noncomputable instance : Algebra R (Jet R n) where
  algebraMap :=
    { toFun := fun r => ⟨fun i => if (i : ℕ) = 0 then r else 0⟩
      map_one' := rfl
      map_zero' := Jet.ext <| funext fun i => ite_self 0
      map_add' := fun r s => toQuotient_injective <| by
        refine Eq.trans ?_ (toQuotient_add _ _).symm
        rw [toQuotient_const, toQuotient_const, toQuotient_const, C_add, map_add]
      map_mul' := fun r s => toQuotient_injective <| by
        refine Eq.trans ?_ (toQuotient_mul _ _).symm
        rw [toQuotient_const, toQuotient_const, toQuotient_const, C_mul, map_mul] }
  commutes' := fun _ _ => mul_comm _ _
  smul_def' := fun r a => toQuotient_injective <|
    (toQuotient_eq_mk (P := C r * toPoly a) fun i => by
      rw [coeff_C_mul, coeff_toPoly]; rfl).trans <|
    (map_mul _ _ _).trans <| (congrArg (· * _) (toQuotient_const r).symm).trans
      (toQuotient_mul _ _).symm

private theorem algebraMap_coeff (r : R) (i : Fin (n + 1)) :
    (algebraMap R (Jet R n) r).coeff i = if (i : ℕ) = 0 then r else 0 := rfl

/-- One coefficient, as an additive map. -/
private noncomputable def coeffHom (i : Fin (n + 1)) : Jet R n →+ R where
  toFun a := a.coeff i
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Jet R n) (i : Fin (n + 1)) :
    (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i :=
  map_sum (coeffHom i) f s

/-- The residue-class map as an isomorphism of algebras. -/
private noncomputable def quotientEquiv :
    Jet R n ≃ₐ[R] R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)} :=
  AlgEquiv.ofBijective
    { toFun := toQuotient
      map_one' := toQuotient_one
      map_mul' := toQuotient_mul
      map_zero' := toQuotient_eq_mk (P := 0) fun _ => rfl
      map_add' := toQuotient_add
      commutes' := toQuotient_const }
    ⟨toQuotient_injective, fun q => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨⟨fun i => P.coeff i⟩, toQuotient_eq_mk fun _ => rfl⟩⟩

private theorem quotientEquiv_symm_mk (P : R[X]) :
    (quotientEquiv (R := R) (n := n)).symm (Ideal.Quotient.mk _ P) = ⟨fun i => P.coeff i⟩ :=
  (AlgEquiv.symm_apply_eq _).mpr
    (toQuotient_eq_mk (a := (⟨fun i => P.coeff i⟩ : Jet R n)) fun _ => rfl).symm

/-- Substituting the increment into a polynomial reads its lowest coefficients. -/
private theorem aeval_increment (P : R[X]) (i : Fin (n + 1)) :
    (aeval (increment : Jet R n) P).coeff i = P.coeff i := by
  have h : aeval (increment : Jet R n) =
      (quotientEquiv (R := R) (n := n)).symm.toAlgHom.comp (Ideal.Quotient.mkₐ R _) := by
    refine Polynomial.algHom_ext ?_
    rw [aeval_X]
    refine Eq.symm ((quotientEquiv_symm_mk X).trans (Jet.ext <| funext fun i => ?_))
    change (X : R[X]).coeff i = _
    rw [coeff_X]
    exact if_congr eq_comm rfl rfl
  rw [h]
  exact congrArg (fun a : Jet R n => a.coeff i) (quotientEquiv_symm_mk P)

private theorem increment_pow_coeff (k : ℕ) (i : Fin (n + 1)) :
    ((increment : Jet R n) ^ k).coeff i = if (i : ℕ) = k then 1 else 0 := by
  have h := aeval_increment (n := n) (X ^ k : R[X]) i
  rwa [map_pow, aeval_X, coeff_X_pow] at h

/-- Tuples under the truncated Cauchy product are the truncated polynomial ring: residue classes
correspond to their lowest coefficients, the increment satisfies `increment ^ (n + 1) = 0`, and its
powers up to degree `n` are coordinates. -/
theorem jet_presentation (R : Type*) [CommRing R] (n : ℕ) :
    (∃ e : Jet R n ≃ₐ[R] R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)},
      (∀ a : Jet R n, e a = Ideal.Quotient.mk _ (∑ i, C (a.coeff i) * X ^ (i : ℕ))) ∧
      ∀ (P : R[X]) (i : Fin (n + 1)), (e.symm (Ideal.Quotient.mk _ P)).coeff i = P.coeff i) ∧
    (increment : Jet R n) ^ (n + 1) = 0 ∧
    ∀ a : Jet R n, a = ∑ i, a.coeff i • increment ^ (i : ℕ) := by
  refine ⟨⟨quotientEquiv, fun a => ?_, fun P i => ?_⟩,
    Jet.ext <| funext fun i => ?_, fun a => Jet.ext <| funext fun i => ?_⟩
  · simp only [C_mul_X_pow_eq_monomial]; rfl
  · rw [quotientEquiv_symm_mk]
  · rw [increment_pow_coeff, ite_eq_right (by omega)]; rfl
  · rw [sum_coeff]
    change _ = ∑ j, a.coeff j * (increment ^ (j : ℕ)).coeff i
    simp [increment_pow_coeff, Fin.val_inj]

/-- The powers of a jet without constant term start in the degree of the exponent. -/
private theorem pow_coeff_eq_zero {d : Jet R n} (hd : d.coeff 0 = 0) (j : ℕ) :
    ∀ k : Fin (n + 1), (k : ℕ) < j → (d ^ j).coeff k = 0 := by
  induction j with
  | zero => intro k hk; omega
  | succ j ih =>
    intro k hk
    rw [pow_succ']
    change ∑ i : Fin (k + 1), d.coeff ⟨i, _⟩ * (d ^ j).coeff ⟨k - i, _⟩ = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · have : (⟨i, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext h
      rw [this, hd, zero_mul]
    · rw [ih _ (by simp only; omega), mul_zero]

/-- Substituting an arbitrary jet: the coefficient of degree `k` involves exactly the Hasse
derivatives of orders at most `k`, at the constant term, and powers of the nilpotent part. -/
theorem aeval_jet (P : R[X]) (v : Jet R n) (k : Fin (n + 1)) :
    (aeval v P).coeff k = ∑ j ∈ range (k + 1), (hasseDeriv j P).eval (v.coeff 0) *
      ((v - algebraMap R (Jet R n) (v.coeff 0)) ^ j).coeff k := by
  set d := v - algebraMap R (Jet R n) (v.coeff 0) with hd
  have hd0 : d.coeff 0 = 0 := sub_self (v.coeff 0)
  have h : aeval v P = aeval d (taylor (v.coeff 0) P) := by
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, hd, sub_add_cancel]
  rw [h, aeval_eq_sum_range' (n := max ((taylor (v.coeff 0) P).natDegree + 1) (k + 1))
    (by omega), sum_coeff]
  change ∑ j ∈ _, (taylor (v.coeff 0) P).coeff j * (d ^ j).coeff k = _
  simp only [taylor_coeff]
  refine (Finset.sum_subset (range_mono (le_max_right _ _)) fun j _ hj => ?_).symm
  rw [pow_coeff_eq_zero hd0 j k (by rw [mem_range] at hj; omega), mul_zero]

/-- Substituting `x + increment` reads the value and all Hasse derivatives of orders at most `n`. -/
theorem aeval_add_increment (P : R[X]) (x : R) (k : Fin (n + 1)) :
    (aeval (algebraMap R (Jet R n) x + increment) P).coeff k = (hasseDeriv k P).eval x := by
  have h : aeval (algebraMap R (Jet R n) x + increment) P = aeval (increment : Jet R n) (taylor x P) := by
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, add_comm]
  rw [h, aeval_increment, taylor_coeff]

/-- The chain rule of every order for Hasse derivatives, over every commutative ring: the inner
polynomial enters through the powers of its increment `∑ i ∈ [1, k], Q^[i] T ^ i`. -/
theorem hasseDeriv_comp_eq_sum (P Q : R[X]) (k : ℕ) :
    hasseDeriv k (P.comp Q) = ∑ j ∈ range (k + 1), (hasseDeriv j P).comp Q *
      ((∑ i ∈ Icc 1 k, monomial i (hasseDeriv i Q) : R[X][X]) ^ j).coeff k := by
  set S : R[X][X] := ∑ i ∈ Icc 1 k, monomial i (hasseDeriv i Q)
  set v : Jet R[X] k := algebraMap R[X] (Jet R[X] k) X + increment
  have hX (F : R[X]) : (F.map C).eval X = F := by rw [eval_map, eval₂_C_X]
  have hw (i : Fin (k + 1)) : (aeval v (Q.map C)).coeff i = hasseDeriv i Q := by
    rw [aeval_add_increment, hasseDeriv_map, hX]
  have hw0 : (aeval v (Q.map C)).coeff 0 = Q := (hw 0).trans (hasseDeriv_zero' Q)
  have hS : aeval v (Q.map C) - algebraMap R[X] (Jet R[X] k) Q = aeval increment S := by
    refine Jet.ext <| funext fun i => ?_
    rw [aeval_increment]
    change (aeval v (Q.map C)).coeff i - (if (i : ℕ) = 0 then Q else 0) = _
    rw [hw, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_Icc]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · simp [h]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), sub_zero]
  have h := aeval_add_increment (R := R[X]) (n := k) ((P.comp Q).map C) X (Fin.last k)
  rw [hasseDeriv_map, hX, map_comp, aeval_comp, aeval_jet, hw0, hS] at h
  rw [← Fin.val_last k, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_pow, aeval_increment, hasseDeriv_map, eval_map]
  rfl

/-- The ordinary derivative of order `k` determines the Hasse derivative of order `k` exactly when
`k!` is not a zero divisor. -/
theorem iterate_derivative_determines_hasseDeriv_iff (R : Type*) [CommRing R] (k : ℕ) :
    (∀ P Q : R[X], derivative^[k] P = derivative^[k] Q → hasseDeriv k P = hasseDeriv k Q) ↔
      ∀ r : R, (k ! : R) * r = 0 → r = 0 := by
  have hk (P : R[X]) : derivative^[k] P = k ! • hasseDeriv k P :=
    (congrFun (factorial_smul_hasseDeriv k) P).symm
  constructor
  · intro h r hr
    have := h (monomial k r) 0 (by
      rw [hk, hk, map_zero, smul_zero, hasseDeriv_monomial, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_self, smul_monomial, nsmul_eq_mul, hr, map_zero])
    rwa [map_zero, hasseDeriv_monomial, Nat.choose_self, Nat.cast_one, one_mul,
      monomial_eq_zero_iff] at this
  · intro h P Q hPQ
    rw [hk, hk] at hPQ
    ext i
    refine sub_eq_zero.mp (h _ ?_)
    have := congrArg (fun F : R[X] => F.coeff i) hPQ
    simp only [coeff_smul] at this
    rw [nsmul_eq_mul, nsmul_eq_mul] at this
    rw [mul_sub, this, sub_self]

/-- The explicit inverse of a jet: only the constant term has to be inverted. -/
theorem mul_inverse_formula (a : Jet R n) {u : R} (hu : u * a.coeff 0 = 1) :
    a * (u • ∑ j ∈ range (n + 1),
      (-(u • (a - algebraMap R (Jet R n) (a.coeff 0)))) ^ j) = 1 := by
  set d := -(u • (a - algebraMap R (Jet R n) (a.coeff 0))) with hd
  have hd0 : d.coeff 0 = 0 := by
    change -(u * (a.coeff 0 - a.coeff 0)) = 0
    simp
  have hua : u • a = 1 - d := by
    rw [hd, smul_sub, ← algebraMap_smul (Jet R n) u (algebraMap R (Jet R n) _), smul_eq_mul,
      ← map_mul, hu, map_one]
    ring
  rw [mul_smul_comm, ← smul_mul_assoc, hua, mul_neg_geom_sum]
  have : d ^ (n + 1) = 0 := Jet.ext <| funext fun k => pow_coeff_eq_zero hd0 _ k k.isLt
  rw [this, sub_zero]

/-- The constant term, as a ring homomorphism. -/
private noncomputable def constHom : Jet R n →+* R where
  toFun a := a.coeff 0
  map_one' := rfl
  map_mul' a b := by
    change ∑ i : Fin (0 + 1), a.coeff ⟨i, _⟩ * b.coeff ⟨0 - i, _⟩ = _
    simp
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A jet is a unit exactly when its constant term is. -/
theorem isUnit_iff_isUnit_coeff_zero (a : Jet R n) : IsUnit a ↔ IsUnit (a.coeff 0) :=
  ⟨fun h => h.map constHom, fun h => by
    obtain ⟨u, hu⟩ := h.exists_left_inv
    exact IsUnit.of_mul_eq_one _ (mul_inverse_formula a hu)⟩

/-- Units of the jet ring correspond to a unit constant term and free higher coefficients. No
finiteness is assumed; for infinite rings the cardinalities are those of `Nat.card`. -/
theorem card_units (R : Type*) [CommRing R] (n : ℕ) :
    Nat.card (Jet R n)ˣ = Nat.card Rˣ * Nat.card R ^ n := by
  let f : (Jet R n)ˣ → Rˣ × (Fin n → R) := fun a =>
    (Units.map constHom.toMonoidHom a, fun i => (a : Jet R n).coeff i.succ)
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      refine Units.ext <| Jet.ext <| funext fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact congrArg Units.val (congrArg Prod.fst hab)
      · exact congrFun (congrArg Prod.snd hab) j
    · rintro ⟨u, t⟩
      have h : IsUnit (⟨Fin.cons (u : R) t⟩ : Jet R n) :=
        (isUnit_iff_isUnit_coeff_zero _).mpr u.isUnit
      exact ⟨h.unit, Prod.ext (Units.ext rfl) (funext fun i => rfl)⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_fun, Nat.card_fin]

end D5.S3.Calculus.DividedPowerJets
