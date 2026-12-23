/- GID: D5/S3/Calculus/DividedPowerJets
   generality: G
   mirror-B: D5/B/S3/Calculus/DividedPowerJets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite jets read Hasse derivatives and their chain rule; units of truncated polynomials. -/

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.SetTheory.Cardinal.Finite

/-! Truncated jets of arbitrary order over commutative semirings, without division. -/

namespace D5.S3.Calculus.DividedPowerJets

open Polynomial Finset

set_option autoImplicit false

/-- Jets of order `n`: tuples of the coefficients in degrees `0, …, n`. -/
@[ext] structure Jet (R : Type*) (n : ℕ) where
  /-- The coefficient in the given degree. -/
  coeff : Fin (n + 1) → R

namespace Jet

variable {R : Type*} [CommSemiring R] {n : ℕ}

instance : Zero (Jet R n) := ⟨⟨fun _ => 0⟩⟩
instance : One (Jet R n) := ⟨⟨fun i => if (i : ℕ) = 0 then 1 else 0⟩⟩
instance : Add (Jet R n) := ⟨fun a b => ⟨fun i => a.coeff i + b.coeff i⟩⟩

/-- The Cauchy product, with the coefficients in degrees above `n` discarded. -/
instance : Mul (Jet R n) := ⟨fun a b => ⟨fun k =>
  ∑ i : Fin (k + 1), a.coeff ⟨i, by omega⟩ * b.coeff ⟨k - i, by omega⟩⟩⟩

instance : SMul R (Jet R n) := ⟨fun r a => ⟨fun i => r * a.coeff i⟩⟩
instance : SMul ℕ (Jet R n) := ⟨fun m a => ⟨fun i => m • a.coeff i⟩⟩
instance : Pow (Jet R n) ℕ := ⟨fun a m => npowRec m a⟩
instance : NatCast (Jet R n) := ⟨fun m => ⟨fun i => if (i : ℕ) = 0 then m else 0⟩⟩

/-- The nilpotent increment: it has a one in degree one and zeros elsewhere, and is zero when
`n = 0`. -/
def increment : Jet R n := ⟨fun i => if (i : ℕ) = 1 then 1 else 0⟩

end Jet

open Jet

section Semiring

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The coefficients of a polynomial in degrees at most `n`. -/
private def truncate (P : R[X]) : Jet R n := ⟨fun i => P.coeff i⟩

private theorem truncate_surjective : Function.Surjective (truncate : R[X] → Jet R n) := fun a =>
  ⟨∑ i : Fin (n + 1), monomial (i : ℕ) (a.coeff i), Jet.ext <| funext fun i => by
    simp [truncate, finsetSum_coeff, coeff_monomial, Fin.val_inj]⟩

private theorem truncate_one : truncate (1 : R[X]) = (1 : Jet R n) :=
  Jet.ext <| funext fun _ => coeff_one

private theorem truncate_add (P Q : R[X]) :
    truncate (P + Q) = (truncate P + truncate Q : Jet R n) :=
  Jet.ext <| funext fun _ => coeff_add _ _ _

private theorem truncate_mul (P Q : R[X]) :
    truncate (P * Q) = (truncate P * truncate Q : Jet R n) :=
  Jet.ext <| funext fun k => by
    change (P * Q).coeff k = ∑ i : Fin (k + 1), P.coeff i * Q.coeff (k - i)
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j),
      Finset.sum_range]

private theorem truncate_C (r : R) :
    truncate (C r) = (⟨fun i => if (i : ℕ) = 0 then r else 0⟩ : Jet R n) :=
  Jet.ext <| funext fun _ => coeff_C

noncomputable instance : CommSemiring (Jet R n) :=
  truncate_surjective.commSemiring truncate rfl truncate_one truncate_add truncate_mul
    (fun _ _ => Jet.ext <| funext fun _ => coeff_smul _ _ _)
    (fun P m => by
      induction m with
      | zero => exact (congrArg truncate (pow_zero P)).trans truncate_one
      | succ m ih =>
        exact (congrArg truncate (pow_succ P m)).trans
          ((truncate_mul _ _).trans (congrArg (· * _) ih)))
    (fun m => (congrArg truncate (C_eq_natCast m).symm).trans (truncate_C _))

/-- Scalars act coordinatewise and embed as constant terms. -/
noncomputable instance : Algebra R (Jet R n) where
  algebraMap :=
    { toFun := fun r => ⟨fun i => if (i : ℕ) = 0 then r else 0⟩
      map_one' := rfl
      map_zero' := Jet.ext <| funext fun _ => ite_self 0
      map_add' := fun r s => by
        rw [← truncate_C, ← truncate_C, ← truncate_C, C_add]; exact truncate_add _ _
      map_mul' := fun r s => by
        rw [← truncate_C, ← truncate_C, ← truncate_C, C_mul]; exact truncate_mul _ _ }
  commutes' := fun _ _ => mul_comm _ _
  smul_def' := fun r a => by
    obtain ⟨P, rfl⟩ := truncate_surjective a
    refine Eq.trans ?_ ((truncate_mul (C r) P).trans (congrArg (· * _) (truncate_C r)))
    exact Jet.ext <| funext fun _ => (coeff_C_mul _).symm

/-- One coefficient, as an additive map. -/
private noncomputable def coeffHom (i : Fin (n + 1)) : Jet R n →+ R where
  toFun a := a.coeff i
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Jet R n) (i : Fin (n + 1)) :
    (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i :=
  map_sum (coeffHom i) f s

/-- Truncation, as an algebra homomorphism. -/
private noncomputable def truncateHom : R[X] →ₐ[R] Jet R n where
  toFun := truncate
  map_one' := truncate_one
  map_mul' := truncate_mul
  map_zero' := rfl
  map_add' := truncate_add
  commutes' := truncate_C

private theorem aeval_increment_eq_truncate :
    aeval (increment : Jet R n) = (truncateHom : R[X] →ₐ[R] Jet R n) :=
  Polynomial.algHom_ext <| (aeval_X _).trans <| Jet.ext <| funext fun _ =>
    (coeff_X.trans (if_congr eq_comm rfl rfl)).symm

/-- Substituting the increment into a polynomial reads its coefficients of degrees at most `n`. -/
theorem aeval_increment (P : R[X]) (i : Fin (n + 1)) :
    (aeval (increment : Jet R n) P).coeff i = P.coeff i :=
  congrArg (fun f : R[X] →ₐ[R] Jet R n => (f P).coeff i) aeval_increment_eq_truncate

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

/-- Substituting a jet with constant term `r` and higher part `d`: the coefficient of degree `k`
involves only the Hasse derivatives of orders at most `k` at `r`. -/
theorem aeval_jet (P : R[X]) (r : R) {d : Jet R n} (hd : d.coeff 0 = 0) (k : Fin (n + 1)) :
    (aeval (algebraMap R (Jet R n) r + d) P).coeff k =
      ∑ j ∈ range (k + 1), (hasseDeriv j P).eval r * (d ^ j).coeff k := by
  have h : aeval (algebraMap R (Jet R n) r + d) P = aeval d (taylor r P) := by
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, add_comm]
  rw [h, aeval_eq_sum_range' (n := max ((taylor r P).natDegree + 1) (k + 1)) (by omega), sum_coeff]
  change ∑ j ∈ _, (taylor r P).coeff j * (d ^ j).coeff k = _
  simp only [taylor_coeff]
  refine (Finset.sum_subset (range_mono (le_max_right _ _)) fun j _ hj => ?_).symm
  rw [pow_coeff_eq_zero hd j k (by rw [mem_range] at hj; omega), mul_zero]

/-- Substituting `x + increment` reads the value and all Hasse derivatives of orders at most
`n`. -/
theorem aeval_add_increment (P : R[X]) (x : R) (k : Fin (n + 1)) :
    (aeval (algebraMap R (Jet R n) x + increment) P).coeff k = (hasseDeriv k P).eval x := by
  have h : aeval (algebraMap R (Jet R n) x + increment) P =
      aeval (increment : Jet R n) (taylor x P) := by
    rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, add_comm]
  rw [h, aeval_increment, taylor_coeff]

/-- The chain rule of every order for Hasse derivatives, over every commutative semiring: the inner
polynomial enters through the powers of its increment `∑ i ∈ [1, k], Q^[i] T ^ i`. -/
theorem hasseDeriv_comp_eq_sum (P Q : R[X]) (k : ℕ) :
    hasseDeriv k (P.comp Q) = ∑ j ∈ range (k + 1), (hasseDeriv j P).comp Q *
      ((∑ i ∈ Icc 1 k, monomial i (hasseDeriv i Q) : R[X][X]) ^ j).coeff k := by
  set S : R[X][X] := ∑ i ∈ Icc 1 k, monomial i (hasseDeriv i Q) with hS
  have hX (F : R[X]) : (F.map C).eval X = F := by rw [eval_map, eval₂_C_X]
  have hSc (i : ℕ) : S.coeff i = if i ∈ Icc 1 k then hasseDeriv i Q else 0 := by
    simp only [hS, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  have hQ : aeval (algebraMap R[X] (Jet R[X] k) X + increment) (Q.map C) =
      algebraMap R[X] (Jet R[X] k) Q + aeval increment S := by
    refine Jet.ext <| funext fun i => ?_
    rw [aeval_add_increment, hasseDeriv_map, hX]
    change _ = (if (i : ℕ) = 0 then Q else 0) + (aeval increment S).coeff i
    rw [aeval_increment, hSc]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · simp [h]
    · rw [ite_eq_right (by omega), ite_eq_left (by rw [mem_Icc]; omega), zero_add]
  have hd : (aeval (increment : Jet R[X] k) S).coeff 0 = 0 := by
    rw [aeval_increment, hSc]; simp
  have h := aeval_add_increment (R := R[X]) (n := k) ((P.comp Q).map C) X (Fin.last k)
  rw [hasseDeriv_map, hX, map_comp, aeval_comp, hQ, aeval_jet _ _ hd] at h
  rw [← Fin.val_last k, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_pow, aeval_increment, hasseDeriv_map, eval_map]
  rfl

end Semiring

section Ring

variable {R : Type*} [CommRing R] {n : ℕ}

instance : Neg (Jet R n) := ⟨fun a => ⟨fun i => -a.coeff i⟩⟩
instance : Sub (Jet R n) := ⟨fun a b => ⟨fun i => a.coeff i - b.coeff i⟩⟩

noncomputable instance : CommRing (Jet R n) where
  sub_eq_add_neg _ _ := Jet.ext <| funext fun _ => sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel _ := Jet.ext <| funext fun _ => neg_add_cancel _

/-- Jets of order `n` are the truncated polynomial ring `R[X] / (X ^ (n + 1))`: a jet corresponds
to the class of the polynomial with its entries, and a class to the lowest coefficients of any
representative. -/
theorem jet_presentation (R : Type*) [CommRing R] (n : ℕ) :
    ∃ e : Jet R n ≃ₐ[R] R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)},
      (∀ a : Jet R n, e a = Ideal.Quotient.mk _ (∑ i, C (a.coeff i) * X ^ (i : ℕ))) ∧
      ∀ (P : R[X]) (i : Fin (n + 1)), (e.symm (Ideal.Quotient.mk _ P)).coeff i = P.coeff i := by
  have hs : Function.Surjective (aeval (increment : Jet R n) : R[X] →ₐ[R] Jet R n) := by
    rw [aeval_increment_eq_truncate]; exact truncate_surjective
  have hk : Ideal.span {(X : R[X]) ^ (n + 1)} =
      RingHom.ker (aeval (increment : Jet R n) : R[X] →ₐ[R] Jet R n) := by
    ext P
    rw [Ideal.mem_span_singleton, X_pow_dvd_iff, RingHom.mem_ker, Jet.ext_iff, funext_iff,
      Fin.forall_iff]
    exact forall₂_congr fun i hi => by rw [aeval_increment]; rfl
  let e := (Ideal.quotientEquivAlgOfEq R hk).trans (Ideal.quotientKerAlgEquivOfSurjective hs)
  have he (P : R[X]) (i : Fin (n + 1)) : (e (Ideal.Quotient.mk _ P)).coeff i = P.coeff i :=
    aeval_increment P i
  refine ⟨e.symm, fun a => ?_, he⟩
  rw [AlgEquiv.symm_apply_eq]
  refine Jet.ext <| funext fun i => ?_
  rw [he]
  simp [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj]

/-- Let `s` be a set-theoretic section of a ring homomorphism `f`. The map
`u ↦ (f u, u - s (f u))` is a bijection from the units of the source onto pairs of a unit of the
target and an element of the kernel exactly when `f` reflects units. -/
theorem exists_units_equiv_prod_ker_iff {S T : Type*} [Ring S] [Ring T] (f : S →+* T) (s : T → S)
    (hs : Function.RightInverse s f) :
    (∃ e : Sˣ ≃ Tˣ × RingHom.ker f, ∀ u : Sˣ,
      ((e u).1 : T) = f u ∧ ((e u).2 : S) = u - s (f u)) ↔ IsLocalHom f := by
  have hker (a : S) : a - s (f a) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, hs, sub_self]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨fun a ha => ?_⟩
    obtain ⟨u, hu⟩ := e.surjective (ha.unit, ⟨a - s (f a), hker a⟩)
    have h := he u
    rw [hu] at h
    have h1 : f a = f u := h.1
    have h2 : a - s (f a) = u - s (f u) := h.2
    rw [h1, sub_left_inj] at h2
    exact h2 ▸ u.isUnit
  · intro _
    refine ⟨Equiv.ofBijective (fun u => (Units.map f.toMonoidHom u, ⟨u - s (f u), hker u⟩))
      ⟨fun u v h => ?_, fun ⟨t, x⟩ => ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
    · have h1 : f u = f v := congrArg (fun p => (p.1 : T)) h
      have h2 : (u : S) - s (f u) = v - s (f v) := congrArg (fun p => (p.2 : S)) h
      rw [h1, sub_left_inj] at h2
      exact Units.ext h2
    · have hf : f (s t + x) = t := by rw [map_add, hs, RingHom.mem_ker.mp x.2, add_zero]
      have hu : IsUnit (s t + x) := IsUnit.of_map f _ (by rw [hf]; exact t.isUnit)
      refine ⟨hu.unit, Prod.ext (Units.ext hf) (Subtype.ext ?_)⟩
      change s t + x - s (f (s t + x)) = x
      rw [hf, add_sub_cancel_left]

/-- The constant term, as a ring homomorphism. -/
private noncomputable def constHom : Jet R n →+* R where
  toFun a := a.coeff 0
  map_one' := rfl
  map_mul' a b := by
    change ∑ i : Fin (0 + 1), a.coeff ⟨i, _⟩ * b.coeff ⟨0 - i, _⟩ = _
    simp
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The units of the jet ring are the jets with a unit constant term and arbitrary coefficients in
degrees `1, …, n`. -/
theorem jet_units_equiv (R : Type*) [CommRing R] (n : ℕ) :
    ∃ e : (Jet R n)ˣ ≃ Rˣ × (Fin n → R), ∀ u : (Jet R n)ˣ,
      ((e u).1 : R) = (u : Jet R n).coeff 0 ∧
        ∀ i : Fin n, (e u).2 i = (u : Jet R n).coeff i.succ := by
  have hs : Function.RightInverse (algebraMap R (Jet R n)) constHom := fun r => rfl
  have hl : IsLocalHom (constHom : Jet R n →+* R) := ⟨fun a ha => by
    have hd : IsNilpotent (a - algebraMap R (Jet R n) (a.coeff 0)) :=
      ⟨n + 1, Jet.ext <| funext fun k => pow_coeff_eq_zero (sub_self (a.coeff 0)) _ k k.isLt⟩
    have h := hd.isUnit_add_left_of_commute (ha.map (algebraMap R (Jet R n))) (Commute.all _ _)
    change IsUnit (algebraMap R (Jet R n) (a.coeff 0) + _) at h
    rwa [add_sub_cancel] at h⟩
  obtain ⟨e, he⟩ := (exists_units_equiv_prod_ker_iff (constHom : Jet R n →+* R) _ hs).mpr hl
  let g : RingHom.ker (constHom : Jet R n →+* R) ≃ (Fin n → R) :=
    { toFun := fun d i => (d : Jet R n).coeff i.succ
      invFun := fun t => ⟨⟨Fin.cons 0 t⟩, rfl⟩
      left_inv := fun d => Subtype.ext <| Jet.ext <| funext fun i =>
        Fin.cases (RingHom.mem_ker.mp d.2).symm (fun _ => rfl) i
      right_inv := fun t => rfl }
  refine ⟨e.trans (Equiv.prodCongr (Equiv.refl _) g), fun u => ⟨(he u).1, fun i => ?_⟩⟩
  change ((e u).2 : Jet R n).coeff i.succ = _
  rw [(he u).2]
  exact sub_zero _

/-- The units of `R[X] / (X ^ (n + 1))`, over every commutative ring, in the coefficients of any
representative; hence their number. For infinite `R` and positive `n` both cardinalities are
zero. -/
theorem truncated_polynomial_units (R : Type*) [CommRing R] (n : ℕ) :
    (∃ e : (R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)})ˣ ≃ Rˣ × (Fin n → R),
      ∀ (u : (R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)})ˣ) (P : R[X]),
        Ideal.Quotient.mk _ P = (u : R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)}) →
          ((e u).1 : R) = P.coeff 0 ∧ ∀ i : Fin n, (e u).2 i = P.coeff (i + 1)) ∧
    Nat.card (R[X] ⧸ Ideal.span {(X : R[X]) ^ (n + 1)})ˣ = Nat.card Rˣ * Nat.card R ^ n := by
  obtain ⟨φ, -, hφ⟩ := jet_presentation R n
  obtain ⟨e, he⟩ := jet_units_equiv R n
  let g := (Units.mapEquiv φ.symm.toMulEquiv).toEquiv.trans e
  refine ⟨⟨g, fun u P hP => ?_⟩, ?_⟩
  · have h (i : Fin (n + 1)) : (φ.symm u).coeff i = P.coeff i := by rw [← hP, hφ]
    have hu := he (Units.mapEquiv φ.symm.toMulEquiv u)
    exact ⟨hu.1.trans (h 0), fun i => (hu.2 i).trans (h i.succ)⟩
  · rw [Nat.card_congr g, Nat.card_prod, Nat.card_fun, Nat.card_fin]

end Ring

end D5.S3.Calculus.DividedPowerJets
