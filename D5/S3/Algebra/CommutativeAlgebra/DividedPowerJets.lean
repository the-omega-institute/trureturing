/- GID: D5/S3/Algebra/CommutativeAlgebra/DividedPowerJets
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/DividedPowerJets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite jets read Hasse derivatives and their chain rule. -/

import Mathlib.Algebra.Polynomial.Taylor

/-! Truncated jets of arbitrary order over commutative semirings, without division. -/

namespace D5.S3.Algebra.CommutativeAlgebra.DividedPowerJets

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

end D5.S3.Algebra.CommutativeAlgebra.DividedPowerJets
