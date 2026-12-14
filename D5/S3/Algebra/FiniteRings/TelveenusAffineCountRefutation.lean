/- GID: D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation
   generality: I
   mirror-B: D5/B/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Algebra.QuadraticAlgebra.Basic]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.claim; result=D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.result; claim=D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.claim
   digest: The full linear complete permutation polynomial counts at moduli 5 and 25 refute Conjecture 19. -/

import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum

/-! # Telveenus's linear complete permutation polynomial count

Conjecture 19 of arXiv:2608.09136v2, p. 6, concerns all degree-one
complete permutation polynomials. Over the paper's ring at modulus
`n > 1`, each admissible slope gives `n * n` polynomials through the
independent choice of a constant term. -/

namespace D5.S3.Algebra.FiniteRings.TelveenusAffineCountRefutation

open Polynomial

/-- Coordinates of the paper's subring in the basis `1, t`, where `t = i + j + k`
and `t² = -3`. -/
private abbrev S (n : ℕ) := QuadraticAlgebra (ZMod n) (-3) 0

/-- The counted objects are formal polynomials of degree one whose evaluations,
and whose evaluations after adding `X`, are bijections. -/
private abbrev LinearComplete (R : Type*) [CommRing R] :=
  {f : R[X] // f.natDegree = 1 ∧ Function.Bijective (fun x => f.eval x) ∧
    Function.Bijective (fun x => (f + X).eval x)}

private abbrev AdmissibleSlope (R : Type*) [CommRing R] :=
  {a : R // IsUnit a ∧ IsUnit (a + 1)}

private noncomputable def fullCount (p e : ℕ) : ℕ := Nat.card (LinearComplete (S (p ^ e)))

private noncomputable def slopeCount (n : ℕ) : ℕ := Nat.card (AdmissibleSlope (S n))

/-- The printed proportionality, with a constant for each prime and a signed
exponent so that the printed `e = 0` case is included. -/
def claim : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → ∃ c : ℝ, ∀ e : ℕ,
    (fullCount p e : ℝ) = c * (p : ℝ) ^ (2 * (e : ℤ) - 2)

section Affine

variable {R : Type*} [CommRing R]

private noncomputable def affinePolynomial (a b : R) : R[X] := C a * X + C b

private theorem eval_affinePolynomial (a b x : R) :
    (affinePolynomial a b).eval x = a * x + b := by
  simp only [affinePolynomial, eval_add, eval_C_mul, eval_X, eval_C]

private theorem affinePolynomial_add_X (a b : R) :
    affinePolynomial a b + X = affinePolynomial (a + 1) b := by
  simp only [affinePolynomial, C_add, C_1, add_mul, one_mul]
  ac_rfl

private theorem affine_bijective_iff (a b : R) :
    Function.Bijective (fun x : R => a * x + b) ↔ IsUnit a := by
  rw [IsUnit.isUnit_iff_mulLeft_bijective]
  exact (Equiv.addRight b).bijective.of_comp_iff' (fun x : R => a * x)

private theorem complete_affine_iff (a b : R) :
    (Function.Bijective (fun x => (affinePolynomial a b).eval x) ∧
      Function.Bijective (fun x => (affinePolynomial a b + X).eval x)) ↔
      IsUnit a ∧ IsUnit (a + 1) := by
  rw [affinePolynomial_add_X]
  simp only [eval_affinePolynomial, affine_bijective_iff]

/-- Evaluation at zero determines the constant, and evaluation at one then
determines the slope. -/
private theorem affine_eval_injective :
    Function.Injective (fun q : R × R => fun x : R => q.1 * x + q.2) := by
  intro q r h
  have hzero : q.2 = r.2 := by
    simpa only [mul_zero, zero_add] using congrFun h (0 : R)
  have hone : q.1 + q.2 = r.1 + r.2 := by
    simpa only [mul_one] using congrFun h (1 : R)
  rw [hzero] at hone
  exact Prod.ext (add_right_cancel hone) hzero

/-- Every admissible slope admits every constant, with distinct evaluations
and hence distinct formal polynomials. -/
private noncomputable def affineEquiv [Nontrivial R] :
    AdmissibleSlope R × R ≃ LinearComplete R := by
  let toPoly (q : AdmissibleSlope R × R) : LinearComplete R :=
    ⟨affinePolynomial q.1.1 q.2,
      Polynomial.natDegree_eq_one.mpr ⟨q.1.1, q.1.2.1.ne_zero, q.2, rfl⟩,
      (complete_affine_iff q.1.1 q.2).mpr q.1.2⟩
  refine Equiv.ofBijective toPoly ⟨?_, ?_⟩
  · intro q r h
    have heval : (fun x : R => q.1.1 * x + q.2) = (fun x : R => r.1.1 * x + r.2) := by
      funext x
      simpa only [toPoly, eval_affinePolynomial] using
        congrArg (fun f : LinearComplete R => f.1.eval x) h
    have hc : ((q.1.1, q.2) : R × R) = (r.1.1, r.2) := affine_eval_injective heval
    exact Prod.ext (Subtype.ext (congrArg (Prod.fst : R × R → R) hc))
      (congrArg (Prod.snd : R × R → R) hc)
  · intro f
    obtain ⟨a, _, b, h⟩ := Polynomial.natDegree_eq_one.mp f.2.1
    have hf : affinePolynomial a b = f.1 := h
    have hgood : IsUnit a ∧ IsUnit (a + 1) := (complete_affine_iff a b).mp (by
      rw [hf]
      exact f.2.2)
    exact ⟨(⟨a, hgood⟩, b), Subtype.ext hf⟩

end Affine

private theorem card_S (n : ℕ) [NeZero n] : Nat.card (S n) = n * n := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd (-3 : ZMod n) 0), Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, ZMod.card]

private theorem fullCount_eq_product (p e : ℕ) [NeZero (p ^ e)]
    [Nontrivial (S (p ^ e))] :
    fullCount p e = slopeCount (p ^ e) * ((p ^ e) * (p ^ e)) := by
  unfold fullCount slopeCount
  rw [← Nat.card_congr (affineEquiv (R := S (p ^ e))), Nat.card_prod, card_S]

private def slopeTest (n : ℕ) (z : ZMod n × ZMod n) : Prop :=
  (z.1 * z.1 + 3 * z.2 * z.2).val.gcd n = 1 ∧
    ((z.1 + 1) * (z.1 + 1) + 3 * z.2 * z.2).val.gcd n = 1

private instance (n : ℕ) : DecidablePred (slopeTest n) := fun z => by
  unfold slopeTest
  infer_instance

private theorem isUnit_zmod_iff {n : ℕ} [NeZero n] (z : ZMod n) :
    IsUnit z ↔ z.val.gcd n = 1 := by
  simpa only [ZMod.natCast_zmod_val, Nat.coprime_iff_gcd_eq_one] using
    (ZMod.isUnit_iff_coprime z.val n)

private theorem slopeTest_iff {n : ℕ} [NeZero n] (a : S n) :
    (IsUnit a ∧ IsUnit (a + 1)) ↔ slopeTest n ((QuadraticAlgebra.equivProd (-3) 0) a) := by
  change (IsUnit a ∧ IsUnit (a + 1)) ↔ slopeTest n (a.re, a.im)
  simp only [slopeTest, QuadraticAlgebra.isUnit_iff_norm_isUnit, isUnit_zmod_iff,
    QuadraticAlgebra.norm_def, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, zero_mul, add_zero, neg_mul,
    sub_neg_eq_add]

private def slopeFinset (n : ℕ) [NeZero n] : Finset (ZMod n × ZMod n) :=
  Finset.univ.filter (slopeTest n)

private theorem slopeCount_eq (n : ℕ) [NeZero n] :
    slopeCount n = (slopeFinset n).card := by
  calc
    _ = Nat.card {z : ZMod n × ZMod n // slopeTest n z} :=
      Nat.card_congr ((QuadraticAlgebra.equivProd (-3 : ZMod n) 0).subtypeEquiv slopeTest_iff)
    _ = _ := by
      rw [slopeFinset, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem slopeCount_five : slopeCount 5 = 23 :=
  (slopeCount_eq 5).trans (by decide +kernel)

-- The largest decision filters the 25 × 25 possible slopes.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem slopeCount_twentyFive : slopeCount 25 = 575 :=
  (slopeCount_eq 25).trans (by decide +kernel)

private theorem fullCount_five_one : fullCount 5 1 = 575 := by
  let : Fact (1 < (5 : ℕ) ^ 1) := ⟨by decide⟩
  let : NeZero ((5 : ℕ) ^ 1) := ⟨by decide⟩
  have h := fullCount_eq_product 5 1
  change fullCount 5 1 = slopeCount 5 * (5 * 5) at h
  rw [slopeCount_five] at h
  exact h

private theorem fullCount_five_two : fullCount 5 2 = 359375 := by
  let : Fact (1 < (5 : ℕ) ^ 2) := ⟨by decide⟩
  let : NeZero ((5 : ℕ) ^ 2) := ⟨by decide⟩
  have h := fullCount_eq_product 5 2
  change fullCount 5 2 = slopeCount 25 * (25 * 25) at h
  rw [slopeCount_twentyFive] at h
  exact h

/-- At `p = 5` the full counts at exponents 1 and 2 have ratio 625. -/
theorem result : ¬ claim := by
  intro conjecture
  obtain ⟨c, h⟩ := conjecture 5 Nat.prime_five (by decide)
  have he₁ : 2 * ((1 : ℕ) : ℤ) - 2 = 0 := by decide
  have hc : (575 : ℝ) = c := by
    simpa only [fullCount_five_one, he₁, zpow_zero, mul_one, Nat.cast_ofNat] using h 1
  have he₂ : 2 * ((2 : ℕ) : ℤ) - 2 = ((2 : ℕ) : ℤ) := by decide
  have h₂ := h 2
  rw [fullCount_five_two, ← hc, he₂, zpow_natCast] at h₂
  norm_num at h₂

end D5.S3.Algebra.FiniteRings.TelveenusAffineCountRefutation
