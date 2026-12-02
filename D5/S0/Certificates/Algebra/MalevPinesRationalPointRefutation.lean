/- GID: D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation
   generality: G
   mirror-B: D5/B/S0/Certificates/Algebra/MalevPinesRationalPointRefutation
   mirror-E: none(waiver:noncomputational)
   anchors: [mathlib/module/Mathlib.Algebra.MvPolynomial.Eval, mathlib/module/Mathlib.RingTheory.Spectrum.Prime.Topology]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.claim; result=D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.result; claim=D5/S0/Certificates/Algebra/MalevPinesRationalPointRefutation.claim
   digest: The RPS square map over ZMod 7 has a proper rational-point Zariski closure. -/

/- proof_shape: result: content
   admission_basis: open-problem-resolution (issue #37305)
   escape_witness: The square range lies in a trace-polynomial zero set excluding 3R.
   Direct frozen dependencies: none. -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The rational-point reading of Malev and Pines, arXiv:2006.04517v1,
§§2 and 7, Conjecture 13, and Chebyshevskii Sbornik 21(4), Conjecture 3. -/

namespace D5.S0.Certificates.Algebra.MalevPinesRationalPointRefutation

open scoped BigOperators
open MvPolynomial

/-- The free coordinate space in basis order `(1, P, R, S)`. -/
abbrev Points (F : Type*) := Fin 4 → F

/-- The four coordinate basis vectors. -/
def basisVector {F : Type*} [Zero F] [One F] (i : Fin 4) : Points F :=
  fun j => if j = i then 1 else 0

/-- The source multiplication table in basis order `(1, P, R, S)`. -/
def basisProduct : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 1, 1, 3], ![2, 1, 2, 2], ![3, 3, 2, 3]]

/-- The coordinate formula for the bilinear extension of the RPS table. -/
def product {F : Type*} [CommRing F] (x y : Points F) : Points F :=
  ![x 0 * y 0,
    x 0 * y 1 + x 1 * y 0 + x 1 * y 1 + x 1 * y 2 + x 2 * y 1,
    x 0 * y 2 + x 2 * y 0 + x 2 * y 2 + x 2 * y 3 + x 3 * y 2,
    x 0 * y 3 + x 3 * y 0 + x 3 * y 3 + x 1 * y 3 + x 3 * y 1]

section Algebra

variable {F : Type*} [CommRing F]

example (i j : Fin 4) :
    product (basisVector (F := F) i) (basisVector j) = basisVector (basisProduct i j) := by
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [product, basisVector, basisProduct]

example (x : Points F) : product (basisVector 0) x = x ∧ product x (basisVector 0) = x := by
  constructor <;> ext i <;> fin_cases i <;> simp [product, basisVector]

example (x y : Points F) : product x y = product y x := by
  ext i
  fin_cases i <;> simp [product] <;> ring

example (x y z : Points F) :
    product (x + y) z = product x z + product y z ∧
      product x (y + z) = product x y + product x z := by
  constructor <;> ext i <;> fin_cases i <;> simp [product] <;> ring

example (a : F) (x y : Points F) :
    product (a • x) y = a • product x y ∧ product x (a • y) = a • product x y := by
  constructor <;> ext i <;> fin_cases i <;> simp [product, smul_eq_mul] <;> ring

example [Nontrivial F] :
    product (product (basisVector (F := F) 1) (basisVector 2)) (basisVector 3) ≠
      product (basisVector 1) (product (basisVector 2) (basisVector 3)) := by
  intro h
  have h₁ := congrFun h 1
  simp [product, basisVector] at h₁

/-- The sum of the four source coordinates. -/
def trace (x : Points F) : F := ∑ i, x i

private theorem trace_product (x y : Points F) :
    trace (product x y) = trace x * trace y := by
  simp [trace, Fin.sum_univ_succ, product]
  ring

end Algebra

/-- Bracketed one-variable monomials. Evaluation respects interchange of the factors
at each multiplication node because the coordinate product is commutative. -/
inductive Monomial
  | var
  | mul (left right : Monomial)
  deriving DecidableEq

/-- Total degree counts variable occurrences. -/
def Monomial.degree : Monomial → ℕ
  | .var => 1
  | .mul left right => left.degree + right.degree

/-- Evaluate according to the binary brackets. -/
def Monomial.evalMonomial {F : Type*} [CommRing F] (x : Points F) : Monomial → Points F
  | .var => x
  | .mul left right => product (left.evalMonomial x) (right.evalMonomial x)

/-- A finite coefficient combination of bracketed monomials. -/
abbrev BracketedPolynomial (F : Type*) [Zero F] := Monomial →₀ F

/-- Evaluate the finite scalar combination at a rational point. -/
noncomputable def evaluate {F : Type*} [CommRing F] (p : BracketedPolynomial F)
    (x : Points F) : Points F :=
  p.sum fun m c => c • m.evalMonomial x

/-- Homogeneity imposes one common degree on the support. -/
def Homogeneous {F : Type*} [Zero F] (p : BracketedPolynomial F) (d : ℕ) : Prop :=
  ∀ m ∈ p.support, m.degree = d

/-- The sum of the coefficients of the original bracketed polynomial. -/
noncomputable def coefficientSum {F : Type*} [CommRing F] (p : BracketedPolynomial F) : F :=
  p.sum fun _ c => c

/-- A coordinate point determines the prime ideal given by the kernel of evaluation. -/
noncomputable def pointToPrime {F : Type*} [Field F] (x : Points F) :
    PrimeSpectrum (MvPolynomial (Fin 4) F) :=
  ⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime _⟩

/-- The rational-point Zariski topology is induced from the prime spectrum. -/
@[instance_reducible]
noncomputable def rationalZariski (F : Type*) [Field F] : TopologicalSpace (Points F) :=
  TopologicalSpace.induced pointToPrime inferInstance

/-- The rational common zero set of a family of coordinate polynomials. -/
def zeroSet {F : Type*} [Field F] (s : Set (MvPolynomial (Fin 4) F)) : Set (Points F) :=
  {x | ∀ p ∈ s, MvPolynomial.eval x p = 0}

private theorem preimage_zeroLocus {F : Type*} [Field F] (s : Set (MvPolynomial (Fin 4) F)) :
    pointToPrime ⁻¹' PrimeSpectrum.zeroLocus s = zeroSet s := by
  ext x
  rfl

private theorem closed_iff_zeroSet {F : Type*} [Field F] (s : Set (Points F)) :
    @IsClosed _ (rationalZariski F) s ↔ ∃ polys, s = zeroSet polys := by
  rw [rationalZariski, isClosed_induced_iff]
  constructor
  · rintro ⟨closed, hClosed, rfl⟩
    obtain ⟨polys, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus closed).mp hClosed
    exact ⟨polys, preimage_zeroLocus polys⟩
  · rintro ⟨polys, rfl⟩
    exact ⟨_, PrimeSpectrum.isClosed_zeroLocus polys, preimage_zeroLocus polys⟩

/-- Conjecture 13 for the values over the coefficient field itself. -/
def claim : Prop :=
  ∀ (F : Type) [Field F] (p : BracketedPolynomial F) (d : ℕ),
    Homogeneous p d → coefficientSum p ≠ 0 →
      @Dense (Points F) (rationalZariski F) (Set.range (evaluate p))

/-- The degree-two monomial with coefficient one. -/
noncomputable def squarePolynomial : BracketedPolynomial (ZMod 7) :=
  Finsupp.single (.mul .var .var) 1

private theorem square_homogeneous : Homogeneous squarePolynomial 2 := by
  intro m hm
  have he := ((Finsupp.mem_support_single _ _ _).mp hm).1
  subst m
  rfl

private theorem square_coefficientSum : coefficientSum squarePolynomial = 1 := by
  simp [coefficientSum, squarePolynomial, Finsupp.sum_single_index]

private theorem evaluate_square (x : Points (ZMod 7)) :
    evaluate squarePolynomial x = product x x := by
  simp [evaluate, squarePolynomial, Finsupp.sum_single_index, Monomial.evalMonomial]

/-- The coordinate polynomial whose evaluation is the trace. -/
noncomputable def tracePolynomial : MvPolynomial (Fin 4) (ZMod 7) := ∑ i, X i

/-- The separating coordinate polynomial over the base field. -/
noncomputable def Q : MvPolynomial (Fin 4) (ZMod 7) := tracePolynomial ^ 4 - tracePolynomial

/-- The rational point with rock coordinate three and all other coordinates zero. -/
def threeRock : Points (ZMod 7) := (3 : ZMod 7) • basisVector 2

private theorem eval_Q (x : Points (ZMod 7)) :
    MvPolynomial.eval x Q = trace x ^ 4 - trace x := by
  simp [Q, tracePolynomial, trace]

private theorem Q_on_squares (x : Points (ZMod 7)) :
    MvPolynomial.eval (product x x) Q = 0 := by
  have scalar : ∀ t : ZMod 7, (t ^ 2) ^ 4 - t ^ 2 = 0 := by decide
  simpa [eval_Q, trace_product, pow_two] using scalar (trace x)

private theorem Q_at_threeRock : MvPolynomial.eval threeRock Q = 1 := by
  rw [eval_Q]
  have h : trace threeRock = 3 := by
    simp [trace, threeRock, basisVector, smul_eq_mul]
  rw [h]
  decide

example : ringChar (ZMod 7) ≠ 3 := by simp [ZMod.ringChar_zmod_n]
example : (2 : ZMod 7) ^ 3 = 1 ∧ (2 : ZMod 7) ≠ 1 := by decide

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem square_not_dense :
    ¬ @Dense (Points (ZMod 7)) (rationalZariski (ZMod 7))
      (Set.range (evaluate squarePolynomial)) := by
  let := rationalZariski (ZMod 7)
  intro hdense
  have hclosed : IsClosed (zeroSet {Q}) := (closed_iff_zeroSet _).mpr ⟨{Q}, rfl⟩
  have hsubset : Set.range (evaluate squarePolynomial) ⊆ zeroSet {Q} := by
    rintro _ ⟨x, rfl⟩ p hp
    rw [Set.mem_singleton_iff.mp hp, evaluate_square]
    exact Q_on_squares x
  have hzero := closure_minimal hsubset hclosed (hdense threeRock) Q (Set.mem_singleton Q)
  exact one_ne_zero (Q_at_threeRock.symm.trans hzero)

/-- The literal rational-point density assertion is false. -/
theorem result : ¬ claim := by
  intro universal
  apply square_not_dense
  exact universal (ZMod 7) squarePolynomial 2 square_homogeneous
    (by simpa only [square_coefficientSum] using (one_ne_zero : (1 : ZMod 7) ≠ 0))

end D5.S0.Certificates.Algebra.MalevPinesRationalPointRefutation
