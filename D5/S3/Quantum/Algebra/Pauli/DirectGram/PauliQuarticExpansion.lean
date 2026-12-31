/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/PauliQuarticExpansion
   generality: I
   mirror-B: none(waiver:Internal PauliQuarticExpansion definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticData
import D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
import D5.S3.Quantum.Measurement.StabilizerPovmMaximalEntanglementRefutation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
Actual Pauli trace expansion and coefficient regrouping for the direct Gram
certificate. This persistent draft has not been compiled. Every declaration
has a proof term; the finite certificate and SOS data are separate suppliers.
-/

noncomputable section

open Matrix
open scoped Matrix BigOperators ComplexConjugate

namespace PauliDirectGramDraft.PauliQuarticExpansion

open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence
open D5.S3.Quantum.Measurement.StabilizerPovmMaximalEntanglementRefutation

abbrev Register (n : ℕ) := Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ

section FiniteExpansion

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Coefficients on an arbitrary finite family of actual Pauli words. -/
def pauliSum (w : ι → Fin n → Pauli) (c : ι → ℂ) : Register n :=
  ∑ a, c a • wordOp (w a)

theorem pauliSum_adjoint (w : ι → Fin n → Pauli) (c : ι → ℂ) :
    (pauliSum w c)ᴴ = pauliSum w (fun a => conj (c a)) := by
  simp only [pauliSum, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    word_hermitian, Complex.star_def]

/-- Expansion before the orthogonality supplier is applied. -/
theorem trace_pauliSum_mul (w : ι → Fin n → Pauli) (u v : ι → ℂ) :
    Matrix.trace (pauliSum w u * pauliSum w v) =
      ∑ a, ∑ b, u a * v b * Matrix.trace (wordOp (w a) * wordOp (w b)) := by
  unfold pauliSum
  rw [Fintype.sum_mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Second moment of an injectively indexed actual Pauli family. -/
theorem trace_pauliSum_second (w : ι → Fin n → Pauli)
    (hw : Function.Injective w) (c : ι → ℂ) :
    Matrix.trace ((pauliSum w c)ᴴ * pauliSum w c) =
      (2 : ℂ) ^ n * ∑ a, conj (c a) * c a := by
  classical
  rw [pauliSum_adjoint, trace_pauliSum_mul]
  simp_rw [word_trace_pair, hw.eq_iff]
  simp [Finset.mul_sum, mul_ite, ite_mul, mul_assoc, mul_left_comm, mul_comm]

theorem re_conj_mul_self (z : ℂ) : (conj z * z).re = Complex.normSq z := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

theorem trace_pauliSum_second_re (w : ι → Fin n → Pauli)
    (hw : Function.Injective w) (c : ι → ℂ) :
    (Matrix.trace ((pauliSum w c)ᴴ * pauliSum w c)).re =
      (2 : ℝ) ^ n * ∑ a, Complex.normSq (c a) := by
  rw [trace_pauliSum_second w hw c]
  have hpow : (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) := by
    simp
  rw [hpow, Complex.re_ofReal_mul, Complex.re_sum]
  simp_rw [re_conj_mul_self]

/-- Four independent coefficient copies: conjugacy is imposed only later. -/
theorem trace_pauliSum_four (w : ι → Fin n → Pauli)
    (u v s t : ι → ℂ) :
    Matrix.trace ((pauliSum w u * pauliSum w v) *
        (pauliSum w s * pauliSum w t)) =
      ∑ a, ∑ b, ∑ c, ∑ d,
        (u a * v b * s c * t d) *
          Matrix.trace ((wordOp (w a) * wordOp (w b)) *
            (wordOp (w c) * wordOp (w d))) := by
  unfold pauliSum
  rw [Fintype.sum_mul_sum (fun a => u a • wordOp (w a))
    (fun b => v b • wordOp (w b))]
  rw [Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_mul_sum (fun c => s c • wordOp (w c))
    (fun d => t d • wordOp (w d))]
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem trace_pauliSum_fourth (w : ι → Fin n → Pauli) (c : ι → ℂ) :
    Matrix.trace (((pauliSum w c)ᴴ * pauliSum w c) ^ 2) =
      ∑ a, ∑ b, ∑ e, ∑ d,
        (conj (c a) * c b * conj (c e) * c d) *
          Matrix.trace ((wordOp (w a) * wordOp (w b)) *
            (wordOp (w e) * wordOp (w d))) := by
  rw [pauliSum_adjoint, pow_two]
  exact trace_pauliSum_four w (fun a => conj (c a)) c (fun a => conj (c a)) c

end FiniteExpansion

section WordTrace

variable {n : ℕ}

def productWord (a b : Fin n → Pauli) : Fin n → Pauli :=
  fun i => letterProduct (a i) (b i)

def productPhase (a b : Fin n → Pauli) : ℂ :=
  ∏ i, letterPhase (a i) (b i)

/-- Four-word traces reduce to the existing two-word orthogonality theorem. -/
theorem word_trace_four (a b c d : Fin n → Pauli) :
    Matrix.trace ((wordOp a * wordOp b) * (wordOp c * wordOp d)) =
      productPhase a b * productPhase c d *
        (if productWord a b = productWord c d then (2 : ℂ) ^ n else 0) := by
  classical
  unfold productPhase productWord
  rw [word_mul a b, word_mul c d, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, word_trace_pair]
  simp only [smul_eq_mul]
  ring

/-- The finite local tensor trace route used by the exact phase table. -/
theorem word_trace_four_factor (a b c d : Fin n → Pauli) :
    Matrix.trace ((wordOp a * wordOp b) * (wordOp c * wordOp d)) =
      ∏ i, Matrix.trace ((pauliMatrix (a i) * pauliMatrix (b i)) *
        (pauliMatrix (c i) * pauliMatrix (d i))) := by
  unfold wordOp
  rw [tensor_mul, tensor_mul, tensor_mul, tensor_trace]

end WordTrace

section SortedPairs

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommSemiring R]

/-- Definitionally the same carrier as the finite checker's `Quartic.Pair`. -/
abbrev SortedPair (ι : Type*) [LE ι] := {p : ι × ι // p.1 ≤ p.2}

def sortPair (a c : ι) : SortedPair ι :=
  if h : a ≤ c then ⟨(a, c), h⟩
  else ⟨(c, a), le_of_lt (lt_of_not_ge h)⟩

def pairPerms (p : SortedPair ι) : List (ι × ι) :=
  if p.val.1 = p.val.2 then [p.val] else [p.val, (p.val.2, p.val.1)]

def pairFiber (p : SortedPair ι) : Finset (ι × ι) :=
  Finset.univ.filter fun ac => sortPair ac.1 ac.2 = p

def pairProduct (u : ι → R) (p : SortedPair ι) : R := u p.val.1 * u p.val.2

theorem sortPair_eq_iff (a c : ι) (p : SortedPair ι) :
    sortPair a c = p ↔
      (a = p.val.1 ∧ c = p.val.2) ∨ (a = p.val.2 ∧ c = p.val.1) := by
  constructor
  · intro h
    by_cases hac : a ≤ c
    · have hv : (a, c) = p.val := by
        simpa only [sortPair, dif_pos hac] using congrArg Subtype.val h
      exact Or.inl ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩
    · have hv : (c, a) = p.val := by
        simpa only [sortPair, dif_neg hac] using congrArg Subtype.val h
      exact Or.inr ⟨congrArg Prod.snd hv, congrArg Prod.fst hv⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · apply Subtype.ext
      simp [sortPair, p.property]
    · by_cases hp : p.val.2 ≤ p.val.1
      · have he : p.val.1 = p.val.2 := le_antisymm p.property hp
        apply Subtype.ext
        simp only [sortPair, dif_pos hp]
        exact Prod.ext he.symm he
      · apply Subtype.ext
        simp [sortPair, hp]

theorem pairProduct_sort (u : ι → R) (a c : ι) :
    pairProduct u (sortPair a c) = u a * u c := by
  by_cases h : a ≤ c <;> simp [pairProduct, sortPair, h, mul_comm]

theorem pairProduct_of_mem (u : ι → R) {p : SortedPair ι} {ac : ι × ι}
    (h : ac ∈ pairFiber p) : pairProduct u p = u ac.1 * u ac.2 := by
  have hs : sortPair ac.1 ac.2 = p := (Finset.mem_filter.mp h).2
  rw [← hs]
  exact pairProduct_sort u ac.1 ac.2

theorem pairFiber_eq (p : SortedPair ι) :
    pairFiber p = (pairPerms p).toFinset := by
  ext ac
  simp only [pairFiber, Finset.mem_filter, Finset.mem_univ, true_and,
    sortPair_eq_iff]
  by_cases hp : p.val.1 = p.val.2
  · simp [pairPerms, hp, Prod.ext_iff] <;> aesop
  · simp [pairPerms, hp, Prod.ext_iff] <;> aesop

/-- The at-most-two-element list is exactly the fiber, with no multiplicity loss. -/
theorem sum_pairFiber_eq_perms (p : SortedPair ι) (f : ι × ι → R) :
    (∑ ac ∈ pairFiber p, f ac) = ((pairPerms p).map f).sum := by
  rw [pairFiber_eq]
  by_cases hp : p.val.1 = p.val.2
  · simp [pairPerms, hp]
  · have hne : p.val ≠ (p.val.2, p.val.1) := by
      intro h
      exact hp (congrArg Prod.fst h)
    simp [pairPerms, hp, hne, Ne.symm hne]

/-- The existing generic finite fiber theorem supplies the global regrouping. -/
theorem sum_pairFibers (f : ι × ι → R) :
    (∑ p : SortedPair ι, ∑ ac ∈ pairFiber p, f ac) = ∑ ac, f ac := by
  simpa only [pairFiber] using
    (Finset.sum_fiberwise (Finset.univ : Finset (ι × ι))
      (fun ac : ι × ι => sortPair ac.1 ac.2) f)

/-- First pair is barred; second pair is unbarred. The ordered input is a,b,c,d. -/
def quarticCoefficient (F : ι → ι → ι → ι → R)
    (p q : SortedPair ι) : R :=
  ∑ ac ∈ pairFiber p, ∑ bd ∈ pairFiber q, F ac.1 bd.1 ac.2 bd.2

theorem quarticCoefficient_eq_perms (F : ι → ι → ι → ι → R)
    (p q : SortedPair ι) :
    quarticCoefficient F p q =
      ((pairPerms p).map fun ac =>
        ((pairPerms q).map fun bd => F ac.1 bd.1 ac.2 bd.2).sum).sum := by
  simp only [quarticCoefficient]
  simp_rw [sum_pairFiber_eq_perms]

def coefficientEval (A : SortedPair ι → SortedPair ι → R) (u v : ι → R) : R :=
  ∑ p, ∑ q, A p q * pairProduct u p * pairProduct v q

private theorem coefficient_term_eval (F : ι → ι → ι → ι → R)
    (u v : ι → R) (p q : SortedPair ι) :
    quarticCoefficient F p q * pairProduct u p * pairProduct v q =
      ∑ ac ∈ pairFiber p, ∑ bd ∈ pairFiber q,
        F ac.1 bd.1 ac.2 bd.2 * (u ac.1 * u ac.2) * (v bd.1 * v bd.2) := by
  simp only [quarticCoefficient, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ac hac
  apply Finset.sum_congr rfl
  intro bd hbd
  rw [pairProduct_of_mem u hac, pairProduct_of_mem v hbd]

/-- A semantic bidegree-(2,2) identity, valid under every independent substitution. -/
theorem coefficientEval_regroup (F : ι → ι → ι → ι → R) (u v : ι → R) :
    coefficientEval (quarticCoefficient F) u v =
      ∑ a, ∑ b, ∑ c, ∑ d,
        F a b c d * (u a * u c) * (v b * v d) := by
  unfold coefficientEval
  simp_rw [coefficient_term_eval]
  let g : (ι × ι) → (ι × ι) → R := fun ac bd =>
    F ac.1 bd.1 ac.2 bd.2 * (u ac.1 * u ac.2) * (v bd.1 * v bd.2)
  change (∑ p, ∑ q, ∑ ac ∈ pairFiber p, ∑ bd ∈ pairFiber q, g ac bd) = _
  calc
    _ = ∑ p, ∑ ac ∈ pairFiber p, ∑ q, ∑ bd ∈ pairFiber q, g ac bd := by
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_comm
    _ = ∑ p, ∑ ac ∈ pairFiber p, ∑ bd : ι × ι, g ac bd := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro ac _
      exact sum_pairFibers (g ac)
    _ = ∑ ac : ι × ι, ∑ bd : ι × ι, g ac bd :=
      sum_pairFibers (fun ac => ∑ bd, g ac bd)
    _ = _ := by
      simp only [Fintype.sum_prod_type, g]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

theorem coefficientEval_congr {A B : SortedPair ι → SortedPair ι → R}
    (h : ∀ p q, A p q = B p q) (u v : ι → R) :
    coefficientEval A u v = coefficientEval B u v := by
  simp only [coefficientEval, h]

theorem coefficientEval_add (A B : SortedPair ι → SortedPair ι → R)
    (u v : ι → R) :
    coefficientEval (fun p q => A p q + B p q) u v =
      coefficientEval A u v + coefficientEval B u v := by
  simp [coefficientEval, add_mul, Finset.sum_add_distrib]

/-- The diagonal coefficient multiplicity is1 on a square and2 otherwise. -/
theorem diagonal_pair_eval (u v : ι → R) :
    (∑ p : SortedPair ι,
      (if p.val.1 = p.val.2 then (1 : R) else 2) *
        pairProduct u p * pairProduct v p) = (∑ a, u a * v a) ^ 2 := by
  have hfiber (p : SortedPair ι) :
      (∑ ac ∈ pairFiber p, (u ac.1 * v ac.1) * (u ac.2 * v ac.2)) =
        (if p.val.1 = p.val.2 then (1 : R) else 2) *
          pairProduct u p * pairProduct v p := by
    rw [sum_pairFiber_eq_perms]
    by_cases hp : p.val.1 = p.val.2
    · simp [pairPerms, hp, pairProduct]
      <;> ring
    · simp [pairPerms, hp, pairProduct]
      <;> ring
  calc
    _ = ∑ p : SortedPair ι, ∑ ac ∈ pairFiber p,
        (u ac.1 * v ac.1) * (u ac.2 * v ac.2) := by
      apply Finset.sum_congr rfl
      intro p _
      exact (hfiber p).symm
    _ = ∑ ac : ι × ι, (u ac.1 * v ac.1) * (u ac.2 * v ac.2) :=
      sum_pairFibers _
    _ = _ := by
      simp only [Fintype.sum_prod_type, pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

end SortedPairs

section RingEval

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R]

theorem coefficientEval_sub (A B : SortedPair ι → SortedPair ι → R)
    (u v : ι → R) :
    coefficientEval (fun p q => A p q - B p q) u v =
      coefficientEval A u v - coefficientEval B u v := by
  simp [coefficientEval, sub_mul, Finset.sum_sub_distrib]

end RingEval

section SortedTrace

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}

def trace4Coefficient (w : ι → Fin n → Pauli) :
    SortedPair ι → SortedPair ι → ℂ :=
  quarticCoefficient fun a b c d =>
    Matrix.trace ((wordOp (w a) * wordOp (w b)) *
      (wordOp (w c) * wordOp (w d)))

theorem trace_pauliSum_fourth_sorted (w : ι → Fin n → Pauli) (c : ι → ℂ) :
    Matrix.trace (((pauliSum w c)ᴴ * pauliSum w c) ^ 2) =
      coefficientEval (trace4Coefficient w) (fun a => conj (c a)) c := by
  rw [trace_pauliSum_fourth]
  unfold trace4Coefficient
  rw [coefficientEval_regroup]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- No finite certificate hypothesis is hidden here: this is actual matrix algebra. -/
theorem trace_pauliSum_fourth_sorted_normalized
    (w : ι → Fin n → Pauli) (c : ι → ℂ) :
    Matrix.trace (((pauliSum w c)ᴴ * pauliSum w c) ^ 2) / (2 : ℂ) ^ n =
      coefficientEval
        (quarticCoefficient fun a b e d =>
          Matrix.trace ((wordOp (w a) * wordOp (w b)) *
            (wordOp (w e) * wordOp (w d))) / (2 : ℂ) ^ n)
        (fun a => conj (c a)) c := by
  rw [trace_pauliSum_fourth, coefficientEval_regroup]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro d _
  ring

end SortedTrace

section LiteralPhase

/-- The literal Gaussian-integer carrier is interpreted, never assumed. -/
def gaussianComplex (z : Quartic.GaussianInt) : ℂ :=
  (z.re : ℂ) + (z.im : ℂ) * Complex.I

@[simp] theorem gaussianComplex_zero : gaussianComplex Quartic.GaussianInt.zero = 0 := by
  simp [gaussianComplex, Quartic.GaussianInt.zero]

@[simp] theorem gaussianComplex_add (z w : Quartic.GaussianInt) :
    gaussianComplex (Quartic.GaussianInt.add z w) = gaussianComplex z + gaussianComplex w := by
  simp only [gaussianComplex, Quartic.GaussianInt.add, Int.cast_add]
  ring

theorem gaussianComplex_foldl (xs : List Quartic.GaussianInt) (z : Quartic.GaussianInt) :
    gaussianComplex (xs.foldl Quartic.GaussianInt.add z) =
      gaussianComplex z + (xs.map gaussianComplex).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, gaussianComplex_add, List.map_cons,
      List.sum_cons]
    ring

def phaseValue (e : ℕ) : ℂ := gaussianComplex (Quartic.phaseAsGaussian e)

theorem phaseValue_add (a b : ℕ) : phaseValue (a + b) = phaseValue a * phaseValue b := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  unfold phaseValue Quartic.phaseAsGaussian
  rw [Nat.add_mod]
  generalize hea : a % 4 = ra at *
  generalize heb : b % 4 = rb at *
  interval_cases ra <;> interval_cases rb <;> norm_num [gaussianComplex]

/-- Defaults outside0..3 play no role because every use carries the finite bound. -/
def decodeLetter : ℕ → Pauli
  | 0 => .I
  | 1 => .X
  | 2 => .Y
  | _ => .Z

/- The literal table is tied to the existing actual Pauli multiplication theorem. -/
set_option maxHeartbeats 2000000 in
theorem decodeLetter_trace_four (a b c d : ℕ)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) :
    Matrix.trace ((pauliMatrix (decodeLetter a) * pauliMatrix (decodeLetter b)) *
      (pauliMatrix (decodeLetter c) * pauliMatrix (decodeLetter d))) =
      if (Quartic.letterFour a b c d).2 = 0 then
        2 * phaseValue (Quartic.letterFour a b c d).1 else 0 := by
  rw [letter_mul (decodeLetter a) (decodeLetter b),
    letter_mul (decodeLetter c) (decodeLetter d),
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    pauli_trace_pair]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    norm_num [decodeLetter, Quartic.letterFour, Quartic.letterProduct, Quartic.letterPhase,
      phaseValue, Quartic.phaseAsGaussian, gaussianComplex, letterProduct, letterPhase,
      smul_eq_mul] <;>
    apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im]

def literalWord (D : Quartic.DirectQuarticRaw) (a : Quartic.CoeffIndex) : Fin 4 → Pauli :=
  fun i => decodeLetter (D.word a).letters[i.val]!

def literalMatrix (D : Quartic.DirectQuarticRaw) (a : Quartic.CoeffIndex) : Register 4 :=
  wordOp (literalWord D a)

/-- The finite local phase computation equals the normalized actual16x16 trace. -/
theorem phaseTrace4_eq_matrix_trace (D : Quartic.DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (a b c d : Quartic.CoeffIndex) :
    gaussianComplex (D.phaseTrace4 a b c d) =
      Matrix.trace ((literalMatrix D a * literalMatrix D b) *
        (literalMatrix D c * literalMatrix D d)) / 16 := by
  let t : Fin 4 → ℕ × ℕ := fun i =>
    Quartic.letterFour (D.word a).letters[i.val]! (D.word b).letters[i.val]!
      (D.word c).letters[i.val]! (D.word d).letters[i.val]!
  have hlocal (i : Fin 4) :
      Matrix.trace
          ((pauliMatrix (literalWord D a i) * pauliMatrix (literalWord D b i)) *
            (pauliMatrix (literalWord D c i) * pauliMatrix (literalWord D d i))) =
        if (t i).2 = 0 then 2 * phaseValue (t i).1 else 0 := by
    exact decodeLetter_trace_four _ _ _ _
      ((hwords a).2.1 i) ((hwords b).2.1 i)
      ((hwords c).2.1 i) ((hwords d).2.1 i)
  have htrace :
      Matrix.trace ((literalMatrix D a * literalMatrix D b) *
        (literalMatrix D c * literalMatrix D d)) =
      (if (t 0).2 = 0 then 2 * phaseValue (t 0).1 else 0) *
        (if (t 1).2 = 0 then 2 * phaseValue (t 1).1 else 0) *
        (if (t 2).2 = 0 then 2 * phaseValue (t 2).1 else 0) *
        (if (t 3).2 = 0 then 2 * phaseValue (t 3).1 else 0) := by
    unfold literalMatrix
    rw [word_trace_four_factor]
    simp_rw [hlocal]
    exact Fin.prod_univ_four _
  rw [htrace]
  change gaussianComplex
      (if (t 0).2 = 0 ∧ (t 1).2 = 0 ∧ (t 2).2 = 0 ∧ (t 3).2 = 0 then
        Quartic.phaseAsGaussian ((t 0).1 + (t 1).1 + (t 2).1 + (t 3).1)
      else Quartic.GaussianInt.zero) = _
  by_cases h0 : (t 0).2 = 0
  · by_cases h1 : (t 1).2 = 0
    · by_cases h2 : (t 2).2 = 0
      · by_cases h3 : (t 3).2 = 0
        · simp only [h0, h1, h2, h3, and_self, ite_true]
          change phaseValue _ = _
          simp only [phaseValue_add]
          ring
        · simp [h0, h1, h2, h3]
      · simp [h0, h1, h2]
    · simp [h0, h1]
  · simp [h0]

/-- The finite checker's sorted-pair convention is shared definitionally. -/
theorem checker_sortPair_eq (a b : Quartic.CoeffIndex) :
    sortPair a b = Quartic.sortPair a b := rfl

theorem checker_pairPerms_eq (p : Quartic.Pair) :
    pairPerms p = Quartic.pairPerms p := rfl

private theorem list_map_flatMap_sum {α β R : Type*} [AddCommMonoid R]
    (xs : List α) (ys : α → List β) (f : β → R) :
    ((xs.flatMap ys).map f).sum =
      (xs.map fun x => ((ys x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- The literal Gaussian fold is precisely the generic sorted-pair coefficient. -/
theorem gaussian_quarticCoefficient (D : Quartic.DirectQuarticRaw)
    (p q : Quartic.Pair) :
    gaussianComplex (D.quarticCoefficient p q) =
      quarticCoefficient
        (fun a b c d => gaussianComplex (D.phaseTrace4 a b c d)) p q := by
  unfold Quartic.DirectQuarticRaw.quarticCoefficient
  rw [gaussianComplex_foldl]
  simp only [gaussianComplex_zero, zero_add]
  rw [quarticCoefficient_eq_perms]
  rw [list_map_flatMap_sum]
  simp only [checker_pairPerms_eq, List.map_map, Function.comp_def]

/-- This is the actual67-coefficient matrix; no external polynomial oracle occurs. -/
def literalPauliSum (D : Quartic.DirectQuarticRaw) (c : Quartic.CoeffIndex → ℂ) :
    Register 4 := pauliSum (literalWord D) c

theorem literalPauliSum_second_re (D : Quartic.DirectQuarticRaw)
    (hw : Function.Injective (literalWord D)) (c : Quartic.CoeffIndex → ℂ) :
    (Matrix.trace ((literalPauliSum D c)ᴴ * literalPauliSum D c)).re =
      16 * ∑ a, Complex.normSq (c a) := by
  simpa only [literalPauliSum, show (2 : ℝ) ^ 4 = 16 by norm_num] using
    trace_pauliSum_second_re (literalWord D) hw c

/-- Connects the finite Gaussian coefficients to the full actual complex trace. -/
theorem literalPauliSum_fourth_coefficient (D : Quartic.DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (c : Quartic.CoeffIndex → ℂ) :
    Matrix.trace (((literalPauliSum D c)ᴴ * literalPauliSum D c) ^ 2) / 16 =
      coefficientEval (fun p q => gaussianComplex (D.quarticCoefficient p q))
        (fun a => conj (c a)) c := by
  have hcoeff (p q : Quartic.Pair) :
      gaussianComplex (D.quarticCoefficient p q) =
        quarticCoefficient
          (fun a b e d =>
            Matrix.trace ((wordOp (literalWord D a) * wordOp (literalWord D b)) *
              (wordOp (literalWord D e) * wordOp (literalWord D d))) / 16) p q := by
    rw [gaussian_quarticCoefficient]
    unfold quarticCoefficient
    apply Finset.sum_congr rfl
    intro ac _
    apply Finset.sum_congr rfl
    intro bd _
    exact phaseTrace4_eq_matrix_trace D hwords ac.1 bd.1 ac.2 bd.2
  change Matrix.trace (((pauliSum (literalWord D) c)ᴴ *
    pauliSum (literalWord D) c) ^ 2) / 16 = _
  rw [show (16 : ℂ) = (2 : ℂ) ^ 4 by norm_num]
  rw [trace_pauliSum_fourth_sorted_normalized]
  apply coefficientEval_congr
  intro p q
  simpa only [show (2 : ℂ) ^ 4 = 16 by norm_num] using (hcoeff p q).symm

theorem normCoefficient_eval (D : Quartic.DirectQuarticRaw)
    (u v : Quartic.CoeffIndex → ℂ) :
    coefficientEval (fun p q => (D.normCoefficient p q : ℂ)) u v =
      8 * (∑ a, u a * v a) ^ 2 := by
  classical
  have hdiag := diagonal_pair_eval u v
  calc
    _ = 8 * ∑ p : Quartic.Pair,
        (if p.val.1 = p.val.2 then (1 : ℂ) else 2) *
          pairProduct u p * pairProduct v p := by
      have hentry (p q : Quartic.Pair) :
          (D.normCoefficient p q : ℂ) =
            if p = q then 8 * (if p.val.1 = p.val.2 then (1 : ℂ) else 2) else 0 := by
        by_cases hpq : p = q
        · subst q
          by_cases hp : p.val.1 = p.val.2
          · norm_num [Quartic.DirectQuarticRaw.normCoefficient,
              Quartic.pairMultiplicity, hp]
          · norm_num [Quartic.DirectQuarticRaw.normCoefficient,
              Quartic.pairMultiplicity, hp]
        · simp [Quartic.DirectQuarticRaw.normCoefficient, hpq]
      simp only [coefficientEval, hentry, ite_mul, zero_mul,
        Fintype.sum_ite_eq, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [hdiag]

theorem gramCoefficient_eq_generic (D : Quartic.DirectQuarticRaw)
    (p q : Quartic.Pair) :
    D.gramCoefficient p q =
      D.H p q + quarticCoefficient (fun a b c d => D.K a b d c) p q := by
  rw [Quartic.DirectQuarticRaw.gramCoefficient, quarticCoefficient_eq_perms]
  have h := list_map_flatMap_sum (Quartic.pairPerms p)
    (fun ac => (Quartic.pairPerms q).map fun bd => D.K ac.1 bd.1 bd.2 ac.2)
    (fun x : ℚ => x)
  simpa only [List.map_id, List.map_id', List.map_map, Function.comp_def,
    checker_pairPerms_eq, id_eq]
    using congrArg (fun x => D.H p q + x) h

/-- The coefficient lookup becomes the full holomorphic plus mixed quartic form. -/
theorem gramCoefficient_eval (D : Quartic.DirectQuarticRaw)
    (u v : Quartic.CoeffIndex → ℂ) :
    coefficientEval (fun p q => (D.gramCoefficient p q : ℂ)) u v =
      coefficientEval (fun p q => (D.H p q : ℂ)) u v +
        ∑ a, ∑ b, ∑ c, ∑ d,
          (D.K a b d c : ℂ) * (u a * u c) * (v b * v d) := by
  have hcoeff (p q : Quartic.Pair) :
      (D.gramCoefficient p q : ℂ) =
        (D.H p q : ℂ) +
          quarticCoefficient (fun a b c d => (D.K a b d c : ℂ)) p q := by
    rw [gramCoefficient_eq_generic]
    simp [quarticCoefficient]
  rw [coefficientEval_congr hcoeff u v, coefficientEval_add,
    coefficientEval_regroup]

/-- Every independent complex substitution satisfies the checked target identity. -/
theorem coefficient_target_identity (D : Quartic.DirectQuarticRaw)
    (hcoeff : ∀ p q, D.CoefficientIdentity p q)
    (u v : Quartic.CoeffIndex → ℂ) :
    8 * (∑ a, u a * v a) ^ 2 -
        coefficientEval (fun p q => gaussianComplex (D.quarticCoefficient p q)) u v =
      coefficientEval (fun p q => (D.gramCoefficient p q : ℂ)) u v := by
  have h (p q : Quartic.Pair) :
      (D.normCoefficient p q : ℂ) - gaussianComplex (D.quarticCoefficient p q) =
        (D.gramCoefficient p q : ℂ) := by
    rcases hcoeff p q with ⟨him, heq⟩
    simp only [gaussianComplex, him, Int.cast_zero, zero_mul, add_zero]
    exact_mod_cast heq
  rw [← normCoefficient_eval D u v, ← coefficientEval_sub]
  exact coefficientEval_congr h u v

theorem conj_mul_self_complex (z : ℂ) : conj z * z = (Complex.normSq z : ℂ) := by
  apply Complex.ext
  · exact re_conj_mul_self z
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

/-- The complete finite coefficient equality is now an exact actual-matrix identity. -/
theorem literalPauliSum_target_identity (D : Quartic.DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid)
    (hcoeff : ∀ p q, D.CoefficientIdentity p q)
    (c : Quartic.CoeffIndex → ℂ) :
    8 * (∑ a, Complex.normSq (c a)) ^ 2 -
        (Matrix.trace (((literalPauliSum D c)ᴴ * literalPauliSum D c) ^ 2)).re / 16 =
      (coefficientEval (fun p q => (D.gramCoefficient p q : ℂ))
        (fun a => conj (c a)) c).re := by
  have h := coefficient_target_identity D hcoeff (fun a => conj (c a)) c
  rw [← literalPauliSum_fourth_coefficient D hwords c] at h
  simp_rw [conj_mul_self_complex] at h
  have hc : (∑ a, (Complex.normSq (c a) : ℂ)) =
      ((∑ a, Complex.normSq (c a) : ℝ) : ℂ) := by simp
  rw [hc] at h
  have hr := congrArg Complex.re h
  norm_num [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.div_re,
    Complex.normSq_apply, pow_two] at hr
  simpa only [Complex.normSq_apply, pow_two] using hr

/-- Final scalar conversion; the Gram lower bound must come from the checked SOS. -/
theorem literalPauliSum_quantitative (D : Quartic.DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid)
    (hinj : Function.Injective (literalWord D))
    (hcoeff : ∀ p q, D.CoefficientIdentity p q)
    (c : Quartic.CoeffIndex → ℂ)
    (hlower : (1 / 200 : ℝ) * (∑ a, Complex.normSq (c a)) ^ 2 ≤
      (coefficientEval (fun p q => (D.gramCoefficient p q : ℂ))
        (fun a => conj (c a)) c).re) :
    3200 * (Matrix.trace (((literalPauliSum D c)ᴴ * literalPauliSum D c) ^ 2)).re ≤
      1599 * ((Matrix.trace ((literalPauliSum D c)ᴴ * literalPauliSum D c)).re) ^ 2 := by
  have htarget := literalPauliSum_target_identity D hwords hcoeff c
  have hsecond := literalPauliSum_second_re D hinj c
  rw [← htarget] at hlower
  rw [hsecond]
  nlinarith

end LiteralPhase

section NativeDegreeConsumer

open D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank

def labelWord {n : ℕ} (p : PauliLabel n) : Fin n → Pauli :=
  fun i => ![Pauli.I, Pauli.X, Pauli.Y, Pauli.Z] (p i)

theorem native_observable_eq_word {n : ℕ} (p : PauliLabel n) :
    pauliObservable p = wordOp (labelWord p) := rfl

theorem decodeLetter_fin4 (p : Fin 4) :
    decodeLetter p.val = ![Pauli.I, Pauli.X, Pauli.Y, Pauli.Z] p := by
  fin_cases p <;> rfl

/-- Decodes the exact data as labels on the merged repository carrier. -/
def literalLabel (D : Quartic.DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (a : Quartic.CoeffIndex) : PauliLabel 4 :=
  fun i => ⟨(D.word a).letters[i.val]!, (hwords a).2.1 i⟩

theorem literalWord_eq_labelWord (D : Quartic.DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (a : Quartic.CoeffIndex) :
    literalWord D a = labelWord (literalLabel D hwords a) := by
  funext i
  exact decodeLetter_fin4 ⟨(D.word a).letters[i.val]!, (hwords a).2.1 i⟩

theorem literalMatrix_eq_native (D : Quartic.DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid) (a : Quartic.CoeffIndex) :
    literalMatrix D a = pauliObservable (literalLabel D hwords a) := by
  rw [native_observable_eq_word]
  exact congrArg wordOp (literalWord_eq_labelWord D hwords a)

theorem labelWord_injective {n : ℕ} : Function.Injective (@labelWord n) := by
  intro p q h
  funext i
  have hi := congrFun h i
  have hletter : Function.Injective
      (fun k : Fin 4 => ![Pauli.I, Pauli.X, Pauli.Y, Pauli.Z] k) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  exact hletter hi

theorem literalWord_injective_of_labels (D : Quartic.DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid)
    (hinj : Function.Injective (literalLabel D hwords)) :
    Function.Injective (literalWord D) := by
  intro a b hab
  apply hinj
  apply labelWord_injective
  simpa only [← literalWord_eq_labelWord D hwords] using hab

/-- A finite enumeration consumer; completeness is an explicit finite data obligation. -/
theorem exists_coefficients_of_hasDegree
    {ι : Type*} [Fintype ι] {n d : ℕ}
    (labels : ι → PauliLabel n) (hinj : Function.Injective labels)
    (hcover : ∀ p : PauliLabel n, weight p ≤ d → p ∈ Set.range labels)
    (B : RegisterMatrix n) (hB : HasDegree d B) :
    ∃ c : ι → ℂ, pauliSum (fun a => labelWord (labels a)) c = B := by
  classical
  obtain ⟨coeff, hcut, hsum⟩ := hB
  refine ⟨fun a => coeff (labels a), ?_⟩
  have hreindex :
      (∑ a, coeff (labels a) • pauliObservable (labels a)) = wordSum coeff := by
    unfold wordSum
    refine Fintype.sum_of_injective labels hinj _ _ ?_ ?_
    · intro p hp
      have hd : d < weight p := by
        by_contra h
        exact hp (hcover p (le_of_not_gt h))
      simp [hcut p hd]
    · intro a
      rfl
  calc
    pauliSum (fun a => labelWord (labels a)) (fun a => coeff (labels a)) =
        ∑ a, coeff (labels a) • pauliObservable (labels a) := by
      simp only [pauliSum, native_observable_eq_word]
    _ = wordSum coeff := hreindex
    _ = B := hsum

/-- Matrix-level consumer after the finite word enumeration and SOS bridge pass. -/
theorem native_degree_two_quantitative
    (D : Quartic.DirectQuarticRaw)
    (hwords : ∀ a, (D.word a).Valid)
    (hinj : Function.Injective (literalLabel D hwords))
    (hcover : ∀ p : PauliLabel 4, weight p ≤ 2 →
      p ∈ Set.range (literalLabel D hwords))
    (hcoeff : ∀ p q, D.CoefficientIdentity p q)
    (hlower : ∀ c : Quartic.CoeffIndex → ℂ,
      (1 / 200 : ℝ) * (∑ a, Complex.normSq (c a)) ^ 2 ≤
        (coefficientEval (fun p q => (D.gramCoefficient p q : ℂ))
          (fun a => conj (c a)) c).re)
    (B : RegisterMatrix 4) (hB : HasDegree 2 B) :
    3200 * (Matrix.trace ((Bᴴ * B) ^ 2)).re ≤
      1599 * ((Matrix.trace (Bᴴ * B)).re) ^ 2 := by
  obtain ⟨c, hc⟩ := exists_coefficients_of_hasDegree
    (literalLabel D hwords) hinj hcover B hB
  have hsum : literalPauliSum D c = B := by
    have hw : literalWord D = (fun a => labelWord (literalLabel D hwords a)) := by
      funext a
      exact literalWord_eq_labelWord D hwords a
    change pauliSum (literalWord D) c = B
    rw [hw]
    exact hc
  have h := literalPauliSum_quantitative D hwords
    (literalWord_injective_of_labels D hwords hinj) hcoeff c (hlower c)
  simpa only [hsum] using h

end NativeDegreeConsumer

end PauliDirectGramDraft.PauliQuarticExpansion
