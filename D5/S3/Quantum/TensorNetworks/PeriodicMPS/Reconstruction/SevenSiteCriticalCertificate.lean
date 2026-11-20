import D5.S3.Quantum.TensorNetworks.PeriodicMPSTwoSiteAmbiguity
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Seven-site critical cofactors

We use the trace-one, traceless chart. A four-state recurrence computes the
coefficients of the word in the ordered list (1,A,B,AB).
-/

set_option autoImplicit false

namespace D5.S3.Quantum.TensorNetworks.SevenSiteCriticalCertificate

open Matrix
open UniformMPSExpectedDimensionRefutation (traceWord)

private structure Term where
  coeff : ℤ
  d : ℕ
  k : ℕ
  e : ℕ

private def Term.degree (m : Term) : ℕ := m.d + m.k + m.e
private def Term.phase (m : Term) : ℕ := m.k + 2 * m.e

private abbrev Terms := List Term

private def raiseD (c : ℤ) (s : Terms) : Terms :=
  s.map fun m => { m with coeff := c * m.coeff, d := m.d + 1 }

private def raiseK (s : Terms) : Terms :=
  s.map fun m => { m with k := m.k + 1 }

private def raiseE (s : Terms) : Terms :=
  s.map fun m => { m with coeff := -m.coeff, e := m.e + 1 }

private def scale (c : ℤ) (s : Terms) : Terms :=
  s.map fun m => { m with coeff := c * m.coeff }

private structure NormalForm where
  one : Terms
  a : Terms
  b : Terms
  ab : Terms

/-- Coefficient lists obtained by prepending letters to the word. -/
private def normalForm : List (Fin 2) → NormalForm
  | [] => ⟨[⟨1, 0, 0, 0⟩], [], [], []⟩
  | x :: xs =>
    let f := normalForm xs
    if x = 0 then
      ⟨raiseD (-1) f.a, f.one ++ f.a, raiseD (-1) f.ab, f.b ++ f.ab⟩
    else
      ⟨raiseK f.a ++ raiseE f.b ++ raiseE f.ab,
        scale (-1) (raiseE f.ab),
        f.one ++ f.a ++ raiseK f.ab, scale (-1) f.a⟩

private def traceTerms (word : List (Fin 2)) : Terms :=
  let f := normalForm word
  scale 2 f.one ++ f.a ++ raiseK f.ab

private def Term.eval {R : Type*} [CommRing R] (d k e : R) (m : Term) : R :=
  (m.coeff : R) * d ^ m.d * k ^ m.k * e ^ m.e

private def evalTerms {R : Type*} [CommRing R] (d k e : R) (s : Terms) : R :=
  (s.map (Term.eval d k e)).sum

/-- Literal trace polynomial of a word, with arguments in order (d,k,e). -/
def wordTrace {R : Type*} [CommRing R] (d k e : R) (word : List (Fin 2)) : R :=
  evalTerms d k e (traceTerms word)

section Literal

variable {R : Type*} [CommRing R]

private theorem evalTerms_append (d k e : R) (s t : Terms) :
    evalTerms d k e (s ++ t) = evalTerms d k e s + evalTerms d k e t := by
  simp [evalTerms]

private theorem evalTerms_raiseD (d k e : R) (c : ℤ) (s : Terms) :
    evalTerms d k e (raiseD c s) = (c : R) * d * evalTerms d k e s := by
  induction s with
  | nil => simp [evalTerms, raiseD]
  | cons m s ih =>
    simp only [evalTerms, raiseD, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Term.eval, Int.cast_mul, pow_succ]
    ring

private theorem evalTerms_raiseK (d k e : R) (s : Terms) :
    evalTerms d k e (raiseK s) = k * evalTerms d k e s := by
  induction s with
  | nil => simp [evalTerms, raiseK]
  | cons m s ih =>
    simp only [evalTerms, raiseK, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Term.eval, pow_succ]
    ring

private theorem evalTerms_raiseE (d k e : R) (s : Terms) :
    evalTerms d k e (raiseE s) = -e * evalTerms d k e s := by
  induction s with
  | nil => simp [evalTerms, raiseE]
  | cons m s ih =>
    simp only [evalTerms, raiseE, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Term.eval, Int.cast_neg, pow_succ]
    ring

private theorem evalTerms_scale (d k e : R) (c : ℤ) (s : Terms) :
    evalTerms d k e (scale c s) = (c : R) * evalTerms d k e s := by
  induction s with
  | nil => simp [evalTerms, scale]
  | cons m s ih =>
    simp only [evalTerms, scale, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Term.eval, Int.cast_mul]
    ring

private abbrev Bond (R : Type*) := Matrix (Fin 2) (Fin 2) R

private theorem square (A : Bond R) :
    A * A = A.trace • A - A.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, diag, det_fin_two] <;> ring

private theorem anticommutator (A B : Bond R) :
    B * A + A * B =
      A.trace • B + B.trace • A + ((A * B).trace - A.trace * B.trace) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, diag] <;> ring

private def realizes (A B : Bond R) (f : NormalForm) : Bond R :=
  let eval := evalTerms A.det (A * B).trace B.det
  eval f.one • 1 + eval f.a • A + eval f.b • B + eval f.ab • (A * B)

private theorem realizes_normalForm (A B : Bond R) (hA : A.trace = 1) (hB : B.trace = 0)
    (w : List (Fin 2)) :
    realizes A B (normalForm w) =
      (w.map fun i => if i = 0 then A else B).prod := by
  have hAA : A * A = A - A.det • 1 := by simpa [hA] using square A
  have hBB : B * B = -(B.det • 1) := by simpa [hB] using square B
  have hBA : B * A = B + (A * B).trace • 1 - A * B := by
    apply eq_sub_of_add_eq
    simpa [hA, hB] using anticommutator A B
  have hAAB : A * (A * B) = A * B - A.det • B := by
    rw [← mul_assoc, hAA, sub_mul, smul_mul_assoc, one_mul]
  have hBAB : B * (A * B) = -(B.det • 1) + (A * B).trace • B + B.det • A := by
    have habb : (A * B) * B = -(B.det • A) := by
      rw [mul_assoc, hBB, mul_neg, mul_smul_comm, mul_one]
    rw [← mul_assoc, hBA, sub_mul, add_mul, habb, hBB, smul_mul_assoc, one_mul]
    rw [sub_neg_eq_add]
  induction w with
  | nil => simp [normalForm, realizes, evalTerms, Term.eval]
  | cons x xs ih =>
    simp only [normalForm, List.map_cons, List.prod_cons, ← ih]
    by_cases hx : x = 0
    · simp only [ite_eq_left hx, realizes, evalTerms_append, evalTerms_raiseD,
        Int.cast_neg, Int.cast_one, neg_one_mul, mul_add, mul_smul_comm, mul_one, hAA, hAAB]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · simp only [ite_eq_right hx, realizes, evalTerms_append,
        evalTerms_raiseK, evalTerms_raiseE, evalTerms_scale, Int.cast_neg, Int.cast_one,
        mul_add, mul_smul_comm, mul_one, hBB, hBA, hBAB]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring

/-- The recurrence gives the trace of the actual matrix product over any commutative ring. -/
theorem wordTrace_eq_matrixTrace (A B : Bond R) (hA : A.trace = 1) (hB : B.trace = 0)
    (w : List (Fin 2)) :
    wordTrace A.det (A * B).trace B.det w =
      ((w.map fun i => if i = 0 then A else B).prod).trace := by
  rw [← realizes_normalForm A B hA hB]
  simp [realizes, wordTrace, traceTerms, evalTerms_append, evalTerms_scale, evalTerms_raiseK,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hA, hB, smul_eq_mul]
  ring

/-- On the trace-one, traceless chart the recurrence agrees with the library's
uniform periodic amplitude. -/
theorem wordTrace_eq_traceWord {n : ℕ} (A : Fin 2 → Bond ℂ)
    (hA : (A 0).trace = 1) (hB : (A 1).trace = 0) (w : Fin n → Fin 2) :
    wordTrace (A 0).det (A 0 * A 1).trace (A 1).det (List.ofFn w) = traceWord 2 2 n A w := by
  rw [wordTrace_eq_matrixTrace _ _ hA hB, traceWord, List.map_ofFn]
  have select (b : Fin 2) : (if b = 0 then A 0 else A 1) = A b := by
    have h : b = 0 ∨ b = 1 := by omega
    rcases h with rfl | rfl
    · rfl
    · exact ite_eq_right (by decide)
  simp only [Function.comp_def, select]

end Literal

/-- Number of occurrences of the second core in a word. -/
private def numB : List (Fin 2) → ℕ
  | [] => 0
  | x :: xs => x.val + numB xs

private def Fits (n b size phase : ℕ) (s : Terms) : Prop :=
  ∀ m ∈ s, 2 * m.degree + size ≤ n ∧ m.phase + phase = b

private theorem fits_append {n b size phase : ℕ} {s t : Terms}
    (hs : Fits n b size phase s) (ht : Fits n b size phase t) :
    Fits n b size phase (s ++ t) := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hs m hm
  · exact ht m hm

private theorem fits_map {n b size phase n' b' size' phase' : ℕ} {s : Terms}
    (hs : Fits n b size phase s) (f : Term → Term)
    (hf : ∀ m, 2 * m.degree + size ≤ n → m.phase + phase = b →
        2 * (f m).degree + size' ≤ n' ∧ (f m).phase + phase' = b') :
    Fits n' b' size' phase' (s.map f) := by
  intro m hm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  exact hf t (hs t ht).1 (hs t ht).2

private theorem fits_relax {n b size phase n' b' size' phase' : ℕ} {s : Terms}
    (hs : Fits n b size phase s)
    (hf : ∀ m : Term, 2 * m.degree + size ≤ n → m.phase + phase = b →
        2 * m.degree + size' ≤ n' ∧ m.phase + phase' = b') :
    Fits n' b' size' phase' s := by
  intro m hm
  exact hf m (hs m hm).1 (hs m hm).2

private theorem normalForm_fits (w : List (Fin 2)) :
    Fits w.length (numB w) 0 0 (normalForm w).one ∧
    Fits w.length (numB w) 1 0 (normalForm w).a ∧
    Fits w.length (numB w) 1 1 (normalForm w).b ∧
    Fits w.length (numB w) 2 1 (normalForm w).ab := by
  induction w with
  | nil =>
    simp [normalForm, Fits, numB, Term.degree, Term.phase]
  | cons x xs ih =>
    obtain ⟨h1, hA, hB, hAB⟩ := ih
    by_cases hx : x = 0
    · subst x
      simp only [normalForm, List.length_cons, numB, Fin.val_zero, zero_add]
      refine ⟨fits_map hA _ ?_, fits_append (fits_relax h1 ?_) (fits_relax hA ?_),
        fits_map hAB _ ?_, fits_append (fits_relax hB ?_) (fits_relax hAB ?_)⟩ <;>
        intro m hd hp <;> simp only [Term.degree, Term.phase] at * <;> omega
    · have hn : x.val = 1 := by omega
      simp only [normalForm, ite_eq_right hx, List.length_cons, numB, hn]
      simp only [scale, raiseE, List.map_map]
      refine ⟨fits_append (fits_append (fits_map hA _ ?_) (fits_map hB _ ?_))
          (fits_map hAB _ ?_), fits_map hAB _ ?_,
        fits_append (fits_append (fits_relax h1 ?_) (fits_relax hA ?_))
          (fits_map hAB _ ?_), fits_map hA _ ?_⟩ <;>
        intro m hd hp <;> simp only [Term.degree, Term.phase, Function.comp_apply] at * <;> omega

private theorem traceTerms_fits (w : List (Fin 2)) :
    Fits w.length (numB w) 0 0 (traceTerms w) := by
  obtain ⟨h1, hA, _, hAB⟩ := normalForm_fits w
  exact fits_append
    (fits_append (fits_map h1 _ (by intro m hd hp; exact ⟨hd, hp⟩))
      (fits_relax hA (by intro m hd hp; exact ⟨by omega, hp⟩)))
    (fits_map hAB _ (by intro m hd hp; simp only [Term.degree, Term.phase] at *; omega))

open scoped BigOperators

/-- The ordered two-site computational basis. -/
abbrev Pair := Fin 2 × Fin 2

private def joinedWord (p : Pair) (s : Fin 5 → Fin 2) : List (Fin 2) :=
  p.1 :: p.2 :: List.ofFn s

private theorem term_degree (p : Pair) (s : Fin 5 → Fin 2)
    {m : Term} (hm : m ∈ traceTerms (joinedWord p s)) : m.degree ≤ 3 := by
  have h := (traceTerms_fits _ m hm).1
  simp [joinedWord] at h
  omega

private def pairWeight (p : Pair) : ℕ := p.1.val + p.2.val

private theorem pairPhase (p : Pair) (s : Fin 5 → Fin 2) :
    numB (joinedWord p s) = pairWeight p + numB (List.ofFn s) := by
  rcases p with ⟨a,b⟩
  simp only [numB, joinedWord, pairWeight, Nat.add_assoc]

private theorem term_phase (p : Pair) (s : Fin 5 → Fin 2)
    {m : Term} (hm : m ∈ traceTerms (joinedWord p s)) :
    m.phase = pairWeight p + numB (List.ofFn s) := by
  simpa only [Nat.add_zero, pairPhase] using (traceTerms_fits _ m hm).2

/-- Forward and reverse coefficients of a complexified two-site raw Gram entry. -/
def rawGram {R : Type*} [CommRing R] (plus minus : Fin 3 → R) (p q : Pair) : R :=
  ∑ s : Fin 5 → Fin 2,
    wordTrace (plus 0) (plus 1) (plus 2) (joinedWord p s) *
    wordTrace (minus 0) (minus 1) (minus 2) (joinedWord q s)

/-- The three trace invariants in the aligned chart. -/
def alignedInvariants (A : Fin 2 → Bond ℂ) : Fin 3 → ℂ :=
  ![(A 0).det, (A 0 * A 1).trace, (A 1).det]

/-- The split-block contraction gives the literal ket times bra trace contraction. -/
theorem rawGram_eq_traceWord (A B : Fin 2 → Bond ℂ)
    (hA₀ : (A 0).trace = 1) (hA₁ : (A 1).trace = 0)
    (hB₀ : (B 0).trace = 1) (hB₁ : (B 1).trace = 0) (p q : Pair) :
    rawGram (alignedInvariants A) (alignedInvariants B) p q =
      ∑ s : Fin 5 → Fin 2,
        traceWord 2 2 7 A (Fin.cons p.1 (Fin.cons p.2 s)) *
        traceWord 2 2 7 B (Fin.cons q.1 (Fin.cons q.2 s)) := by
  unfold rawGram
  apply Finset.sum_congr rfl
  intro s _
  simp only [alignedInvariants, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  change wordTrace (A 0).det (A 0 * A 1).trace (A 1).det
      (List.ofFn (Fin.cons p.1 (Fin.cons p.2 s))) *
    wordTrace (B 0).det (B 0 * B 1).trace (B 1).det
      (List.ofFn (Fin.cons q.1 (Fin.cons q.2 s))) = _
  rw [wordTrace_eq_traceWord A hA₀ hA₁, wordTrace_eq_traceWord B hB₀ hB₁]

private theorem traceWord_map_star (A : Fin 2 → Bond ℂ) {n : ℕ} (w : Fin n → Fin 2) :
    traceWord 2 2 n (fun j => (A j).map (starRingEnd ℂ)) w =
      star (traceWord 2 2 n A w) := by
  let f : Bond ℂ →+* Bond ℂ := (starRingEnd ℂ).mapMatrix
  change ((List.ofFn fun i => f (A (w i))).prod).trace =
    starRingEnd ℂ ((List.ofFn fun i => A (w i)).prod).trace
  have h : (List.ofFn fun i => f (A (w i))) = (List.ofFn fun i => A (w i)).map f :=
    List.map_ofFn.symm
  rw [h, ← map_list_prod]
  exact (AddMonoidHom.map_trace (starRingEnd ℂ) _).symm

set_option maxHeartbeats 800000 in
/-- On actual cores the split recurrence gives the library's raw two-site marginal. -/
theorem rawGram_eq_rawTwo (A : Fin 2 → Bond ℂ)
    (hA₀ : (A 0).trace = 1) (hA₁ : (A 1).trace = 0) (p q : Pair) :
    rawGram (alignedInvariants A) (star ∘ alignedInvariants A) p q =
      PeriodicMPSTwoSiteAmbiguity.rawTwo A 3 p q := by
  let f : ℂ →+* ℂ := starRingEnd ℂ
  let B : Fin 2 → Bond ℂ := fun i => f.mapMatrix (A i)
  have hBtrace (i : Fin 2) : (B i).trace = f (A i).trace :=
    (AddMonoidHom.map_trace f.toAddMonoidHom _).symm
  have hB₀ : (B 0).trace = 1 := by simp [hBtrace, hA₀]
  have hB₁ : (B 1).trace = 0 := by simp [hBtrace, hA₁]
  have hAB : alignedInvariants B = star ∘ alignedInvariants A := by
    funext i
    fin_cases i
    · change (f.mapMatrix (A 0)).det = f (A 0).det
      exact (RingHom.map_det f _).symm
    · change (f.mapMatrix (A 0) * f.mapMatrix (A 1)).trace = f (A 0 * A 1).trace
      rw [← map_mul]
      exact (AddMonoidHom.map_trace f.toAddMonoidHom _).symm
    · change (f.mapMatrix (A 1)).det = f (A 1).det
      exact (RingHom.map_det f _).symm
  rw [← hAB, rawGram_eq_traceWord A B hA₀ hA₁ hB₀ hB₁]
  unfold PeriodicMPSTwoSiteAmbiguity.rawTwo
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    PeriodicMPSParentIntersection.twoFlattening]
  have prepend (a : Pair) (s : Fin 5 → Fin 2) :
      Fin.append ![a.1, a.2] s = Fin.cons a.1 (Fin.cons a.2 s) := by
    funext i
    fin_cases i <;> rfl
  simp only [prepend]
  apply Finset.sum_congr rfl
  intro s _
  exact congrArg (fun a : ℂ => traceWord 2 2 7 A (Fin.cons p.1 (Fin.cons p.2 s)) * a)
    (traceWord_map_star A (Fin.cons q.1 (Fin.cons q.2 s)))



section Observation

variable {R : Type*} [CommRing R]

private def pauli (ι : R) : Fin 4 → Bond R :=
  ![1, !![0, 1; 1, 0], !![0, -ι; ι, 0], !![1, 0; 0, -1]]

private def readout (ι : R) (ab : Fin 4 × Fin 4) (p q : Pair) : R :=
  pauli ι ab.1 q.1 p.1 * pauli ι ab.2 q.2 p.2

/-- Row order of the norm, one-site Pauli vector and upper two-site Pauli triangle. -/
def observedRow : Fin 10 → Fin 4 × Fin 4 :=
  ![(0,0), (1,0), (2,0), (3,0), (1,1), (1,2), (1,3), (2,2), (2,3), (3,3)]

/-- Pauli contraction with independent arguments in the two trace blocks. -/
def observation (ι : R) (plus minus : Fin 3 → R) (ab : Fin 4 × Fin 4) : R :=
  ∑ p : Pair, ∑ q : Pair, readout ι ab p q * rawGram plus minus p q

/-- Sum a function of the ket and bra monomials over the literal suffix contraction. -/
private def contract (f : Pair → Pair → Term → Term → R) : R :=
  ∑ p : Pair, ∑ q : Pair, ∑ s : Fin 5 → Fin 2,
    ((traceTerms (joinedWord p s)).map fun m =>
      ((traceTerms (joinedWord q s)).map (f p q m)).sum).sum

private theorem contract_observation (ι : R) (plus minus : Fin 3 → R)
    (ab : Fin 4 × Fin 4) :
    contract (fun p q m n => readout ι ab p q *
      (m.eval (plus 0) (plus 1) (plus 2) * n.eval (minus 0) (minus 1) (minus 2))) =
      observation ι plus minus ab := by
  unfold contract observation rawGram wordTrace evalTerms
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro s _
  rw [← List.sum_map_mul_right, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]

/-- Apply `6 - E₊ - E₋` to the raw observation before identifying the two blocks. -/
def radialEuler (ι : R) (plus minus : Fin 3 → R) (ab : Fin 4 × Fin 4) : R :=
  contract fun p q m n => readout ι ab p q * (6 - (m.degree : R) - (n.degree : R)) *
    (m.eval (plus 0) (plus 1) (plus 2) * n.eval (minus 0) (minus 1) (minus 2))

/-- Apply `E₊ - E₋` to the raw observation before identifying the two blocks. -/
def differenceEuler (ι : R) (plus minus : Fin 3 → R) (ab : Fin 4 × Fin 4) : R :=
  contract fun p q m n => readout ι ab p q * ((m.degree : R) - (n.degree : R)) *
    (m.eval (plus 0) (plus 1) (plus 2) * n.eval (minus 0) (minus 1) (minus 2))

/-- Keep the two mixed traces independent until the argument substitution here. -/
def sliceBlock (ι : R) (x : Fin 5 → R) (ket : Bool) : Fin 3 → R :=
  let j := if ket then ι else -ι
  ![x 0 + j * x 3, x 1, x 2 + j * x 4]

/-- The five slice variables are `Re d, k, Re e, Im d, Im e`. -/
def slicedObservation (ι : R) (x : Fin 5 → R) (ab : Fin 4 × Fin 4) : R :=
  observation ι (sliceBlock ι x true) (sliceBlock ι x false) ab

end Observation

section Degree

open MvPolynomial

variable {R σ : Type*} [CommRing R]

private theorem contract_degree {f : Pair → Pair → Term → Term → MvPolynomial σ R} {N : ℕ}
    (h : ∀ (p q : Pair) (s : Fin 5 → Fin 2) (m n : Term),
      m ∈ traceTerms (joinedWord p s) → n ∈ traceTerms (joinedWord q s) →
      (f p q m n).totalDegree ≤ N) :
    (contract f).totalDegree ≤ N := by
  have sum_degree (l : List Term) (g : Term → MvPolynomial σ R)
      (hg : ∀ a ∈ l, (g a).totalDegree ≤ N) :
      ((l.map g).sum).totalDegree ≤ N := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (totalDegree_add _ _).trans (max_le (hg a (by simp)) (ih
        (fun b hb => hg b (by simp [hb]))))
  unfold contract
  apply totalDegree_finsetSum_le
  intro p _
  apply totalDegree_finsetSum_le
  intro q _
  apply totalDegree_finsetSum_le
  intro s _
  apply sum_degree
  intro m hm
  apply sum_degree
  intro n hn
  exact h p q s m n hm hn

private theorem term_eval_degree (m : Term) (a : Fin 3 → MvPolynomial σ R)
    (ha : ∀ i, (a i).totalDegree ≤ 1) :
    (m.eval (a 0) (a 1) (a 2)).totalDegree ≤ m.degree := by
  have hp (i : Fin 3) (t : ℕ) : (a i ^ t).totalDegree ≤ t :=
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left t (ha i))
  unfold Term.eval Term.degree
  have hc : ((m.coeff : MvPolynomial σ R)).totalDegree = 0 := by
    rw [← map_intCast (C : R →+* MvPolynomial σ R)]
    exact totalDegree_C _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_mul _ _).trans (by rw [hc, zero_add]; exact hp 0 m.d))
      (hp 1 m.k))) (hp 2 m.e))

private theorem weighted_degree (c : R) (plus minus : Fin 3 → MvPolynomial σ R)
    (hp : ∀ i, (plus i).totalDegree ≤ 1) (hm : ∀ i, (minus i).totalDegree ≤ 1)
    (m n : Term) :
    (C c * (m.eval (plus 0) (plus 1) (plus 2) *
      n.eval (minus 0) (minus 1) (minus 2))).totalDegree ≤ m.degree + n.degree :=
  (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]
    exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (term_eval_degree m plus hp) (term_eval_degree n minus hm)))

private theorem readout_C (ι : R) (ab : Fin 4 × Fin 4) (p q : Pair) :
    readout (C ι : MvPolynomial σ R) ab p q = C (readout ι ab p q) := by
  have h (a : Fin 4) (i j : Fin 2) : pauli (C ι : MvPolynomial σ R) a i j =
      C (pauli ι a i j) := by
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]
  simp only [readout, h, map_mul]

/-- Raw observations have degree at most six under any affine substitution into the
split blocks, including the five-variable real slice and its transverse lines. -/
theorem observation_totalDegree (ι : R) (plus minus : Fin 3 → MvPolynomial σ R)
    (hp : ∀ i, (plus i).totalDegree ≤ 1) (hm : ∀ i, (minus i).totalDegree ≤ 1)
    (ab : Fin 4 × Fin 4) :
    (observation (C ι) plus minus ab).totalDegree ≤ 6 := by
  rw [← contract_observation]
  apply contract_degree
  intro p q s m n hmem hn
  rw [readout_C]
  exact (weighted_degree _ plus minus hp hm m n).trans
    (Nat.add_le_add (term_degree p s hmem) (term_degree q s hn))

/-- Both Euler combinations annihilate the unique possible degree-six block,
whose ket and bra degrees are each three. -/
theorem euler_totalDegree (ι : R) (plus minus : Fin 3 → MvPolynomial σ R)
    (hp : ∀ i, (plus i).totalDegree ≤ 1) (hm : ∀ i, (minus i).totalDegree ≤ 1)
    (ab : Fin 4 × Fin 4) :
    (radialEuler (C ι) plus minus ab).totalDegree ≤ 5 ∧
    (differenceEuler (C ι) plus minus ab).totalDegree ≤ 5 := by
  constructor <;> simp only [radialEuler, differenceEuler]
  all_goals
    apply contract_degree
    intro p q s m n hmem hn
    have h₁ := term_degree p s hmem
    have h₂ := term_degree q s hn
    by_cases h : m.degree + n.degree ≤ 5
    · rw [readout_C]
      simp only [← map_natCast C, ← map_ofNat C, ← map_sub, ← map_mul]
      exact (weighted_degree _ plus minus hp hm m n).trans h
    · have h₃ : m.degree = 3 := by omega
      have h₄ : n.degree = 3 := by omega
      simp [h₃, h₄, show (6 : MvPolynomial σ R) - 3 - 3 = 0 by ring]

end Degree

section CriticalMatrix

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- The two-site Pauli coordinates transform by this infinitesimal action on
each Pauli index. Index zero is the identity. -/
private def rotationIndex : Fin 3 → Fin 4 → ℤ × Fin 4 :=
  ![![(0,0), (0,0), (-1,3), (1,2)],
    ![(0,0), (1,3), (0,0), (-1,1)],
    ![(0,0), (-1,2), (1,1), (0,0)]]

/-- Physical rotation on the Pauli vector and on each of the two tensor indices. -/
def rotationObservation (ι : R) (x : Fin 5 → R) (j : Fin 3)
    (ab : Fin 4 × Fin 4) : R :=
  let a := rotationIndex j ab.1
  let b := rotationIndex j ab.2
  (a.1 : R) * slicedObservation ι x (a.2, ab.2) +
    (b.1 : R) * slicedObservation ι x (ab.1, b.2)

noncomputable section

/-- The polynomial ring in the five real slice variables, with a chosen coefficient ring. -/
abbrev Slice (R : Type*) [CommRing R] := MvPolynomial (Fin 5) R

/-- The five-variable polynomial giving a single Pauli readout. -/
def V (ι : R) (ab : Fin 4 × Fin 4) : Slice R :=
  slicedObservation (C ι) X ab

private theorem sliceAffine (ι : R) (ket : Bool) (i : Fin 3) :
    (sliceBlock (C ι) (X : Fin 5 → Slice R) ket i).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (sliceBlock (C ι) X ket i) (0 : Slice R), totalDegree_zero]
    decide
  have h (s t : Fin 5) (a : R) : (X s + C a * X t : Slice R).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le (by simp)
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_C])
  cases ket
  · fin_cases i
    · change (X 0 + -(C ι) * X 3 : Slice R).totalDegree ≤ 1
      rw [← map_neg]
      exact h 0 3 (-ι)
    · exact (totalDegree_X (R := R) (1 : Fin 5)).le
    · change (X 2 + -(C ι) * X 4 : Slice R).totalDegree ≤ 1
      rw [← map_neg]
      exact h 2 4 (-ι)
  · fin_cases i
    · exact h 0 3 ι
    · exact (totalDegree_X (R := R) (1 : Fin 5)).le
    · exact h 2 4 ι

private theorem V_degree (ι : R) (ab : Fin 4 × Fin 4) : (V ι ab).totalDegree ≤ 6 :=
  observation_totalDegree ι _ _ (sliceAffine ι true) (sliceAffine ι false) ab

private theorem rotation_degree (ι : R) (j : Fin 3) (ab : Fin 4 × Fin 4) :
    (rotationObservation (C ι) X j ab).totalDegree ≤ 6 := by
  unfold rotationObservation
  apply (totalDegree_add _ _).trans
  apply max_le
  all_goals
    apply (totalDegree_mul _ _).trans
    rw [← map_intCast (C : R →+* Slice R), totalDegree_C, zero_add]
    apply V_degree

private theorem diff_degree {p : Slice R} (hp : p.totalDegree ≤ 6) (i : Fin 5) :
    (pderiv i p).totalDegree ≤ 5 := by
  nth_rw 1 [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [pderiv_monomial]
  by_cases hi : s i = 0
  · simp [hi]
  have htotal := (le_totalDegree hs).trans hp
  have hsum : (s - Finsupp.single i 1).sum (fun _ e => e) + 1 =
      s.sum (fun _ e => e) := by
    conv_rhs => rw [← Finsupp.sub_add_single_one_cancel hi]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp
  apply (totalDegree_monomial_le _ _).trans
  change (s - Finsupp.single i 1).sum (fun _ e => e) ≤ 5
  omega

/-- The unnormalized projective rank matrix after deleting the indicated Pauli row.
The five slice partials come first, then the value and the three rotations. -/
def criticalMatrix (ι : R) (deleted : Fin 10) : Matrix (Fin 9) (Fin 9) (Slice R) :=
  fun i j =>
    let ab := observedRow (deleted.succAbove i)
    if h : j.val < 5 then pderiv ⟨j.val, h⟩ (V ι ab)
    else if j = 5 then V ι ab
    else rotationObservation (C ι) X ⟨j.val - 6, by omega⟩ ab

/-- The Euler column replacements with the two unmodified rotation columns. -/
def reducedCriticalMatrix (ι : R) (deleted : Fin 10) : Matrix (Fin 9) (Fin 9) (Slice R) :=
  fun i j =>
    let ab := observedRow (deleted.succAbove i)
    if j = 5 then radialEuler (C ι) (sliceBlock (C ι) X true) (sliceBlock (C ι) X false) ab
    else if j = 8 then C ι *
      differenceEuler (C ι) (sliceBlock (C ι) X true) (sliceBlock (C ι) X false) ab
    else criticalMatrix ι deleted i j

private def columnDegree (j : Fin 9) : ℕ := if j.val = 6 ∨ j.val = 7 then 6 else 5

private theorem reduced_column_degree (ι : R) (deleted : Fin 10) (i j : Fin 9) :
    (reducedCriticalMatrix ι deleted i j).totalDegree ≤ columnDegree j := by
  let ab := observedRow (deleted.succAbove i)
  have he := euler_totalDegree ι _ _ (sliceAffine ι true) (sliceAffine ι false) ab
  by_cases h₅ : j = 5
  · subst j
    exact he.1
  by_cases h₈ : j = 8
  · subst j
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact he.2
  rw [reducedCriticalMatrix, ite_eq_right h₅, ite_eq_right h₈, criticalMatrix]
  by_cases h : j.val < 5
  · rw [dite_eq_left h, columnDegree, ite_eq_right (by omega)]
    exact diff_degree (V_degree _ _) _
  · rw [dite_eq_right h, ite_eq_right h₅, columnDegree, ite_eq_left (by omega)]
    exact rotation_degree _ _ _

/-- The two Euler replacements lower the total degree of every selected determinant to 47. -/
theorem reduced_cofactor_totalDegree (ι : R) (deleted : Fin 10) :
    (reducedCriticalMatrix ι deleted).det.totalDegree ≤ 47 := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro p _
  apply (totalDegree_mul _ _).trans
  have hsign : ((Equiv.Perm.sign p : Slice R)).totalDegree = 0 := by
    rw [← map_intCast (C : R →+* Slice R), totalDegree_C]
  rw [hsign, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ j : Fin 9, columnDegree j := Finset.sum_le_sum fun j _ =>
      reduced_column_degree ι deleted _ j
    _ = 47 := by decide +kernel

private abbrev Dir (R : Type*) [CommRing R] := Derivation R (Slice R) (Slice R)

private theorem contract_map {S : Type*} [CommRing S] (D : S →+ S)
    (f : Pair → Pair → Term → Term → S) :
    D (contract f) = contract (fun p q m n => D (f p q m n)) := by
  simp only [contract, map_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ =>
    Finset.sum_congr rfl (fun s _ => ?_)))
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  rw [Function.comp_apply, map_list_sum, List.map_map]
  rfl

private theorem contract_sub {S : Type*} [CommRing S]
    (f g : Pair → Pair → Term → Term → S) :
    contract (fun p q m n => f p q m n - g p q m n) = contract f - contract g := by
  have list_sub (l : List Term) (u v : Term → S) :
      (l.map fun m => u m - v m).sum = (l.map u).sum - (l.map v).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      abel
  simp_rw [contract, ← Finset.sum_sub_distrib, ← list_sub]

private theorem contract_mul {S : Type*} [CommRing S] (c : S)
    (f : Pair → Pair → Term → Term → S) :
    contract (fun p q m n => c * f p q m n) = c * contract f := by
  simp [contract, Finset.mul_sum, List.sum_map_mul_left]

private theorem contract_congr {S : Type*} [CommRing S]
    {f g : Pair → Pair → Term → Term → S}
    (h : ∀ (p q : Pair) (s : Fin 5 → Fin 2) (m n : Term),
      m ∈ traceTerms (joinedWord p s) → n ∈ traceTerms (joinedWord q s) →
      f p q m n = g p q m n) :
    contract f = contract g := by
  unfold contract
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ =>
    Finset.sum_congr rfl (fun s _ => ?_)))
  congr 1
  apply List.map_congr_left
  intro m hm
  congr 1
  apply List.map_congr_left
  intro n hn
  exact h p q s m n hm hn

private theorem deriv_mul (D : Dir R) (p q : Slice R) :
    D (p * q) = D p * q + p * D q := by
  exact (D.leibniz p q).trans (by simp [smul_eq_mul, mul_comm, add_comm])

private theorem deriv_scaled_pow (D : Dir R) {x a : Slice R} (h : D x = a * x)
    (n : ℕ) : D (x ^ n) = (n : Slice R) * a * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, deriv_mul, ih, h, Nat.cast_succ]
    ring

private def monomialWeight (v : Fin 3 → Slice R) (m : Term) : Slice R :=
  (m.d : Slice R) * v 0 + (m.k : Slice R) * v 1 + (m.e : Slice R) * v 2

private theorem deriv_term (D : Dir R) (a v : Fin 3 → Slice R)
    (h : ∀ i, D (a i) = v i * a i) (m : Term) :
    D (m.eval (a 0) (a 1) (a 2)) = monomialWeight v m * m.eval (a 0) (a 1) (a 2) := by
  simp only [Term.eval, monomialWeight, deriv_mul, deriv_scaled_pow D (h _),
    Derivation.map_intCast, zero_mul, zero_add]
  ring

private def slicedTerm (ι : R) (b : Bool) (m : Term) : Slice R :=
  let x := sliceBlock (C ι) X b
  m.eval (x 0) (x 1) (x 2)

private def atom (ι : R) (ab : Fin 4 × Fin 4) (p q : Pair) (m n : Term) : Slice R :=
  C (readout ι ab p q) * (slicedTerm ι true m * slicedTerm ι false n)

private theorem V_eq_contract (ι : R) (ab : Fin 4 × Fin 4) : V ι ab = contract (atom ι ab) := by
  rw [V, slicedObservation, ← contract_observation]
  simp only [readout_C]
  rfl

private theorem deriv_atom (ι : R) (D : Dir R) (plus minus : Fin 3 → Slice R)
    (hp : ∀ j, D (sliceBlock (C ι) X true j) = plus j * sliceBlock (C ι) X true j)
    (hm : ∀ j, D (sliceBlock (C ι) X false j) = minus j * sliceBlock (C ι) X false j)
    (ab : Fin 4 × Fin 4) (p q : Pair) (m n : Term) :
    D (atom ι ab p q m n) = (monomialWeight plus m + monomialWeight minus n) *
      atom ι ab p q m n := by
  simp only [atom, slicedTerm, deriv_mul, derivation_C, zero_mul, zero_add,
    deriv_term D _ _ hp, deriv_term D _ _ hm]
  ring

private theorem derivAlong_eq_sum (v : Fin 5 → Slice R) (p : Slice R) :
    mkDerivation R v p = ∑ i, v i * pderiv i p := by
  have sum_apply (s : Finset (Fin 5)) (f : Fin 5 → Dir R) (q : Slice R) :
      (∑ i ∈ s, f i) q = ∑ i ∈ s, f i q := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  let D : Dir R := ∑ i, v i • pderiv i
  have h : mkDerivation R v = D := by
    apply derivation_ext
    intro i
    simp [D, mkDerivation_X, sum_apply, Pi.single_apply]
  rw [h]
  simp [D, sum_apply, smul_eq_mul]

private def diagonalCorrection : Fin 5 → Slice R := ![-X 3, 0, X 4, X 0, -X 2]

private def eRotation : Fin 5 → Slice R := ![0, 0, -2 * X 4, 0, 2 * X 2]

private theorem radial_column (ι : R) (ab : Fin 4 × Fin 4) :
    radialEuler (C ι) (sliceBlock (C ι) X true) (sliceBlock (C ι) X false) ab =
      6 * V ι ab - mkDerivation R X (V ι ab) := by
  have h (b : Bool) (j : Fin 3) : mkDerivation R X (sliceBlock (C ι) X b j) =
      (1 : Slice R) * sliceBlock (C ι) X b j := by
    cases b <;> fin_cases j <;>
      simp [sliceBlock, mkDerivation_X, derivation_C]
  have hD (p q : Pair) (m n : Term) :
      mkDerivation R X (atom ι ab p q m n) =
        ((m.degree : Slice R) + (n.degree : Slice R)) * atom ι ab p q m n := by
    rw [deriv_atom ι _ (fun _ => 1) (fun _ => 1) (h true) (h false)]
    simp [monomialWeight, Term.degree, Nat.cast_add]
  rw [V_eq_contract, ← contract_mul,
    show mkDerivation R X (contract (atom ι ab)) =
        contract (fun p q m n => mkDerivation R X (atom ι ab p q m n)) from
      contract_map (mkDerivation R X).toLinearMap.toAddMonoidHom _]
  rw [← contract_sub]
  unfold radialEuler
  apply contract_congr
  intro p q s m n _ _
  rw [hD]
  simp only [atom, slicedTerm, readout_C]
  ring

private theorem contract_add {S : Type*} [CommRing S]
    (f g : Pair → Pair → Term → Term → S) :
    contract (fun p q m n => f p q m n + g p q m n) = contract f + contract g := by
  simpa only [sub_neg_eq_add, neg_one_mul] using
    (contract_sub f (fun p q m n => (-1 : S) * g p q m n)).trans
      (congrArg (contract f - ·) (contract_mul (-1) g))

private theorem pauli_phase (ι : R) (hι : ι ^ 2 = -1) (a : Fin 4) (p q : Fin 2) :
    ((rotationIndex 2 a).1 : R) * pauli ι (rotationIndex 2 a).2 q p =
      ι * ((p.val : R) - (q.val : R)) * pauli ι a q p := by
  fin_cases a <;> fin_cases p <;> fin_cases q <;>
    simp [rotationIndex, pauli, mul_neg, neg_mul, hι, ← pow_two]

private theorem readout_phase (ι : R) (hι : ι ^ 2 = -1)
    (ab : Fin 4 × Fin 4) (p q : Pair) :
    ((rotationIndex 2 ab.1).1 : R) * readout ι ((rotationIndex 2 ab.1).2, ab.2) p q +
      ((rotationIndex 2 ab.2).1 : R) * readout ι (ab.1, (rotationIndex 2 ab.2).2) p q =
      ι * ((pairWeight p : R) - (pairWeight q : R)) * readout ι ab p q := by
  unfold readout pairWeight
  rw [← mul_assoc, mul_left_comm (((rotationIndex 2 ab.2).1 : R))]
  simp only [pauli_phase ι hι, Nat.cast_add]
  ring

private theorem rotation_phase_column (ι : R) (hι : ι ^ 2 = -1) (ab : Fin 4 × Fin 4) :
    rotationObservation (C ι) X 2 ab =
      contract (fun p q m n => C ι * ((m.phase : Slice R) - (n.phase : Slice R)) *
        atom ι ab p q m n) := by
  change (↑(rotationIndex 2 ab.1).1 : Slice R) * V ι ((rotationIndex 2 ab.1).2, ab.2) +
    (↑(rotationIndex 2 ab.2).1 : Slice R) * V ι (ab.1, (rotationIndex 2 ab.2).2) = _
  rw [V_eq_contract, V_eq_contract, ← contract_mul, ← contract_mul, ← contract_add]
  apply contract_congr
  intro p q s m n hm hn
  have he : (m.phase : Slice R) - (n.phase : Slice R) =
      (pairWeight p : Slice R) - (pairWeight q : Slice R) := by
    rw [term_phase p s hm, term_phase q s hn, Nat.cast_add, Nat.cast_add]
    ring
  rw [he]
  have hmap := congrArg (C : R →+* Slice R) (readout_phase ι hι ab p q)
  simp only [map_add, map_mul, map_sub, map_natCast, map_intCast] at hmap
  unfold atom
  linear_combination (norm := ring_nf) (slicedTerm ι true m * slicedTerm ι false n) * hmap

private theorem diagonal_column (ι : R) (hι : ι ^ 2 = -1) (ab : Fin 4 × Fin 4) :
    C ι * differenceEuler (C ι) (sliceBlock (C ι) X true) (sliceBlock (C ι) X false) ab =
      rotationObservation (C ι) X 2 ab + mkDerivation R diagonalCorrection (V ι ab) := by
  have hsquare : (C ι : Slice R) ^ 2 = -1 := by
    rw [← map_pow, hι, map_neg, map_one]
  let vp : Fin 3 → Slice R := ![C ι, 0, -C ι]
  let vm : Fin 3 → Slice R := ![-C ι, 0, C ι]
  have hp (j : Fin 3) : mkDerivation R diagonalCorrection (sliceBlock (C ι) X true j) =
      vp j * sliceBlock (C ι) X true j := by
    fin_cases j <;> simp [sliceBlock, diagonalCorrection, vp, mkDerivation_X, derivation_C,
      mul_add] <;>
      first | linear_combination -X 3 * hsquare | linear_combination X 4 * hsquare
  have hm (j : Fin 3) : mkDerivation R diagonalCorrection (sliceBlock (C ι) X false j) =
      vm j * sliceBlock (C ι) X false j := by
    fin_cases j <;> simp [sliceBlock, diagonalCorrection, vm, mkDerivation_X, derivation_C,
      mul_add] <;>
      first | linear_combination -X 3 * hsquare | linear_combination X 4 * hsquare
  rw [rotation_phase_column ι hι, V_eq_contract,
    show mkDerivation R diagonalCorrection (contract (atom ι ab)) =
        contract (fun p q m n => mkDerivation R diagonalCorrection (atom ι ab p q m n)) from
      contract_map (mkDerivation R diagonalCorrection).toLinearMap.toAddMonoidHom _]
  rw [← contract_add]
  unfold differenceEuler
  rw [← contract_mul]
  apply contract_congr
  intro p q s m n _ _
  rw [deriv_atom ι _ vp vm hp hm]
  simp [monomialWeight, vp, vm, Term.phase, Term.degree, atom, slicedTerm, readout_C,
    Nat.cast_add, Nat.cast_mul]
  ring

private def derivativeColumn (i : Fin 5) : Fin 9 := ⟨i.val, by omega⟩

private theorem det_update_derivative_sum (M : Matrix (Fin 9) (Fin 9) (Slice R))
    (j : Fin 9) (hj : 5 ≤ j.val) (v : Fin 5 → Slice R) :
    (M.updateCol j (∑ i : Fin 5, v i • (fun k => M k (derivativeColumn i)))).det = 0 := by
  have h (s : Finset (Fin 5)) :
      (M.updateCol j (∑ i ∈ s, v i • (fun k => M k (derivativeColumn i)))).det = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      apply Matrix.det_eq_zero_of_column_eq_zero j
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, ih,
        Matrix.det_updateCol_eq_zero (show derivativeColumn a ≠ j by
          intro he; have he' := congrArg Fin.val he; change a.val = j.val at he'; have ha' := a.isLt; omega),
        mul_zero, add_zero]
  exact h Finset.univ

private theorem critical_partial (ι : R) (deleted : Fin 10) (i : Fin 9) (j : Fin 5) :
    criticalMatrix ι deleted i (derivativeColumn j) =
      pderiv j (V ι (observedRow (deleted.succAbove i))) := by
  have h : (derivativeColumn j).val < 5 := j.isLt
  rw [criticalMatrix, dite_eq_left h]
  rfl

/-- The two replacements preserve the original cofactor up to the constant six.
The diagonal replacement is scaled by the square root of minus one. -/
theorem reduced_cofactor_eq_six (ι : R) (hι : ι ^ 2 = -1) (deleted : Fin 10) :
    (reducedCriticalMatrix ι deleted).det = 6 * (criticalMatrix ι deleted).det := by
  let M := criticalMatrix ι deleted
  let Dr : Fin 9 → Slice R := fun i =>
    mkDerivation R X (V ι (observedRow (deleted.succAbove i)))
  let Dz : Fin 9 → Slice R := fun i =>
    mkDerivation R diagonalCorrection (V ι (observedRow (deleted.succAbove i)))
  let M₁ := M.updateCol 5 ((6 : Slice R) • (fun i => M i 5) - Dr)
  have h₁ : M₁.det = 6 * M.det := by
    unfold M₁
    rw [sub_eq_add_neg, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
      Matrix.updateCol_eq_self]
    have hDr : Dr = ∑ j : Fin 5, (X j : Slice R) • (fun i => M i (derivativeColumn j)) := by
      funext i
      simp only [Dr, derivAlong_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        M, critical_partial]
    rw [hDr, ← neg_one_smul (R := Slice R), Matrix.det_updateCol_smul,
      det_update_derivative_sum M 5 (by decide), mul_zero, add_zero]
  have h₂ : (M₁.updateCol 8 ((fun i => M₁ i 8) + Dz)).det = M₁.det := by
    rw [Matrix.det_updateCol_add, Matrix.updateCol_eq_self]
    have hDz : Dz = ∑ j : Fin 5, (diagonalCorrection j : Slice R) •
        (fun i => M₁ i (derivativeColumn j)) := by
      funext i
      simp only [Dz, derivAlong_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      have hj : derivativeColumn j ≠ 5 := by
        intro he
        have he' := congrArg Fin.val he
        change j.val = 5 at he'
        have hj' := j.isLt
        omega
      simp only [M₁, Matrix.updateCol_ne hj, M, critical_partial]
    rw [hDz, det_update_derivative_sum M₁ 8 (by decide), add_zero]
  rw [← h₁, ← h₂]
  congr 1
  apply Matrix.ext
  intro i j
  let ab := observedRow (deleted.succAbove i)
  by_cases hj₅ : j = 5
  · subst j
    have hv : M i 5 = V ι ab := rfl
    change radialEuler (C ι) (sliceBlock (C ι) X true) (sliceBlock (C ι) X false) ab = _
    rw [Matrix.updateCol_ne (by decide : (5 : Fin 9) ≠ 8)]
    simp only [M₁, Matrix.updateCol_self,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv]
    exact radial_column ι ab
  · by_cases hj₈ : j = 8
    · subst j
      have hz : M i 8 = rotationObservation (C ι) X 2 ab := rfl
      change C ι * differenceEuler (C ι)
        (sliceBlock (C ι) X true) (sliceBlock (C ι) X false) ab = _
      simp only [Matrix.updateCol_self, Pi.add_apply, M₁, Matrix.updateCol_ne
        (by decide : (8 : Fin 9) ≠ 5), hz]
      exact diagonal_column ι hι ab
    · simp only [reducedCriticalMatrix, ite_eq_right hj₅, ite_eq_right hj₈,
        Matrix.updateCol_ne hj₈, M₁, Matrix.updateCol_ne hj₅, M]

/-- The original cofactors have total degree at most 47 when six is regular,
in particular over the complex numbers and modulo 1009. -/
theorem critical_cofactor_totalDegree [IsDomain R] (ι : R)
    (hι : ι ^ 2 = -1) (h₆ : (6 : R) ≠ 0) (deleted : Fin 10) :
    (criticalMatrix ι deleted).det.totalDegree ≤ 47 := by
  have h := reduced_cofactor_totalDegree ι deleted
  by_cases hz : (criticalMatrix ι deleted).det = 0
  · simp [hz]
  rw [reduced_cofactor_eq_six ι hι, ← map_ofNat (C : R →+* Slice R),
    totalDegree_mul_of_isDomain (C_ne_zero.mpr h₆) hz, totalDegree_C, zero_add] at h
  exact h


private def kPhasePart (ι : R) (ab : Fin 4 × Fin 4) : Slice R :=
  contract fun p q m n => C ι * ((m.k : Slice R) - (n.k : Slice R)) * atom ι ab p q m n

private theorem phase_split (ι : R) (hι : ι ^ 2 = -1) (ab : Fin 4 × Fin 4) :
    rotationObservation (C ι) X 2 ab =
      mkDerivation R eRotation (V ι ab) + kPhasePart ι ab := by
  have hsquare : (C ι : Slice R) ^ 2 = -1 := by
    rw [← map_pow, hι, map_neg, map_one]
  let vp : Fin 3 → Slice R := ![0, 0, 2 * C ι]
  let vm : Fin 3 → Slice R := ![0, 0, -2 * C ι]
  have hp (j : Fin 3) : mkDerivation R eRotation (sliceBlock (C ι) X true j) =
      vp j * sliceBlock (C ι) X true j := by
    fin_cases j <;> simp [sliceBlock, eRotation, vp, mkDerivation_X, derivation_C]
    linear_combination -2 * X 4 * hsquare
  have hm (j : Fin 3) : mkDerivation R eRotation (sliceBlock (C ι) X false j) =
      vm j * sliceBlock (C ι) X false j := by
    fin_cases j <;> simp [sliceBlock, eRotation, vm, mkDerivation_X, derivation_C]
    linear_combination -2 * X 4 * hsquare
  rw [rotation_phase_column ι hι, V_eq_contract,
    show mkDerivation R eRotation (contract (atom ι ab)) =
        contract (fun p q m n => mkDerivation R eRotation (atom ι ab p q m n)) from
      contract_map (mkDerivation R eRotation).toLinearMap.toAddMonoidHom _]
  rw [kPhasePart, ← contract_add]
  apply contract_congr
  intro p q s m n _ _
  rw [deriv_atom ι _ vp vm hp hm]
  simp [monomialWeight, vp, vm, Term.phase, Nat.cast_add, Nat.cast_mul]
  ring

private theorem slicedTerm_dvd (ι : R) (b : Bool) (m : Term) (hm : m.k ≠ 0) :
    X 1 ∣ slicedTerm ι b m := by
  simp only [slicedTerm, Term.eval]
  have h : sliceBlock (C ι) (X : Fin 5 → Slice R) b 1 = X 1 := by cases b <;> rfl
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hm) _) _

private theorem kPhasePart_dvd (ι : R) (ab : Fin 4 × Fin 4) :
    X 1 ∣ kPhasePart ι ab := by
  unfold kPhasePart contract
  apply Finset.dvd_sum
  intro p _
  apply Finset.dvd_sum
  intro q _
  apply Finset.dvd_sum
  intro s _
  apply List.dvd_sum
  intro a ha
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
  apply List.dvd_sum
  intro a ha
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha
  by_cases hm : m.k = 0
  · by_cases hn : n.k = 0
    · simp [hm, hn]
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right (slicedTerm_dvd ι false n hn) _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (slicedTerm_dvd ι true m hm) _) _) _

/-- Every original cofactor has the common factor (k). -/
theorem critical_cofactor_dvd_k (ι : R) (hι : ι ^ 2 = -1) (deleted : Fin 10) :
    X 1 ∣ (criticalMatrix ι deleted).det := by
  let M := criticalMatrix ι deleted
  let ab := fun i => observedRow (deleted.succAbove i)
  let De : Fin 9 → Slice R := fun i => mkDerivation R eRotation (V ι (ab i))
  have hD : De = ∑ j : Fin 5, (eRotation j : Slice R) • (fun i => M i (derivativeColumn j)) := by
    funext i
    simp only [De, ab, derivAlong_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      M, critical_partial]
  choose q hq using fun i : Fin 9 => kPhasePart_dvd ι (ab i)
  have hz : (fun i => M i 8) = De + (X 1 : Slice R) • q := by
    funext i
    change rotationObservation (C ι) X 2 (ab i) = _
    rw [phase_split ι hι]
    simp only [De, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq i]
  change X 1 ∣ M.det
  rw [← Matrix.updateCol_eq_self M 8, hz, Matrix.det_updateCol_add,
    Matrix.det_updateCol_smul, hD, det_update_derivative_sum _ _ (by decide),
    zero_add]
  exact dvd_mul_right _ _

/-- Each critical cofactor is a multiple of (k) with a quotient of total degree at most 46. -/
theorem critical_cofactor_quotient [IsDomain R] (ι : R)
    (hι : ι ^ 2 = -1) (h₆ : (6 : R) ≠ 0) (deleted : Fin 10) :
    ∃ p : Slice R, (criticalMatrix ι deleted).det = X 1 * p ∧ p.totalDegree ≤ 46 := by
  obtain ⟨p, hp⟩ := critical_cofactor_dvd_k ι hι deleted
  refine ⟨p, hp, ?_⟩
  by_cases hz : p = 0
  · simp [hz]
  have h := critical_cofactor_totalDegree ι hι h₆ deleted
  rw [hp, totalDegree_mul_of_isDomain (X_ne_zero 1) hz, totalDegree_X] at h
  omega

end

end CriticalMatrix

end D5.S3.Quantum.TensorNetworks.SevenSiteCriticalCertificate

#print axioms D5.S3.Quantum.TensorNetworks.SevenSiteCriticalCertificate.wordTrace_eq_matrixTrace
#print axioms D5.S3.Quantum.TensorNetworks.SevenSiteCriticalCertificate.rawGram_eq_rawTwo
#print axioms D5.S3.Quantum.TensorNetworks.SevenSiteCriticalCertificate.reduced_cofactor_eq_six
#print axioms D5.S3.Quantum.TensorNetworks.SevenSiteCriticalCertificate.critical_cofactor_quotient
