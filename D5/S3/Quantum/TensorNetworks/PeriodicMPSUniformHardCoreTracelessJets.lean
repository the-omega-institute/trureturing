import D5.S3.Quantum.TensorNetworks.PeriodicMPSUniformZeroCorner
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The scalar-shift differential and the odd-length traceless obstruction for the
cyclic independent-set amplitude. -/

set_option autoImplicit false

namespace D5.S3.Quantum.TensorNetworks.PeriodicMPSUniformHardCoreTracelessJets

open PeriodicMPSParentIntersection (Bond Word)
open PeriodicMPSUniformZeroCorner
  (listTrace listTrace_eq_zero_of_odd_of_traceless trace_gap_product trace_gap_recurrence)
open UniformMPSExpectedDimensionRefutation (traceWord)
open D5.S0.Observation.MatrixTracePowerSum (pow_add_two)
open scoped Matrix

noncomputable section

/-- Shift a core by a scalar matrix, with the parameter measured in trace units. -/
def shift (A : Bond) (x : ℂ) : Bond := A + (x / 2) • 1

@[simp] theorem shift_zero (A : Bond) : shift A 0 = A := by simp [shift]

theorem trace_shift (A : Bond) (x : ℂ) : (shift A x).trace = A.trace + x := by
  simp only [shift, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul]
  ring

theorem det_shift (A : Bond) (x : ℂ) :
    (shift A x).det = A.det + x / 2 * A.trace + (x / 2) ^ 2 := by
  simp only [shift, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  norm_num
  ring

theorem mixed_trace_shift (A B : Bond) (x y : ℂ) :
    (shift A x * shift B y).trace =
      (A * B).trace + x / 2 * B.trace + y / 2 * A.trace + x * y / 2 := by
  simp only [shift, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul, one_mul, mul_one]
  ring

/-- Scalar shifts in the two trace directions. -/
def shiftedCores (P : Fin 2 → Bond) (v : Fin 2 → ℂ) (z : ℂ) : Fin 2 → Bond :=
  fun i => shift (P i) (z * v i)

private theorem shiftedCores_zero (P : Fin 2 → Bond) (v : Fin 2 → ℂ) :
    shiftedCores P v 0 = P := by
  funext i
  simp only [shiftedCores, zero_mul, shift_zero]

/-- Sum of word products with one letter deleted and weighted by half of its trace
direction. The two summands delete the first letter or delete a letter in the tail. -/
def wordLinearTerm (P : Fin 2 → Bond) (v : Fin 2 → ℂ) : List (Fin 2) → Bond
  | [] => 0
  | i :: w => (v i / 2) • (w.map P).prod + P i * wordLinearTerm P v w

/-- First-order trace coefficient of a word under a scalar shift. -/
def listTraceJet (P : Fin 2 → Bond) (v : Fin 2 → ℂ) (w : List (Fin 2)) : ℂ :=
  (wordLinearTerm P v w).trace

private def HasMatrixDerivAtZero (f : ℂ → Bond) (D : Bond) : Prop :=
  ∀ i j, HasDerivAt (fun z => f z i j) (D i j) 0

private theorem matrixDeriv_const (A : Bond) :
    HasMatrixDerivAtZero (fun _ => A) 0 := by
  intro i j
  simpa only [Matrix.zero_apply] using hasDerivAt_const (0 : ℂ) (A i j)

private theorem matrixDeriv_mul {f g : ℂ → Bond} {D E : Bond}
    (hf : HasMatrixDerivAtZero f D) (hg : HasMatrixDerivAtZero g E) :
    HasMatrixDerivAtZero (fun z => f z * g z) (D * g 0 + f 0 * E) := by
  intro i j
  have h := ((hf i 0).mul (hg 0 j)).add ((hf i 1).mul (hg 1 j))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  · simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · intro z
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]

private theorem matrixDeriv_trace {f : ℂ → Bond} {D : Bond}
    (hf : HasMatrixDerivAtZero f D) :
    HasDerivAt (fun z => (f z).trace) D.trace 0 := by
  simpa only [Matrix.trace_fin_two] using! (hf 0 0).fun_add (hf 1 1)

private theorem hasDerivAt_mul_parameter (t : ℂ) :
    HasDerivAt (fun z : ℂ => z * t) t 0 := by
  simpa only [one_mul] using (hasDerivAt_id' (0 : ℂ)).mul_const t

private theorem matrixDeriv_shift (A : Bond) (t : ℂ) :
    HasMatrixDerivAtZero (fun z => shift A (z * t)) ((t / 2) • (1 : Bond)) := by
  intro i j
  simpa only [shift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
    ((((hasDerivAt_mul_parameter t).div_const 2).mul_const ((1 : Bond) i j)).const_add
      (A i j))

private theorem matrixDeriv_word (P : Fin 2 → Bond) (v : Fin 2 → ℂ)
    (w : List (Fin 2)) :
    HasMatrixDerivAtZero (fun z => (w.map (shiftedCores P v z)).prod)
      (wordLinearTerm P v w) := by
  induction w with
  | nil => exact matrixDeriv_const 1
  | cons i w ih =>
    simpa only [wordLinearTerm, List.map_cons, List.prod_cons, shiftedCores_zero, zero_mul,
      shift_zero, smul_mul_assoc, one_mul, shiftedCores] using
      matrixDeriv_mul (matrixDeriv_shift (P i) (v i)) ih

/-- The derivative of a shifted word trace is the sum of the traces of its
single-letter deletions with their respective weights. -/
theorem hasDerivAt_listTrace_shifted (P : Fin 2 → Bond) (v : Fin 2 → ℂ)
    (w : List (Fin 2)) :
    HasDerivAt (fun z => listTrace (shiftedCores P v z) w) (listTraceJet P v w) 0 :=
  matrixDeriv_trace (matrixDeriv_word P v w)

/-- The same derivative in the library's finite-word convention. -/
theorem hasDerivAt_traceWord_shifted (P : Fin 2 → Bond) (v : Fin 2 → ℂ)
    {n : ℕ} (w : Word n) :
    HasDerivAt (fun z => traceWord 2 2 n (shiftedCores P v z) w)
      (listTraceJet P v (List.ofFn w)) 0 := by
  simpa only [traceWord, listTrace, List.map_ofFn, Function.comp_def] using
    hasDerivAt_listTrace_shifted P v (List.ofFn w)

/-- At odd length the constant coefficient at a traceless pair vanishes. -/
theorem shifted_listTrace_zero_of_odd (P : Fin 2 → Bond) (v : Fin 2 → ℂ)
    (hA : (P 0).trace = 0) (hB : (P 1).trace = 0) (w : List (Fin 2))
    (hw : Odd w.length) : listTrace (shiftedCores P v 0) w = 0 := by
  rw [shiftedCores_zero]
  exact listTrace_eq_zero_of_odd_of_traceless P hA hB w hw

private theorem matrixDeriv_shift_pow_succ (A : Bond) (t : ℂ) (n : ℕ) :
    HasMatrixDerivAtZero (fun z => shift A (z * t) ^ (n + 1))
      ((((n : ℂ) + 1) * (t / 2)) • A ^ n) := by
  induction n with
  | zero => simpa using matrixDeriv_shift A t
  | succ n ih =>
    have hp := matrixDeriv_mul ih (matrixDeriv_shift A t)
    have hcoeff :
        ((((n : ℂ) + 1) * (t / 2)) • A ^ n) * A +
          A ^ (n + 1) * ((t / 2) • (1 : Bond)) =
        ((((n + 1 : ℕ) : ℂ) + 1) * (t / 2)) • A ^ (n + 1) := by
      rw [smul_mul_assoc, ← pow_succ, mul_smul_comm, mul_one, ← add_smul]
      apply congrArg (fun c : ℂ => c • A ^ (n + 1))
      push_cast
      ring
    have hpow :
        (fun z : ℂ => shift A (z * t) ^ (n + 1 + 1)) =
          fun z => shift A (z * t) ^ (n + 1) * shift A (z * t) :=
      funext fun z => pow_succ _ _
    rw [hpow]
    simpa only [zero_mul, shift_zero, hcoeff] using hp

private theorem traceless_even_pow (A : Bond) (hA : A.trace = 0) (m : ℕ) :
    A ^ (2 * m) = (-A.det) ^ m • (1 : Bond) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add_two, hA, zero_smul, zero_sub,
      ih, ← neg_smul, smul_smul, pow_succ']

/-- The pure word response also applies to any traceless member of the core pencil. -/
theorem hasDerivAt_shifted_odd_pow_trace (A : Bond) (hA : A.trace = 0) (t : ℂ) (m : ℕ) :
    HasDerivAt (fun z => (shift A (z * t) ^ (2 * m + 1)).trace)
      ((2 * (m : ℂ) + 1) * t * (-A.det) ^ m) 0 := by
  have h := matrixDeriv_trace (matrixDeriv_shift_pow_succ A t (2 * m))
  refine h.congr_deriv ?_
  simp only [traceless_even_pow A hA m, smul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_mul]
  ring

/-- Shift the first core while keeping the second fixed. -/
def gap (A B : Bond) (t : ℂ) (g : ℕ) (z : ℂ) : ℂ :=
  (shift A (z * t) ^ g * B).trace

private theorem gap_zero (A B : Bond) (t : ℂ) : gap A B t 0 = fun _ => B.trace := by
  funext z
  simp only [gap, pow_zero, one_mul]

private theorem gap_one (A B : Bond) (t : ℂ) :
    gap A B t 1 = fun z => (shift A (z * t) * B).trace := by
  funext z
  simp only [gap, pow_one]

private theorem gap_succ_succ (A B : Bond) (hA : A.trace = 0) (t : ℂ) (g : ℕ) (z : ℂ) :
    gap A B t (g + 2) z =
      (z * t) * gap A B t (g + 1) z - (A.det + (z * t / 2) ^ 2) * gap A B t g z := by
  simp only [gap, trace_gap_recurrence _ _ g, trace_shift, det_shift, hA, zero_add, mul_zero,
    add_zero]

private theorem gap_value_succ_succ (A B : Bond) (hA : A.trace = 0) (t : ℂ) (g : ℕ) :
    gap A B t (g + 2) 0 = -A.det * gap A B t g 0 := by
  rw [gap_succ_succ A B hA t]
  simp [neg_mul]

private theorem hasDerivAt_half_shift_sq (t : ℂ) :
    HasDerivAt (fun z : ℂ => (z * t / 2) ^ 2) 0 0 := by
  have hhalf := (hasDerivAt_mul_parameter t).div_const 2
  simpa [pow_two] using! hhalf.fun_mul hhalf

/-- The linearized Cayley–Hamilton recurrence in trace coordinates at a traceless
first core. Its determinant is constant to first order. -/
theorem hasDerivAt_gap_succ_succ (A B : Bond) (hA : A.trace = 0) (t : ℂ) (g : ℕ)
    {u v : ℂ} (hu : HasDerivAt (gap A B t g) u 0)
    (hv : HasDerivAt (gap A B t (g + 1)) v 0) :
    HasDerivAt (gap A B t (g + 2)) (t * gap A B t (g + 1) 0 - A.det * u) 0 := by
  have ht := hasDerivAt_mul_parameter t
  have hd := (hasDerivAt_half_shift_sq t).const_add A.det
  have h := (ht.fun_mul hv).fun_sub (hd.fun_mul hu)
  have h' : HasDerivAt
      (fun z => (z * t) * gap A B t (g + 1) z - (A.det + (z * t / 2) ^ 2) * gap A B t g z)
      (t * gap A B t (g + 1) 0 - A.det * u) 0 := by
    simpa only [zero_mul, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, add_zero]
      using! h
  exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall (gap_succ_succ A B hA t g))

/-- Odd gaps have zero linear coefficient. Positive even gaps carry the indicated
multiple of the trace direction. This uses the same recurrence for every length. -/
theorem gap_values_and_derivatives (A B : Bond) (hA : A.trace = 0) (hB : B.trace = 0)
    (t : ℂ) (m : ℕ) :
    gap A B t (2 * m + 1) 0 = (A * B).trace * (-A.det) ^ m ∧
    HasDerivAt (gap A B t (2 * m + 1)) 0 0 ∧
    gap A B t (2 * m + 2) 0 = 0 ∧
    HasDerivAt (gap A B t (2 * m + 2))
      (((m : ℂ) + 1) * t * (A * B).trace * (-A.det) ^ m) 0 := by
  induction m with
  | zero =>
    have hz : gap A B t 0 0 = 0 := by simp [gap, hB]
    have hd₀ : HasDerivAt (gap A B t 0) 0 0 := by
      rw [gap_zero]
      exact hasDerivAt_const (0 : ℂ) B.trace
    have hval : gap A B t 1 0 = (A * B).trace := by simp [gap]
    have hd₁ : HasDerivAt (gap A B t 1) 0 0 := by
      rw [gap_one]
      have h := matrixDeriv_trace (matrixDeriv_mul (matrixDeriv_shift A t) (matrixDeriv_const B))
      simpa only [smul_mul_assoc, one_mul, mul_zero, add_zero,
        Matrix.trace_smul, hB, smul_zero] using h
    have hd₂ := hasDerivAt_gap_succ_succ A B hA t 0 hd₀ hd₁
    refine ⟨by simpa using hval, hd₁, ?_, ?_⟩
    · rw [gap_value_succ_succ A B hA t 0, hz, mul_zero]
    · simpa [hval] using hd₂
  | succ m ih =>
    obtain ⟨ho, hdo, he, hde⟩ := ih
    have ho' : gap A B t (2 * m + 1 + 2) 0 = (A * B).trace * (-A.det) ^ (m + 1) := by
      rw [gap_value_succ_succ A B hA t, ho, pow_succ]
      ring
    have he' : gap A B t (2 * m + 2 + 2) 0 = 0 := by
      rw [gap_value_succ_succ A B hA t, he, mul_zero]
    have hdo' : HasDerivAt (gap A B t (2 * m + 1 + 2)) 0 0 := by
      simpa [he, show 2 * m + 1 + 1 = 2 * m + 2 by omega] using
        hasDerivAt_gap_succ_succ A B hA t (2 * m + 1) hdo hde
    have hde' := hasDerivAt_gap_succ_succ A B hA t (2 * m + 2) hde hdo'
    have hcoeff :
        t * gap A B t (2 * m + 2 + 1) 0 -
          A.det * (((m : ℂ) + 1) * t * (A * B).trace * (-A.det) ^ m) =
        ((((m + 1 : ℕ) : ℂ) + 1) * t * (A * B).trace * (-A.det) ^ (m + 1)) := by
      rw [show 2 * m + 2 + 1 = 2 * m + 1 + 2 by omega, ho', pow_succ]
      push_cast
      ring
    rw [hcoeff] at hde'
    simpa only [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega,
      show 2 * (m + 1) + 2 = 2 * m + 2 + 2 by omega] using And.intro ho' ⟨hdo', he', hde'⟩

/-- A pair word with the specified cyclic gaps of first-core letters. -/
def gapPairWord (i j : ℕ) : List (Fin 2) :=
  List.replicate i 0 ++ [1] ++ List.replicate j 0 ++ [1]

@[simp] theorem length_gapPairWord (i j : ℕ) : (gapPairWord i j).length = i + j + 2 := by
  simp [gapPairWord]
  omega

private def pairTrace (A B : Bond) (t s : ℂ) (i j : ℕ) (z : ℂ) : ℂ :=
  (shift A (z * t) ^ i * shift B (z * s) * shift A (z * t) ^ j * shift B (z * s)).trace

private theorem trace_gap_pair (X B : Bond) (hB : B.det = 0) (i j : ℕ) :
    (X ^ i * B * X ^ j * B).trace = (X ^ i * B).trace * (X ^ j * B).trace := by
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    using trace_gap_product X B hB i [j]

private theorem trace_pair_shift (X B : Bond) (y : ℂ) (i j : ℕ) :
    (X ^ i * shift B y * X ^ j * shift B y).trace =
      (X ^ i * B * X ^ j * B).trace +
        y * (X ^ (i + j) * B).trace + (y / 2) ^ 2 * (X ^ (i + j)).trace := by
  have hcyc : (X ^ i * B * X ^ j).trace = (X ^ (i + j) * B).trace := by
    rw [Matrix.trace_mul_comm (X ^ i * B) (X ^ j), ← mul_assoc, ← pow_add, Nat.add_comm j i]
  simp only [shift, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, ← pow_add, hcyc]
  ring

private theorem hasDerivAt_pairTrace (A B : Bond) (hB : B.det = 0) (t s : ℂ) (i j : ℕ)
    {u v : ℂ} (hu : HasDerivAt (gap A B t i) u 0) (hv : HasDerivAt (gap A B t j) v 0) :
    HasDerivAt (pairTrace A B t s i j)
      (u * gap A B t j 0 + gap A B t i 0 * v + s * gap A B t (i + j) 0) 0 := by
  have hp (n : ℕ) : ∃ D : Bond, HasMatrixDerivAtZero (fun z => shift A (z * t) ^ n) D := by
    cases n with
    | zero => exact ⟨0, by simpa only [pow_zero] using matrixDeriv_const (1 : Bond)⟩
    | succ n => exact ⟨_, matrixDeriv_shift_pow_succ A t n⟩
  obtain ⟨D, hD⟩ := hp (i + j)
  have hgap := matrixDeriv_trace (matrixDeriv_mul hD (matrixDeriv_const B))
  have hcorr := (hasDerivAt_mul_parameter s).fun_mul hgap
  have hquad := (hasDerivAt_half_shift_sq s).fun_mul (matrixDeriv_trace hD)
  have hall : HasDerivAt
      (fun z => gap A B t i z * gap A B t j z +
        (z * s) * gap A B t (i + j) z + (z * s / 2) ^ 2 * (shift A (z * t) ^ (i + j)).trace)
      (u * gap A B t j 0 + gap A B t i 0 * v + s * gap A B t (i + j) 0) 0 := by
    simpa only [gap, zero_mul, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
      zero_add] using! ((hu.fun_mul hv).fun_add hcorr).fun_add hquad
  apply hall.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro z
  simp only [pairTrace, trace_pair_shift, trace_gap_pair _ _ hB, gap]

private theorem hasDerivAt_listTrace_gapPair (P : Fin 2 → Bond) (v : Fin 2 → ℂ)
    (i j : ℕ) :
    HasDerivAt (pairTrace (P 0) (P 1) (v 0) (v 1) i j)
      (listTraceJet P v (gapPairWord i j)) 0 := by
  refine (hasDerivAt_listTrace_shifted P v (gapPairWord i j)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall ?_)
  intro z
  simp only [gapPairWord, listTrace, List.map_append, List.map_replicate, List.map_cons,
    List.map_nil, List.prod_append, List.prod_replicate, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc, shiftedCores, pairTrace]

private theorem listTraceJet_gapPair (P : Fin 2 → Bond) (v : Fin 2 → ℂ)
    (hB : (P 1).det = 0) (i j : ℕ) {u w : ℂ}
    (hu : HasDerivAt (gap (P 0) (P 1) (v 0) i) u 0)
    (hw : HasDerivAt (gap (P 0) (P 1) (v 0) j) w 0) :
    listTraceJet P v (gapPairWord i j) =
      u * gap (P 0) (P 1) (v 0) j 0 + gap (P 0) (P 1) (v 0) i 0 * w +
        v 1 * gap (P 0) (P 1) (v 0) (i + j) 0 :=
  (hasDerivAt_listTrace_gapPair P v i j).unique
    (hasDerivAt_pairTrace (P 0) (P 1) hB (v 0) (v 1) i j hu hw)

/-- The adjacent pair and the two independent pairs at length `2*m+7`.
The adjacent pair gives the contribution of the second trace direction, which
appears identically in the two independent pairs. -/
theorem pair_jets (P : Fin 2 → Bond) (v : Fin 2 → ℂ)
    (hA : (P 0).trace = 0) (hB : (P 1).trace = 0) (he : (P 1).det = 0) (m : ℕ) :
    let k := (P 0 * P 1).trace
    let q := -(P 0).det
    listTraceJet P v (gapPairWord 0 (2 * m + 5)) = v 1 * k * q ^ (m + 2) ∧
    listTraceJet P v (gapPairWord 1 (2 * m + 4)) =
      ((m : ℂ) + 2) * v 0 * k ^ 2 * q ^ (m + 1) + v 1 * k * q ^ (m + 2) ∧
    listTraceJet P v (gapPairWord 2 (2 * m + 3)) =
      v 0 * k ^ 2 * q ^ (m + 1) + v 1 * k * q ^ (m + 2) := by
  have hd₀ : HasDerivAt (gap (P 0) (P 1) (v 0) 0) 0 0 := by
    rw [gap_zero]
    exact hasDerivAt_const (0 : ℂ) (P 1).trace
  obtain ⟨h₁, hd₁, _, hd₂⟩ := gap_values_and_derivatives (P 0) (P 1) hA hB (v 0) 0
  obtain ⟨h₃, hd₃, _, hd₄⟩ := gap_values_and_derivatives (P 0) (P 1) hA hB (v 0) (m + 1)
  obtain ⟨h₅, hd₅, _, _⟩ := gap_values_and_derivatives (P 0) (P 1) hA hB (v 0) (m + 2)
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at h₃ hd₃
  rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega] at hd₄
  rw [show 2 * (m + 2) + 1 = 2 * m + 5 by omega] at h₅ hd₅
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [listTraceJet_gapPair P v he _ _ hd₀ hd₅, zero_mul, mul_zero, zero_add, h₅]
    ring
  · rw [listTraceJet_gapPair P v he _ _ hd₁ hd₄, h₁,
      show 1 + (2 * m + 4) = 2 * m + 5 by omega, h₅]
    push_cast
    ring
  · rw [listTraceJet_gapPair P v he _ _ hd₂ hd₃, h₃,
      show 2 + (2 * m + 3) = 2 * m + 5 by omega, h₅]
    push_cast
    ring

/-- In an adjacent-zero direction the ratio of the two independent-pair
derivatives is `(n-3)/2` to `1`, in cross-multiplied form. -/
theorem independent_pair_jet_ratio (P : Fin 2 → Bond) (v : Fin 2 → ℂ)
    (hA : (P 0).trace = 0) (hB : (P 1).trace = 0) (he : (P 1).det = 0) (m : ℕ)
    (hzero : listTraceJet P v (gapPairWord 0 (2 * m + 5)) = 0) :
    listTraceJet P v (gapPairWord 1 (2 * m + 4)) =
      ((m : ℂ) + 2) * listTraceJet P v (gapPairWord 2 (2 * m + 3)) := by
  obtain ⟨h₀, h₁, h₂⟩ := pair_jets P v hA hB he m
  rw [hzero] at h₀
  simp only [h₁, h₂, ← h₀, add_zero, mul_assoc]

/-- The jet of a pure word on any traceless core. -/
theorem listTraceJet_replicate_odd (P : Fin 2 → Bond) (v : Fin 2 → ℂ)
    (i : Fin 2) (hi : (P i).trace = 0) (m : ℕ) :
    listTraceJet P v (List.replicate (2 * m + 1) i) =
      (2 * (m : ℂ) + 1) * v i * (-(P i).det) ^ m := by
  apply (hasDerivAt_listTrace_shifted P v (List.replicate (2 * m + 1) i)).unique
  simpa only [listTrace, shiftedCores, List.map_replicate, List.prod_replicate] using
    hasDerivAt_shifted_odd_pow_trace (P i) hi (v i) m

private theorem listTraceJet_first_replicate_second (P : Fin 2 → Bond) (v : Fin 2 → ℂ)
    (hB : (P 1).trace = 0) (hv : v 1 = 0) (m : ℕ) :
    listTraceJet P v (0 :: List.replicate (2 * m) 1) = v 0 * (-(P 1).det) ^ m := by
  have h := matrixDeriv_trace <| matrixDeriv_mul (matrixDeriv_shift (P 0) (v 0))
    (matrixDeriv_const (P 1 ^ (2 * m)))
  apply (hasDerivAt_listTrace_shifted P v (0 :: List.replicate (2 * m) 1)).unique
  simp only [listTrace, List.map_cons, List.map_replicate, List.prod_cons, List.prod_replicate,
    shiftedCores, hv, mul_zero, shift_zero]
  refine h.congr_deriv ?_
  simp only [mul_zero, add_zero, smul_mul_assoc, one_mul, traceless_even_pow (P 1) hB m,
    smul_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
  ring

private theorem hard_core_jet_obstruction_indexed (P : Fin 2 → Bond) (v : Fin 2 → ℂ)
    (hA : (P 0).trace = 0) (hB : (P 1).trace = 0) (m : ℕ)
    (hall : listTraceJet P v (List.replicate (2 * (m + 3) + 1) 1) = 0)
    (hone : listTraceJet P v (0 :: List.replicate (2 * (m + 3)) 1) = 0)
    (hadj : listTraceJet P v (gapPairWord 0 (2 * m + 5)) = 0)
    (hpair : listTraceJet P v (gapPairWord 1 (2 * m + 4)) =
      listTraceJet P v (gapPairWord 2 (2 * m + 3)))
    (hne : listTraceJet P v (gapPairWord 2 (2 * m + 3)) ≠ 0) : False := by
  have he : (P 1).det = 0 := by
    by_contra hdet
    have hp := pow_ne_zero (m + 3) (neg_ne_zero.mpr hdet)
    have hl : (2 * ((m + 3 : ℕ) : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (by omega : 2 * (m + 3) + 1 ≠ 0)
    rw [listTraceJet_replicate_odd P v 1 hB] at hall
    have hs : v 1 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hall).resolve_right hp)).resolve_left hl
    rw [listTraceJet_first_replicate_second P v hB hs] at hone
    have ht : v 0 = 0 := (mul_eq_zero.mp hone).resolve_right hp
    have hv (i : Fin 2) : v i = 0 := by
      fin_cases i
      · exact ht
      · exact hs
    have hjet (w : List (Fin 2)) : wordLinearTerm P v w = 0 := by
      induction w with
      | nil => rfl
      | cons i w ih => simp [wordLinearTerm, ih, hv]
    exact hne (by simp [listTraceJet, hjet])
  have hr := independent_pair_jet_ratio P v hA hB he m hadj
  rw [hpair] at hr
  have hcoef : ((m : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by omega : m + 1 ≠ 0)
  have hz : ((m : ℂ) + 1) * listTraceJet P v (gapPairWord 2 (2 * m + 3)) = 0 := by
    linear_combination -hr
  exact (mul_ne_zero hcoef hne) hz

/-- At every odd length at least seven, the five listed amplitudes of the
independent-set tensor cannot be matched by a scalar-shift derivative at a
traceless pair. The three vanishing words contain adjacent second-core letters.
The two independent pair words have equal nonzero amplitudes in any
representative of the independent-set ray. -/
theorem hard_core_jet_obstruction (P : Fin 2 → Bond) (v : Fin 2 → ℂ)
    (hA : (P 0).trace = 0) (hB : (P 1).trace = 0)
    (n : ℕ) (hn : 7 ≤ n) (hodd : Odd n)
    (hall : listTraceJet P v (List.replicate n 1) = 0)
    (hone : listTraceJet P v (0 :: List.replicate (n - 1) 1) = 0)
    (hadj : listTraceJet P v (gapPairWord 0 (n - 2)) = 0)
    (hpair : listTraceJet P v (gapPairWord 1 (n - 3)) =
      listTraceJet P v (gapPairWord 2 (n - 4)))
    (hne : listTraceJet P v (gapPairWord 2 (n - 4)) ≠ 0) : False := by
  obtain ⟨r, hr⟩ := hodd
  let m := r - 3
  have hn' : n = 2 * m + 7 := by dsimp [m]; omega
  have hlen : n = 2 * (m + 3) + 1 := by omega
  have htail : n - 1 = 2 * (m + 3) := by omega
  have hgap₀ : n - 2 = 2 * m + 5 := by omega
  have hgap₁ : n - 3 = 2 * m + 4 := by omega
  have hgap₂ : n - 4 = 2 * m + 3 := by omega
  rw [hlen] at hall
  rw [htail] at hone
  rw [hgap₀] at hadj
  rw [hgap₁, hgap₂] at hpair
  rw [hgap₂] at hne
  exact hard_core_jet_obstruction_indexed P v hA hB m hall hone hadj hpair hne

end

end D5.S3.Quantum.TensorNetworks.PeriodicMPSUniformHardCoreTracelessJets
