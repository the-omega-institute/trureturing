/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FloorSpectrum
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Integer Chebyshev polynomials evaluate the squared direct return spectrum. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FloorPositivity
import D5.S3.Quantum.Dynamics.CompleteGraphProducts.TripleNonvanishing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! The integer Chebyshev polynomial for a squared return amplitude.
The integral frequencies are divided by their common stride, which rescales
time in the argument of the real cosine. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

open Polynomial Polynomial.Chebyshev FloorPositivity

/-- Multiply the spectrum by the two eigenvalues of the next complete graph.
Repeated frequencies retain their separate weights. -/
def extendSpectrum (a : ℕ) (s : List (ℤ × ℕ)) : List (ℤ × ℕ) :=
  s.flatMap fun (e, w) => [(a * e, w), (-e, a * w)]

def weightedSpectrum (orders : List ℕ) : List (ℤ × ℕ) :=
  orders.foldl (fun s a => extendSpectrum a s) [(1, 1)]

def spectrumWeight (orders : List ℕ) : ℕ := (orders.map (· + 1)).prod

def spectrumStride (orders : List ℕ) : ℕ := (orders.map (· + 1)).foldr Nat.gcd 0

noncomputable def spectrumSum (s : List (ℤ × ℕ)) (t : ℝ) : ℂ :=
  (s.map fun (e, w) => (w : ℂ) * phase t (e : ℂ)).sum

noncomputable def normalizedSpectrum (orders : List ℕ) (t : ℝ) : ℂ :=
  spectrumSum (weightedSpectrum orders) t / (spectrumWeight orders : ℂ)

private theorem phase_at_mul (t r : ℝ) (e : ℤ) :
    phase (r * t) (e : ℂ) = phase t ((r : ℂ) * (e : ℂ)) := by
  unfold phase
  push_cast
  ring_nf

private theorem phase_at_neg (t : ℝ) (e : ℤ) :
    phase (-t) (e : ℂ) = phase t (-(e : ℂ)) := by
  unfold phase
  push_cast
  ring_nf

private theorem spectrumSum_extend (a : ℕ) (s : List (ℤ × ℕ)) (t : ℝ) :
    spectrumSum (extendSpectrum a s) t =
      spectrumSum s ((a : ℝ) * t) + (a : ℂ) * spectrumSum s (-t) := by
  induction s with
  | nil => simp [extendSpectrum, spectrumSum]
  | cons term s ih =>
    rcases term with ⟨e, w⟩
    simp only [extendSpectrum, spectrumSum, List.flatMap_cons, List.cons_append, List.nil_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, phase_at_mul, phase_at_neg]
    push_cast
    ring

/-- The normalized signed spectrum obeys the one-factor return recurrence. -/
theorem normalizedSpectrum_append (orders : List ℕ) (a : ℕ) (t : ℝ) :
    normalizedSpectrum (orders ++ [a]) t =
      (normalizedSpectrum orders ((a : ℝ) * t) +
        (a : ℂ) * normalizedSpectrum orders (-t)) / ((a : ℂ) + 1) := by
  have hw : (spectrumWeight orders : ℂ) ≠ 0 := by
    exact_mod_cast (List.prod_pos (by simp : ∀ x ∈ orders.map (· + 1), 0 < x)).ne'
  have ha : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  simp only [normalizedSpectrum, weightedSpectrum, List.foldl_append, List.foldl_cons,
    List.foldl_nil, spectrumSum_extend]
  simp only [spectrumWeight, List.map_append, List.prod_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    at hw ⊢
  field_simp

theorem pair_amplitude_eq_normalizedSpectrum (a b : ℕ) (u : Fin (a + 1) × Fin (b + 1)) (t : ℝ) :
    amplitude (pairGraph a b) u t = normalizedSpectrum [a,b] t := by
  rw [pairGraph, pair_amplitude]
  unfold normalizedSpectrum
  congr 1
  · simp [weightedSpectrum, extendSpectrum, spectrumSum]
    ring_nf
  · simp [spectrumWeight]

theorem triple_amplitude_eq_normalizedSpectrum (a b c : ℕ)
    (u : (Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) (t : ℝ) :
    amplitude (tripleGraph a b c) u t = normalizedSpectrum [a,b,c] t := by
  rw [tripleGraph, pairGraph, triple_amplitude]
  unfold normalizedSpectrum
  congr 1
  · simp [weightedSpectrum, extendSpectrum, spectrumSum]
    ring_nf
  · simp [spectrumWeight]
    ring

private def chebyshevTable : ℕ → List (List ℤ)
  | 0 => [[1]]
  | 1 => [[0, 1], [1]]
  | n + 2 =>
    let rows := chebyshevTable (n + 1)
    sub (0 :: scale 2 (rows[0]?.getD [])) (rows[1]?.getD []) :: rows

private def chebyshevCoeffs (degree k : ℕ) (rows : List (List ℤ)) : List ℤ :=
  rows[degree-k]?.getD []

private theorem chebyshevTable_value (x : ℝ) (degree j : ℕ) (hj : j ≤ degree) :
    value ((chebyshevTable degree)[j]?.getD []) x =
      (T ℝ ((degree - j : ℕ) : ℤ)).eval x := by
  induction degree using Nat.twoStepInduction generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [chebyshevTable]
  | one =>
    interval_cases j <;> simp [chebyshevTable]
  | more n ih₀ ih₁ =>
    cases j with
    | zero =>
      have h₀ := ih₁ 0 (by omega)
      have h₁ := ih₁ 1 (by omega)
      rw [show (n+1 : ℕ) - 1 = n by omega] at h₁
      simp only [Nat.sub_zero] at h₀ ⊢
      simp only [chebyshevTable, List.getElem?_cons_zero, Option.getD_some, value_sub,
        value_cons, Int.cast_zero, value_scale, Int.cast_ofNat, zero_add]
      rw [h₀, h₁]
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, T_add_two, eval_sub, eval_mul,
        eval_ofNat, eval_X]
      ring
    | succ j =>
      simp only [chebyshevTable, List.getElem?_cons_succ]
      rw [show n + 2 - (j + 1) = n + 1 - j by omega]
      exact ih₁ j (by omega)

private theorem chebyshevCoeffs_value (x : ℝ) {n k : ℕ} (hk : k ≤ n) :
    value (chebyshevCoeffs n k (chebyshevTable n)) x = (T ℝ (k : ℤ)).eval x := by
  rw [chebyshevCoeffs, chebyshevTable_value x n (n-k) (by omega),
    show n-(n-k) = k by omega]

private def sumCoeffs (ps : List (List ℤ)) : List ℤ := ps.foldr add []

private theorem value_sumCoeffs (ps : List (List ℤ)) (x : ℝ) :
    value (sumCoeffs ps) x = (ps.map (value · x)).sum := by
  induction ps with
  | nil => simp [sumCoeffs]
  | cons p ps ih =>
    change value (add p (sumCoeffs ps)) x = _
    rw [value_add, ih, List.map_cons, List.sum_cons]

private def frequencyPairs (s : List (ℤ × ℕ)) : List (ℤ × ℕ) :=
  s.flatMap fun (e,w) => s.map fun (f,v) => (e-f,w*v)

private def frequency (stride : ℕ) (e : ℤ) : ℕ := e.natAbs / stride

private def supports (stride degree : ℕ) (s : List (ℤ × ℕ)) : Bool :=
  (frequencyPairs s).all fun (e, _) => decide (e.natAbs % stride = 0 ∧ frequency stride e ≤ degree)

private def squaredCoeffs (s : List (ℤ × ℕ)) (stride degree : ℕ) : List ℤ :=
  let rows := chebyshevTable degree
  sumCoeffs ((frequencyPairs s).map fun (e, w) =>
    scale w (chebyshevCoeffs degree (frequency stride e) rows))

/-- The coefficients of `q² · |numerator|² - weight²` in the cosine variable. -/
def floorCoeffs (orders : List ℕ) (q degree : ℕ) : List ℤ :=
  sub (scale ((q : ℤ)^2)
    (squaredCoeffs (weightedSpectrum orders) (spectrumStride orders) degree))
    [((spectrumWeight orders : ℤ)^2)]

private theorem phase_sub_conj (t : ℝ) (e f : ℤ) :
    phase t (e : ℂ) * star (phase t (f : ℂ)) = phase t ((e-f : ℤ) : ℂ) := by
  change Complex.exp _ * (starRingEnd ℂ) (Complex.exp _) = Complex.exp _
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, Int.cast_sub]
  ring

private theorem phase_re_int (t : ℝ) (e : ℤ) :
    (phase t (e : ℂ)).re = Real.cos ((e : ℝ) * t) := by
  rw [phase, show Complex.I * (t : ℂ) * (e : ℂ) =
    ((e : ℝ) * t : ℝ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

private theorem sum_flatMap_real {α : Type} (s : List α) (f : α → List ℝ) :
    (s.flatMap f).sum = (s.map fun i => (f i).sum).sum := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem norm_spectrumSum_sq (s : List (ℤ × ℕ)) (t : ℝ) :
    ‖spectrumSum s t‖ ^ 2 =
      ((frequencyPairs s).map fun (e,w) => (w : ℝ) * Real.cos ((e : ℝ) * t)).sum := by
  have he (i j : ℤ × ℕ) :
      ((i.2 : ℂ) * phase t (i.1 : ℂ) * star ((j.2 : ℂ) * phase t (j.1 : ℂ))).re =
        ((i.2*j.2 : ℕ) : ℝ) * Real.cos (((i.1-j.1 : ℤ) : ℝ) * t) := by
    rw [show star ((j.2 : ℂ) * phase t (j.1 : ℂ)) =
      (j.2 : ℂ) * star (phase t (j.1 : ℂ)) by simp]
    rw [show (i.2 : ℂ) * phase t (i.1 : ℂ) * ((j.2 : ℂ) * star (phase t (j.1 : ℂ))) =
      ((i.2*j.2 : ℕ) : ℂ) * (phase t (i.1 : ℂ) * star (phase t (j.1 : ℂ))) by push_cast; ring]
    rw [phase_sub_conj]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, phase_re_int]
  have h := congrArg Complex.re (Complex.mul_conj (spectrumSum s t))
  simp only [Complex.ofReal_re] at h
  rw [← Complex.normSq_eq_norm_sq, ← h]
  simp only [spectrumSum, frequencyPairs, List.map_flatMap, sum_flatMap_real]
  rw [map_list_sum (starRingEnd ℂ)]
  rw [← List.sum_map_mul_right]
  change Complex.reCLM _ = _
  rw [map_list_sum Complex.reCLM, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.map_map]
  rw [← List.sum_map_mul_left, map_list_sum Complex.reCLM, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact he i j

private theorem cos_compressed (t : ℝ) (e : ℤ) (stride : ℕ) (hs : e.natAbs % stride = 0) :
    Real.cos ((frequency stride e : ℤ) * ((stride : ℝ) * t)) =
      Real.cos ((e : ℝ) * t) := by
  push_cast
  rw [← mul_assoc, ← Nat.cast_mul, frequency, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hs)]
  have h := congrArg Real.cos (abs_mul (e : ℝ) t)
  simp only [Real.cos_abs] at h
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, h]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, mul_neg, Real.cos_neg]

private theorem value_squaredCoeffs (s : List (ℤ × ℕ)) (stride degree : ℕ)
    (h : supports stride degree s = true) (t : ℝ) :
    value (squaredCoeffs s stride degree) (Real.cos ((stride : ℝ) * t)) =
      ‖spectrumSum s t‖ ^ 2 := by
  rw [norm_spectrumSum_sq, squaredCoeffs, value_sumCoeffs, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨e,w⟩ hmem
  have hi := of_decide_eq_true (List.all_eq_true.mp h _ hmem)
  simp only [Function.comp_apply, value_scale, Int.cast_natCast,
    chebyshevCoeffs_value _ hi.2, T_real_cos]
  congr 1
  simpa only [Int.cast_natCast] using cos_compressed t e stride hi.1

/-- Exact real polynomial identity at the compressed cosine argument. -/
theorem floorCoeffs_amplitude_identity (orders : List ℕ) (q degree : ℕ)
    (h : supports (spectrumStride orders) degree (weightedSpectrum orders) = true)
    (t : ℝ) :
    value (floorCoeffs orders q degree) (Real.cos ((spectrumStride orders : ℝ) * t)) =
      (q : ℝ)^2 * ‖spectrumSum (weightedSpectrum orders) t‖^2 - (spectrumWeight orders : ℝ)^2 := by
  rw [floorCoeffs, value_sub, value_scale, value_squaredCoeffs _ _ _ h]
  simp

/-- A positive floor polynomial at the compressed cosine bounds the return amplitude. -/
theorem floor_of_positive {orders : List ℕ} {q degree : ℕ}
    (hq : 0 < q)
    (hs : supports (spectrumStride orders) degree (weightedSpectrum orders) = true)
    {t : ℝ} (hp : 0 < value (floorCoeffs orders q degree)
      (Real.cos ((spectrumStride orders : ℝ) * t))) :
    (1 : ℝ) / q < ‖normalizedSpectrum orders t‖ := by
  rw [floorCoeffs_amplitude_identity orders q degree hs] at hp
  have hw : 0 < (spectrumWeight orders : ℝ) := by
    exact_mod_cast (List.prod_pos (by simp : ∀ x ∈ orders.map (· + 1), 0 < x))
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hmul : (spectrumWeight orders : ℝ) < (q : ℝ) *
      ‖spectrumSum (weightedSpectrum orders) t‖ := by
    apply (sq_lt_sq₀ hw.le (by positivity)).mp
    rw [mul_pow]
    exact sub_pos.mp hp
  rw [normalizedSpectrum, norm_div, Complex.norm_natCast, div_lt_div_iff₀ hq' hw, one_mul]
  rwa [mul_comm]

/-- Check divisibility of the frequencies and strict positivity on the full cosine interval. -/
def checkFloor (orders : List ℕ) (q degree : ℕ) (den : ℤ) (endpoints : List ℤ) : Bool :=
  decide (0 < q) && supports (spectrumStride orders) degree (weightedSpectrum orders) &&
    checkPartition (floorCoeffs orders q degree) den endpoints

theorem checkFloor_sound {orders : List ℕ} {q degree : ℕ} {den : ℤ} {endpoints : List ℤ}
    (h : checkFloor orders q degree den endpoints = true) (t : ℝ) :
    (1 : ℝ) / q < ‖normalizedSpectrum orders t‖ := by
  simp only [checkFloor, Bool.and_eq_true, decide_eq_true_eq] at h
  exact floor_of_positive h.1.1 h.1.2
    (checkPartition_sound h.2 (Real.cos_mem_Icc ((spectrumStride orders : ℝ) * t)))

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
