/- GID: D5/S3/Quantum/Recovery/Repetition/SyndromeContrast
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Repetition/SyndromeContrast
   mirror-E: none(waiver:finite-algebraic-proof)
   anchors: []
   utility: none
   digest: The physical repetition syndrome law and its exact total variation contrast. -/

import D5.S3.Quantum.Recovery.Repetition.OddRound

/-!
# Repetition syndrome contrast

Adjacent parity outcomes are indexed by their check bits. An outcome consists
of both basis words in its complementary pair, including at even-length ties.
-/

noncomputable section

open Finset
open scoped Matrix BigOperators

namespace D5.S3.Quantum.Recovery.Repetition.SyndromeContrast

open Round

set_option autoImplicit false

/-- The joint outcome of the adjacent ZZ checks on `m + 1` sites. -/
abbrev Syndrome (m : ℕ) := Fin m → Bool

/-- The Born mass of a joint outcome on the rotated, repetition-encoded input.
The diagonal joint spectral projector selects the computational basis words
with these check bits and acts on the physical state before any recovery. -/
def bornLaw {m : ℕ} (θ : Fin (m + 1) → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Syndrome m) : ℝ :=
  let V := rotation θ * encoding (m + 1)
  let σ := V * ρ * Vᴴ
  let P := Matrix.diagonal (fun E => if checks E = s then (1 : ℂ) else 0)
  (P * σ).trace.re

/-- The product-Bernoulli law pushed forward along the adjacent check map. -/
def baseline {m : ℕ} (θ : Fin (m + 1) → ℝ) (s : Syndrome m) : ℝ :=
  ∑ E with checks E = s, weight (fun j => Real.cos (θ j)) E

/-- The real part of the logical Pauli X expectation, `Tr(Xρ)`. -/
def logicalX (ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (ρ 0 1 + ρ 1 0).re

private def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- The product of the check signs on the disjoint adjacent pairs, starting at site zero. -/
def chi {m : ℕ} (s : Syndrome m) : ℝ :=
  ∏ j : Fin ((m + 1) / 2), bitSign (s ⟨2 * j.val, by have := j.isLt; omega⟩)

private theorem chi_cases {m : ℕ} (s : Syndrome m) : chi s = 1 ∨ chi s = -1 := by
  unfold chi bitSign
  rw [prod_ite, prod_const_one, mul_one, prod_const]
  rcases Nat.even_or_odd ((univ.filter fun j : Fin ((m + 1) / 2) =>
    s ⟨2 * j.val, by have := j.isLt; omega⟩ = true).card) with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

/-- The two masses obtained by recording only the sign of `chi`.
The true bin is the negative sign. -/
def chiLaw {m : ℕ} (μ : Syndrome m → ℝ) (b : Bool) : ℝ :=
  ∑ s with decide (chi s = -1) = b, μ s

private theorem checks_surjective (m : ℕ) : Function.Surjective (checks (m := m)) := by
  intro s
  let bits : Fin (m + 1) → Bool := Fin.induction false (fun j b => b ^^ s j)
  refine ⟨univ.filter (fun j => bits j = true), ?_⟩
  funext j
  have hf (i : Fin (m + 1)) :
      decide (i ∈ univ.filter (fun j => bits j = true)) = bits i := by simp
  simp only [checks, hf]
  have hstep : bits j.succ = (bits j.castSucc ^^ s j) := by
    simp only [bits, Fin.induction_succ]
  rw [hstep]
  cases bits j.castSucc <;> cases s j <;> rfl

private theorem syndrome_fiber {m : ℕ} (E : Finset (Fin (m + 1))) :
    (univ.filter fun F => checks F = checks E) = {E, Eᶜ} := by
  ext F
  rw [mem_filter_univ, eq_comm, checks_iff_pair]
  simp

private theorem word_ne_compl {m : ℕ} (E : Finset (Fin (m + 1))) :
    E ≠ Eᶜ := by
  intro h
  have h0 := Finset.ext_iff.mp h (0 : Fin (m + 1))
  simp only [mem_compl] at h0
  tauto

private theorem trace_pair (a b : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; b, a]
    (A * ρ * Aᴴ).trace =
      (star a * a + star b * b) * ρ.trace +
        (star a * b + star (star a * b)) * (ρ 0 1 + ρ 1 0) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_mul, star_star]
  ring

private theorem born_at_word {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.trace = 1) (E : Finset (Fin (m + 1))) :
    bornLaw θ ρ (checks E) = baseline θ (checks E) +
      2 * (star (amplitude θ E) * amplitude θ Eᶜ).re * logicalX ρ := by
  classical
  let V := rotation θ * encoding (m + 1)
  let a := amplitude θ E
  let b := amplitude θ Eᶜ
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; b, a]
  let w : Fin 2 → Finset (Fin (m + 1)) := fun i => if i = 0 then E else Eᶜ
  have hentries (i j : Fin 2) : V (w i) j = A i j := by
    change (rotation θ * encoding (m + 1)) (w i) j = _
    rw [rotation_encoding_apply]
    fin_cases i <;> fin_cases j <;> simp [w, A, a, b]
  have hdiag (i : Fin 2) : (V * ρ * Vᴴ) (w i) (w i) = (A * ρ * Aᴴ) i i := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hentries]
  have hn : E ∉ ({Eᶜ} : Finset (Finset (Fin (m + 1)))) := by
    exact fun he => word_ne_compl E (mem_singleton.mp he)
  have hsum : bornLaw θ ρ (checks E) = (A * ρ * Aᴴ).trace.re := by
    calc
      bornLaw θ ρ (checks E) = ∑ F with checks F = checks E, ((V * ρ * Vᴴ) F F).re := by
        simp only [bornLaw, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
          Complex.re_sum, ite_mul, one_mul, zero_mul, apply_ite Complex.re, Complex.zero_re,
          sum_filter, V]
      _ = (A * ρ * Aᴴ).trace.re := by
        rw [syndrome_fiber, sum_insert hn, sum_singleton]
        simp only [Matrix.trace, Fin.sum_univ_two, Complex.add_re, Matrix.diag_apply]
        rw [← hdiag 0, ← hdiag 1]
        simp only [w, ite_eq_left rfl, ite_eq_right (Ne.symm Fin.zero_ne_one)]
  rw [hsum, trace_pair, hρ, mul_one]
  change ((star (amplitude θ E) * amplitude θ E + star (amplitude θ Eᶜ) * amplitude θ Eᶜ) +
    (star a * b + star (star a * b)) * (ρ 0 1 + ρ 1 0)).re = _
  rw [squared_amplitude, squared_amplitude, Complex.add_re]
  simp only [baseline, syndrome_fiber, sum_insert hn,
    sum_singleton, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.add_im, Complex.conj_im, add_neg_cancel, zero_mul, sub_zero,
    logicalX, a, b]
  ring

private theorem chi_at_word {m : ℕ} (h : Even (m + 1)) (E : Finset (Fin (m + 1))) :
    chi (checks E) = (-1) ^ E.card := by
  let k := (m + 1) / 2
  have hk : k * 2 = m + 1 := by obtain ⟨l, hl⟩ := h; dsimp [k]; omega
  let e : Fin k × Fin 2 ≃ Fin (m + 1) := finProdFinEquiv.trans (finCongr hk)
  let f (i : Fin (m + 1)) : ℝ := bitSign (decide (i ∈ E))
  have hpair (j : Fin k) :
      bitSign (checks E ⟨2 * j.val, by have := j.isLt; omega⟩) =
        f (e (j, 0)) * f (e (j, 1)) := by
    have hzero : e (j, 0) = (⟨2 * j.val, by have := j.isLt; omega⟩ : Fin m).castSucc := by
      apply Fin.ext
      simp [e]
    have hone : e (j, 1) = (⟨2 * j.val, by have := j.isLt; omega⟩ : Fin m).succ := by
      apply Fin.ext
      simp [e, Nat.add_comm]
    rw [hzero, hone]
    unfold checks f
    generalize decide (_ ∈ E) = b₀
    generalize decide (_ ∈ E) = b₁
    cases b₀ <;> cases b₁ <;> norm_num [bitSign]
  calc
    chi (checks E) = ∏ j : Fin k, (f (e (j, 0)) * f (e (j, 1))) :=
      prod_congr rfl fun j _ => hpair j
    _ = ∏ i, f i := by
      calc
        _ = ∏ j : Fin k, ∏ b : Fin 2, f (e (j, b)) :=
          prod_congr rfl fun _ _ => (Fin.prod_univ_two _).symm
        _ = ∏ p : Fin k × Fin 2, f (e p) := (Fintype.prod_prod_type (fun p : Fin k × Fin 2 => f (e p))).symm
        _ = ∏ i, f i := Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = (-1) ^ E.card := by
      simp only [f, bitSign, decide_eq_true_eq]
      rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter, univ_inter]

/-- Odd length makes the complementary interference purely imaginary, so
the measured syndrome law is independent of the trace-one input. -/
theorem born_law_odd {m : ℕ} (h : Odd (m + 1)) (θ : Fin (m + 1) → ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.trace = 1) (s : Syndrome m) :
    bornLaw θ ρ s = baseline θ s := by
  obtain ⟨E, rfl⟩ := checks_surjective m s
  rw [born_at_word θ ρ hρ, mixed_amplitude]
  obtain ⟨r, hr⟩ := h
  have hi : (-Complex.I) ^ 2 = -1 := by simp [pow_two, Complex.I_mul_I]
  have hp : (-Complex.I) ^ (m + 1) = (-1 : ℂ) ^ r * -Complex.I := by
    calc
      _ = (-Complex.I) ^ (2 * r + 1) := congrArg (fun n : ℕ => (-Complex.I) ^ n) hr
      _ = _ := by rw [pow_add, pow_mul, hi, pow_one]
  rw [hp]
  simp only [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.I_re, neg_zero]
  ring

/-- For even length the physical law adds the signed complementary
interference to the product-Bernoulli pushforward. -/
theorem born_law_even {m : ℕ} (h : Even (m + 1)) (θ : Fin (m + 1) → ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.trace = 1) (s : Syndrome m) :
    bornLaw θ ρ s = baseline θ s +
      ((-1 : ℝ) ^ ((m + 1) / 2) / 2 ^ m) * chi s *
        (∏ j, Real.sin (θ j)) * logicalX ρ := by
  obtain ⟨E, rfl⟩ := checks_surjective m s
  rw [born_at_word θ ρ hρ, mixed_amplitude, chi_at_word h]
  obtain ⟨r, hr⟩ := h
  have hi : (-Complex.I) ^ 2 = -1 := by simp [pow_two, Complex.I_mul_I]
  have hp : (-Complex.I) ^ (m + 1) = (-1 : ℂ) ^ ((m + 1) / 2) := by
    calc
      _ = (-Complex.I) ^ (2 * ((m + 1) / 2)) := by congr 1; omega
      _ = _ := by rw [pow_mul, hi]
  rw [hp]
  simp only [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin, pow_succ (2 : ℝ) m]
  ring

private theorem even_difference {m : ℕ} (h : Even (m + 1)) (θ : Fin (m + 1) → ℝ)
    (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.trace = 1) (hσ : σ.trace = 1)
    (s : Syndrome m) :
    bornLaw θ ρ s - bornLaw θ σ s = chi s *
      (((-1 : ℝ) ^ ((m + 1) / 2) / 2 ^ m) *
        (∏ j, Real.sin (θ j)) * (logicalX ρ - logicalX σ)) := by
  rw [born_law_even h θ ρ hρ, born_law_even h θ σ hσ]
  ring

/-- The total variation of the full even-length syndrome, with the convention
that the distance is half the finite sum of absolute mass differences. -/
theorem born_law_even_tv {m : ℕ} (h : Even (m + 1)) (θ : Fin (m + 1) → ℝ)
    (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.trace = 1) (hσ : σ.trace = 1) :
    (1 / 2 : ℝ) * ∑ s, |bornLaw θ ρ s - bornLaw θ σ s| =
      (1 / 2 : ℝ) * |∏ j, Real.sin (θ j)| * |logicalX ρ - logicalX σ| := by
  have hsign (s : Syndrome m) : |chi s| = 1 := by
    rcases chi_cases s with hs | hs <;> rw [hs] <;> norm_num
  simp_rw [show ∀ s, |bornLaw θ ρ s - bornLaw θ σ s| =
      |∏ j, Real.sin (θ j)| * |logicalX ρ - logicalX σ| / 2 ^ m by
    intro s
    rw [even_difference h θ ρ σ hρ hσ]
    simp only [abs_mul, hsign, one_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring]
  rw [sum_const, card_univ, Fintype.card_fun]
  simp only [Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- Compressing the measured syndrome to the product sign preserves total
variation for any pair of trace-one inputs. -/
theorem chi_preserves_tv {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (ρ σ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.trace = 1) (hσ : σ.trace = 1) :
    (1 / 2 : ℝ) * ∑ b, |chiLaw (bornLaw θ ρ) b - chiLaw (bornLaw θ σ) b| =
      (1 / 2 : ℝ) * ∑ s, |bornLaw θ ρ s - bornLaw θ σ s| := by
  classical
  rcases Nat.even_or_odd (m + 1) with he | ho
  · let c : ℝ := ((-1 : ℝ) ^ ((m + 1) / 2) / 2 ^ m) *
      (∏ j, Real.sin (θ j)) * (logicalX ρ - logicalX σ)
    let bin (b : Bool) := univ.filter (fun s : Syndrome m => decide (chi s = -1) = b)
    have hχ (b : Bool) (s : Syndrome m) (hs : s ∈ bin b) : chi s = bitSign b := by
      have hb := (mem_filter.mp hs).2
      rcases chi_cases s with h | h <;> simp [h] at hb <;> simp [bitSign, h, ← hb]
    have hf (b : Bool) :
        |chiLaw (bornLaw θ ρ) b - chiLaw (bornLaw θ σ) b| =
          ∑ s ∈ bin b, |bornLaw θ ρ s - bornLaw θ σ s| := by
      have hdiff (s : Syndrome m) (hs : s ∈ bin b) :
          bornLaw θ ρ s - bornLaw θ σ s = bitSign b * c := by
        rw [even_difference he θ ρ σ hρ hσ, hχ b s hs]
      unfold chiLaw
      rw [← sum_sub_distrib]
      change |∑ s ∈ bin b, (bornLaw θ ρ s - bornLaw θ σ s)| = _
      rw [sum_congr rfl hdiff, sum_congr rfl (fun s hs => congrArg abs (hdiff s hs))]
      simp only [sum_const, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    simp_rw [hf]
    congr 1
    exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  · have hsame : bornLaw θ ρ = bornLaw θ σ := by
      funext s
      rw [born_law_odd ho θ ρ hρ, born_law_odd ho θ σ hσ]
    simp [hsame]

/-- The logical X eigenstates `|+⟩` and `|−⟩`, represented by their normalized
projectors, have even-length syndrome distance equal to the absolute sine product. -/
theorem x_eigenstates_even_tv {m : ℕ} (h : Even (m + 1)) (θ : Fin (m + 1) → ℝ) :
    let plus : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • !![1, 1; 1, 1]
    let minus : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • !![1, -1; -1, 1]
    (1 / 2 : ℝ) * ∑ s, |bornLaw θ plus s - bornLaw θ minus s| =
      |∏ j, Real.sin (θ j)| := by
  dsimp only
  rw [born_law_even_tv h θ
    (hρ := by norm_num [Matrix.trace, Fin.sum_univ_two])
    (hσ := by norm_num [Matrix.trace, Fin.sum_univ_two])]
  norm_num [logicalX, ← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_neg,
    ← Complex.ofReal_div, ← Complex.ofReal_add]
  ring

#print axioms born_law_odd
#print axioms born_law_even
#print axioms born_law_even_tv
#print axioms chi_preserves_tv
#print axioms x_eigenstates_even_tv

end D5.S3.Quantum.Recovery.Repetition.SyndromeContrast
