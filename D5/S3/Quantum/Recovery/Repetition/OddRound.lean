/- GID: D5/S3/Quantum/Recovery/Repetition/OddRound
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Repetition/OddRound
   mirror-E: none(waiver:finite-algebraic-proof)
   anchors: []
   utility: none
   digest: Complementary error branches of an odd repetition round under local X rotations. -/

import D5.S3.Quantum.Recovery.Repetition.InverseCompatibility

/-!
# Odd repetition round

A computational basis word is represented by the finite set of its one bits.
A syndrome frame maps the logical zero to the minimum-weight word and the
logical one to its complement. Tensor entries are products of one-site entries.
-/

noncomputable section

open Finset
open scoped Matrix BigOperators

namespace D5.S3.Quantum.Recovery.Repetition.OddRound

set_option autoImplicit false

/-- One entry of the local rotation `cos(θ/2) I - i sin(θ/2) X`. -/
def localEntry (θ : ℝ) (flip : Bool) : ℂ :=
  if flip then -Complex.I * (Real.sin (θ / 2) : ℂ) else Real.cos (θ / 2)

end D5.S3.Quantum.Recovery.Repetition.OddRound

namespace D5.S3.Quantum.Recovery.Repetition.Round

set_option autoImplicit false

open OddRound (localEntry)

/-- The adjacent parity bit is one when the adjacent physical bits differ. -/
def checks {m : ℕ} (E : Finset (Fin (m + 1))) (j : Fin m) : Bool :=
  decide (j.castSucc ∈ E) ^^ decide (j.succ ∈ E)

private theorem checks_compl {m : ℕ} (E : Finset (Fin (m + 1))) : checks Eᶜ = checks E := by
  funext j
  by_cases h : j.castSucc ∈ E <;> by_cases k : j.succ ∈ E <;> simp [checks, h, k]

private theorem eq_of_checks_of_head {m : ℕ} {E F : Finset (Fin (m + 1))}
    (h : checks E = checks F) (h0 : (0 : Fin (m + 1)) ∈ E ↔ 0 ∈ F) :
    E = F := by
  ext j
  induction j using Fin.induction with
  | zero => exact h0
  | succ j ih =>
    have hj := congrFun h j
    unfold checks at hj
    rw [show decide (j.castSucc ∈ E) = decide (j.castSucc ∈ F) by simp [ih]] at hj
    by_cases hb : j.castSucc ∈ F <;>
      by_cases he : j.succ ∈ E <;> by_cases hf : j.succ ∈ F <;>
      simp_all

/-- The words in a joint check outcome are exactly a word and its complement. -/
theorem checks_iff_pair {m : ℕ} (E F : Finset (Fin (m + 1))) :
    checks E = checks F ↔ F = E ∨ F = Eᶜ := by
  constructor
  · intro h
    by_cases h0 : ((0 : Fin (m + 1)) ∈ F ↔ 0 ∈ E)
    · exact Or.inl (eq_of_checks_of_head h.symm h0)
    · exact Or.inr (eq_of_checks_of_head ((checks_compl E).trans h).symm (by simp; tauto))
  · rintro (rfl | rfl)
    · rfl
    · exact (checks_compl E).symm

/-- The full tensor product in the computational basis. -/
def rotation {n : ℕ} (θ : Fin n → ℝ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  fun w v => ∏ j, localEntry (θ j) (decide (j ∈ w) ^^ decide (j ∈ v))

/-- The repetition encoding sends a basis bit to the word constant at that bit. -/
def encoding (n : ℕ) : Matrix (Finset (Fin n)) (Fin 2) ℂ :=
  fun w b => if w = (if b = 0 then ∅ else ∅ᶜ) then 1 else 0

/-- The amplitude of a given flip pattern. -/
def amplitude {n : ℕ} (θ : Fin n → ℝ) (E : Finset (Fin n)) : ℂ :=
  ∏ j, localEntry (θ j) (decide (j ∈ E))

/-- Encoding and rotating selects the error amplitude relative to the repeated bit. -/
theorem rotation_encoding_apply {n : ℕ} (θ : Fin n → ℝ) (E : Finset (Fin n)) (b : Fin 2) :
    (rotation θ * encoding n) E b =
      if b = 0 then amplitude θ E else amplitude θ Eᶜ := by
  classical
  simp only [Matrix.mul_apply, encoding, mul_ite, mul_one, mul_zero, sum_ite_eq']
  fin_cases b <;> simp [rotation, amplitude]

/-- The product law of independent error signs with the given site means. -/
def weight {n : ℕ} (x : Fin n → ℝ) (E : Finset (Fin n)) : ℝ :=
  ∏ j, (1 + if j ∈ E then -x j else x j) / 2

/-- The squared flip amplitude gives the corresponding independent error weight. -/
theorem squared_amplitude {n : ℕ} (θ : Fin n → ℝ) (E : Finset (Fin n)) :
    star (amplitude θ E) * amplitude θ E = (weight (fun j => Real.cos (θ j)) E : ℂ) := by
  simp only [amplitude, weight, star_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  apply prod_congr rfl
  intro j _
  have hc := Real.cos_two_mul (θ j / 2)
  have hs := Real.sin_sq_add_cos_sq (θ j / 2)
  rw [show 2 * (θ j / 2) = θ j by ring] at hc
  by_cases h : j ∈ E
  · simp only [localEntry, h, decide_true, ite_true, Complex.star_def, map_mul, map_neg,
      Complex.conj_I, neg_neg, Complex.conj_ofReal]
    rw [show (1 + -Real.cos (θ j)) / 2 = Real.sin (θ j / 2) ^ 2 by linarith]
    rw [Complex.ofReal_pow]
    linear_combination - (Real.sin (θ j / 2) : ℂ) ^ 2 * Complex.I_mul_I
  · simp only [localEntry, h, decide_false, Bool.false_eq_true, ite_false,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    nlinarith only [hc]

/-- The complementary product retains the full length-dependent complex phase. -/
theorem mixed_amplitude {n : ℕ} (θ : Fin n → ℝ) (E : Finset (Fin n)) :
    star (amplitude θ E) * amplitude θ Eᶜ =
      ((-1 : ℂ) ^ E.card * (-Complex.I) ^ n) *
        ((∏ j, Real.sin (θ j) / 2 : ℝ) : ℂ) := by
  simp only [amplitude, star_prod, ← Finset.prod_mul_distrib]
  have hlocal (j : Fin n) :
      star (localEntry (θ j) (decide (j ∈ E))) *
        localEntry (θ j) (decide (j ∈ Eᶜ)) =
      ((if j ∈ E then -1 else 1) * -Complex.I) * (Real.sin (θ j) / 2 : ℝ) := by
    have hs := Real.sin_two_mul (θ j / 2)
    rw [show 2 * (θ j / 2) = θ j by ring] at hs
    have hhalf : Real.sin (θ j) / 2 =
        Real.sin (θ j / 2) * Real.cos (θ j / 2) := by rw [hs]; ring
    by_cases h : j ∈ E <;>
      simp only [localEntry, h, mem_compl, not_true_eq_false, not_false_eq_true,
        decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        hhalf, Complex.ofReal_mul] <;> ring
  simp_rw [hlocal]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_ite, prod_const, prod_const_one, mul_one]
  have hE : (univ.filter (· ∈ E)) = E := by ext j; simp
  rw [hE, Complex.ofReal_prod]

/-- Every adjacent parity tuple has a physical representative. -/
theorem checks_surjective (m : ℕ) : Function.Surjective (checks (m := m)) := by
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

/-- The physical sign at one site of the error word. -/
def siteSign {n : ℕ} (E : Finset (Fin n)) (j : Fin n) : ℝ :=
  if j ∈ E then -1 else 1

/-- The product of signs at the selected endpoints. -/
def endpointCharacter {n : ℕ} (T E : Finset (Fin n)) : ℝ :=
  ∏ j ∈ T, siteSign E j

/-- The selected sign moment of the independent product law factors over its sites. -/
theorem weighted_character {n : ℕ} (x : Fin n → ℝ) (T : Finset (Fin n)) :
    ∑ E : Finset (Fin n), weight x E * endpointCharacter T E = ∏ j ∈ T, x j := by
  let f (j : Fin n) := ((1 - x j) / 2) * (if j ∈ T then -1 else 1)
  let g (j : Fin n) := (1 + x j) / 2
  have h := Fintype.prod_add f g
  have hfg (j : Fin n) : f j + g j = if j ∈ T then x j else 1 := by
    by_cases hj : j ∈ T <;> simp [f, g, hj] <;> ring
  simp_rw [hfg] at h
  rw [prod_ite, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter] at h
  rw [h]
  apply sum_congr rfl
  intro E _
  have hchar : endpointCharacter T E =
      ∏ j, if j ∈ T then siteSign E j else 1 := by
    unfold endpointCharacter
    rw [prod_ite, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]
  rw [hchar, weight, ← prod_mul_distrib, ← prod_compl_mul_prod E, mul_comm]
  congr 1
  · exact prod_congr rfl fun j hj => by simp [f, siteSign, hj, sub_eq_add_neg]
  · exact prod_congr rfl fun j hj => by simp [g, siteSign, mem_compl.mp hj]

end D5.S3.Quantum.Recovery.Repetition.Round

namespace D5.S3.Quantum.Recovery.Repetition.OddRound

open OrthogonalSyndromeDecoding InverseCompatibility

set_option autoImplicit false

/-- Computational basis words on (2r+1) sites. -/
abbrev Word (r : ℕ) := Finset (Fin (2 * r + 1))

/-- The unique low-weight representative of a syndrome. -/
abbrev Representative (r : ℕ) := {E : Word r // E.card ≤ r}

/-- The word obtained by applying the representative error to a codeword. -/
def word {r : ℕ} (E : Representative r) (b : Fin 2) : Word r :=
  if b = 0 then E.val else E.valᶜ

private theorem word_injective (r : ℕ) :
    Function.Injective (fun p : Representative r × Fin 2 => word p.1 p.2) := by
  rintro ⟨E, b⟩ ⟨F, c⟩ h
  fin_cases b <;> fin_cases c
  · exact Prod.ext (Subtype.ext (by simpa [word] using h)) rfl
  · have hcard := congrArg Finset.card h
    simp [word, card_compl] at hcard
    have := E.property
    have := F.property
    omega
  · have hcard := congrArg Finset.card h
    simp [word, card_compl] at hcard
    have := E.property
    have := F.property
    omega
  · exact Prod.ext (Subtype.ext (by simpa [word] using h)) rfl

private theorem word_surjective (r : ℕ) :
    Function.Surjective (fun p : Representative r × Fin 2 => word p.1 p.2) := by
  intro E
  by_cases h : E.card ≤ r
  · exact ⟨(⟨E, h⟩, 0), by simp [word]⟩
  · have hc : Eᶜ.card ≤ r := by simp [card_compl]; omega
    exact ⟨(⟨Eᶜ, hc⟩, 1), by simp [word]⟩

/-- Every physical basis word occurs once in the minimum-weight syndrome frame. -/
def wordEquiv (r : ℕ) : Representative r × Fin 2 ≃ Word r :=
  Equiv.ofBijective _ ⟨word_injective r, word_surjective r⟩

/-- The adjacent parity bit is one when the adjacent physical bits differ. -/
def checks {r : ℕ} (E : Word r) (j : Fin (2 * r)) : Bool :=
  decide (j.castSucc ∈ E) ^^ decide (j.succ ∈ E)

/-- The isometry that applies the representative error to a repeated logical bit. -/
def frame {r : ℕ} (E : Representative r) : Matrix (Word r) (Fin 2) ℂ :=
  fun w b => if w = word E b then 1 else 0

private theorem frame_left_mul {r : ℕ} {d : Type*} (E : Representative r)
    (A : Matrix (Word r) d ℂ) (i : Fin 2) (j : d) :
    ((frame E)ᴴ * A) i j = A (word E i) j := by
  classical
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, frame]

private theorem frame_orthogonal (r : ℕ) : OrthogonalSyndromes (frame (r := r)) := by
  intro E F
  ext i j
  rw [frame_left_mul]
  have h : word E i = word F j ↔ E = F ∧ i = j := by
    constructor
    · intro hw
      have hp := (word_injective r) (a₁ := (E, i)) (a₂ := (F, j)) hw
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  change (if word E i = word F j then (1 : ℂ) else 0) = _
  rw [if_congr h rfl rfl]
  by_cases hEF : E = F <;> simp [hEF, Matrix.one_apply]

/-- The full tensor product in the computational basis. -/
def rotation {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) : Matrix (Word r) (Word r) ℂ :=
  fun w v => ∏ j, localEntry (θ j) (decide (j ∈ w) ^^ decide (j ∈ v))

/-- The amplitude of a given flip pattern. -/
def amplitude {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) (E : Word r) : ℂ :=
  ∏ j, localEntry (θ j) (decide (j ∈ E))

/-- The unrotated repetition encoding. -/
def encoding (r : ℕ) : Matrix (Word r) (Fin 2) ℂ :=
  frame (⟨∅, by simp⟩ : Representative r)

private abbrev X : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i = j then 0 else 1

/-- Corrected branch in the logical basis. -/
def branch {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) (E : Representative r) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (frame E)ᴴ * (rotation θ * encoding r)

private theorem branch_entry {r : ℕ} (θ : Fin (2 * r + 1) → ℝ)
    (E : Representative r) (i j : Fin 2) :
    branch θ E i j = if i = j then amplitude θ E.val else amplitude θ E.valᶜ := by
  unfold branch
  rw [frame_left_mul]
  change (Round.rotation θ * Round.encoding (2 * r + 1)) (word E i) j = _
  rw [Round.rotation_encoding_apply]
  fin_cases i <;> fin_cases j <;> simp [word, amplitude, Round.amplitude]

/-- The actual adjacent-check fibers are complementary pairs. The minimum-weight
frames are orthogonal and the corrected tensor rotation has exactly two amplitudes. -/
theorem complementary_syndrome_recovery (r : ℕ) :
    (∀ E F : Word r, checks E = checks F ↔ F = E ∨ F = Eᶜ) ∧
    OrthogonalSyndromes (frame (r := r)) ∧
    ∀ (θ : Fin (2 * r + 1) → ℝ) (E : Representative r),
      branch θ E = amplitude θ E.val • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        amplitude θ E.valᶜ • X := by
  refine ⟨Round.checks_iff_pair, frame_orthogonal r, fun θ E => ?_⟩
  ext i j
  rw [branch_entry]
  by_cases h : i = j <;> simp [X, h]

/-- Apply the physical rotation to the encoded input, then correct and forget the syndrome. -/
def decodedRound {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let V := rotation θ * encoding r
  syndromeDecoding (frame (r := r)) (V * ρ * Vᴴ)

/-- The product law of independent error signs with the given site means. -/
def weight {r : ℕ} (x : Fin (2 * r + 1) → ℝ) (E : Word r) : ℝ :=
  ∏ j, (1 + if j ∈ E then -x j else x j) / 2

/-- Majority sign averaged under the product law. -/
def majority {r : ℕ} (x : Fin (2 * r + 1) → ℝ) : ℝ :=
  ∑ E : Representative r, (weight x E.val - weight x E.valᶜ)

/-- Tie probability of (2r) independent fair signs. -/
def tie (r : ℕ) : ℝ := (Nat.choose (2 * r) r : ℝ) / 2 ^ (2 * r)

private theorem squared_amplitude {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) (E : Word r) :
    star (amplitude θ E) * amplitude θ E = (weight (fun j => Real.cos (θ j)) E : ℂ) :=
  Round.squared_amplitude θ E

private theorem mixed_amplitude {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) (E : Word r) :
    star (amplitude θ E) * amplitude θ Eᶜ =
      Complex.I * ((-1 : ℝ) ^ (r + E.card + 1) *
        ∏ j, Real.sin (θ j) / 2 : ℝ) := by
  change star (Round.amplitude θ E) * Round.amplitude θ Eᶜ = _
  rw [Round.mixed_amplitude, pow_add (-Complex.I), pow_mul]
  have hi : (-Complex.I) ^ 2 = -1 := by simp [pow_two, Complex.I_mul_I]
  rw [hi, pow_one, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, pow_add, pow_add, pow_one]
  ring

private theorem branch_expansion {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) (E : Representative r)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    branch θ E * ρ * (branch θ E)ᴴ =
      (weight (fun j => Real.cos (θ j)) E.val : ℂ) • ρ +
      (weight (fun j => Real.cos (θ j)) E.valᶜ : ℂ) • (X * ρ * X) +
      (star (amplitude θ E.val) * amplitude θ E.valᶜ) • (X * ρ - ρ * X) := by
  have hcross : star (amplitude θ E.valᶜ) * amplitude θ E.val =
      -(star (amplitude θ E.val) * amplitude θ E.valᶜ) := by
    have h := congrArg star (mixed_amplitude θ E.val)
    rw [mixed_amplitude]
    rw [star_mul, star_star] at h
    simpa only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal,
      neg_mul] using h
  have move (a b c : ℂ) : a * c * star b = (star b * a) * c := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, branch_entry,
      Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_eq_left, ite_eq_right,
      Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, X, one_mul, zero_mul, add_zero, zero_add] <;>
    simp only [add_mul, move, squared_amplitude, hcross] <;> ring

/-- The two classical error weights in a syndrome sum to its input-independent probability. -/
def syndromeWeight {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) (E : Representative r) : ℝ :=
  let x := fun j => Real.cos (θ j)
  weight x E.val + weight x E.valᶜ

private theorem branch_gram {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) (E : Representative r) :
    (branch θ E)ᴴ * branch θ E = (syndromeWeight θ E : ℂ) • 1 := by
  have hcomm : (branch θ E)ᴴ * branch θ E = branch θ E * (branch θ E)ᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        branch_entry] <;> ring
  rw [hcomm]
  rw [show branch θ E * (branch θ E)ᴴ = branch θ E * 1 * (branch θ E)ᴴ by simp]
  rw [branch_expansion]
  have hx : X * (1 : Matrix (Fin 2) (Fin 2) ℂ) * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [hx]
  simp [syndromeWeight, add_smul]

private theorem weight_total {r : ℕ} (x : Fin (2 * r + 1) → ℝ) :
    ∑ E : Word r, weight x E = 1 := by
  simpa [weight, Round.weight, Round.endpointCharacter, sub_eq_add_neg] using
    Round.weighted_character x ∅

private theorem paired_total {r : ℕ} (x : Fin (2 * r + 1) → ℝ) :
    ∑ E : Representative r, (weight x E.val + weight x E.valᶜ) = 1 := by
  rw [← weight_total x]
  let f : Representative r × Fin 2 → ℝ := fun p => weight x (word p.1 p.2)
  rw [← Fintype.sum_equiv (wordEquiv r) f (weight x) (fun _ => rfl),
    Fintype.sum_prod_type]
  simp [f, Fin.sum_univ_two, word]

private theorem alternating_representatives (r : ℕ) :
    ∑ E : Representative r, (-1 : ℝ) ^ E.val.card =
      (-1 : ℝ) ^ r * (Nat.choose (2 * r) r : ℝ) := by
  have hgroup := sum_fiberwise_eq_sum_filter (univ : Finset (Word r)) (range (r + 1))
    Finset.card (fun E => (-1 : ℝ) ^ E.card)
  have hcount (k : ℕ) :
      ∑ E : Word r with E.card = k, (-1 : ℝ) ^ E.card =
        (-1 : ℝ) ^ k * (Nat.choose (2 * r + 1) k : ℝ) := by
    have hset : (univ.filter (fun E : Word r => E.card = k)) =
        (univ : Finset (Fin (2 * r + 1))).powersetCard k := by
      ext E
      simp [mem_powersetCard]
    calc
      _ = ∑ _E ∈ univ.filter (fun E : Word r => E.card = k), (-1 : ℝ) ^ k :=
        sum_congr rfl fun E hE => by rw [(mem_filter.mp hE).2]
      _ = _ := by rw [hset]; simp [card_powersetCard, mul_comm]
  calc
    _ = ∑ E : Word r with E.card ≤ r, (-1 : ℝ) ^ E.card :=
      (sum_subtype _ (fun E => mem_filter_univ E) _).symm
    _ = ∑ k ∈ range (r + 1), (-1 : ℝ) ^ k * (Nat.choose (2 * r + 1) k : ℝ) := by
      simpa only [hcount, mem_range, Nat.lt_succ_iff] using hgroup.symm
    _ = _ := by exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := 2*r) (m := r))

private theorem cross_total {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) :
    ∑ E : Representative r, star (amplitude θ E.val) * amplitude θ E.valᶜ =
      Complex.I * ((-(tie r / 2) * ∏ j, Real.sin (θ j) : ℝ) : ℂ) := by
  have hsign (k : ℕ) : (-1 : ℝ) ^ (r + k + 1) = -((-1 : ℝ) ^ r) * (-1 : ℝ) ^ k := by
    rw [pow_add, pow_one, pow_add]
    ring
  simp_rw [mixed_amplitude, hsign]
  rw [← mul_sum, ← Complex.ofReal_sum]
  congr 1
  congr 1
  simp_rw [mul_assoc]
  rw [← mul_sum, ← sum_mul, alternating_representatives]
  have hp : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
    rw [← mul_pow]
    norm_num
  rw [Finset.prod_div_distrib, prod_const, card_univ, Fintype.card_fin, pow_succ, tie]
  calc
    _ = -((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) *
      ((Nat.choose (2 * r) r : ℝ) / 2 ^ (2 * r) / 2) * ∏ j, Real.sin (θ j) := by ring
    _ = _ := by rw [hp]; ring

/-- The actual odd repetition round has the majority bias and signed coherent coefficient.
The same branches give the input-independent syndrome probabilities. -/
theorem decoded_round_normal {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) :
    (∀ E : Representative r, (branch θ E)ᴴ * branch θ E = (syndromeWeight θ E : ℂ) • 1) ∧
    ∀ ρ, decodedRound θ ρ =
      normalChannel (majority (fun j => Real.cos (θ j)))
        (-(tie r / 2) * ∏ j, Real.sin (θ j)) ρ := by
  refine ⟨branch_gram θ, fun ρ => ?_⟩
  have hterm (E : Representative r) :
      (frame E)ᴴ * ((rotation θ * encoding r) * ρ * (rotation θ * encoding r)ᴴ) * frame E =
        branch θ E * ρ * (branch θ E)ᴴ := by
    simp only [branch, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  simp only [decodedRound, syndromeDecoding, hterm, branch_expansion, sum_add_distrib,
    ← sum_smul, ← Complex.ofReal_sum, cross_total, normalChannel]
  have htotal := paired_total (fun j => Real.cos (θ j))
  simp only [sum_add_distrib] at htotal
  simp only [majority, sum_sub_distrib]
  rw [show (1 + ((∑ E : Representative r, weight (fun j => Real.cos (θ j)) E.val) -
        ∑ E : Representative r, weight (fun j => Real.cos (θ j)) E.valᶜ)) / 2 =
      ∑ E : Representative r, weight (fun j => Real.cos (θ j)) E.val by linarith,
    show (1 - ((∑ E : Representative r, weight (fun j => Real.cos (θ j)) E.val) -
        ∑ E : Representative r, weight (fun j => Real.cos (θ j)) E.valᶜ)) / 2 =
      ∑ E : Representative r, weight (fun j => Real.cos (θ j)) E.valᶜ by linarith]

#print axioms complementary_syndrome_recovery
#print axioms decoded_round_normal

end D5.S3.Quantum.Recovery.Repetition.OddRound
