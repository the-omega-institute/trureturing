/- GID: D5/S3/VertexAlgebra/Modules/RankOne/ActualHeisenbergTwistedJ
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/RankOne/ActualHeisenbergTwistedJ
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Twisted rank-one Heisenberg generator action. -/

import D5.S3.VertexAlgebra.HalfFock.NormFourLowestGrades
import D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockParityField
import D5.S3.VertexAlgebra.LatticeEnergyGrading

set_option autoImplicit false

open private current_ground_nonneg current_X_nonneg from
  D5.S3.VertexAlgebra.HalfFock.NormFourLowestGrades
open private polynomialField_one from
  D5.S3.VertexAlgebra.LatticeHalfFockCorrectedConformal

/-!
The rank-one state and diagonal coefficient follow Toshiyuki Abe,
*Fusion Rules for the Free Bosonic Orbifold Vertex Operator Algebra*,
Theorem 4.5(2), Step 2 (doi:10.1006/jabr.2000.8311).

The calculation restricts the current to one normalized coordinate,
with an arbitrary vector in the original finite twisted ground representation.
-/

namespace D5.S3.VertexAlgebra.HalfFock.ActualHeisenbergTwistedJ

open LatticeGeneratingFieldLocality LatticeHalfFock
open LatticeHalfFockChargedTensorCoefficients LatticeHalfFockFockNormalField
open LatticeHalfFockFiniteCorrection LatticeHalfFockCorrectedField
open LatticeHalfFockCorrectedConformal MvPolynomial
open scoped BigOperators TensorProduct

noncomputable section

variable (D : LatticeData) (hu : IsUnit D.G.det)

private abbrev gram (i : Fin D.rank) : ℂ := (D.G i i : ℂ)

/-- The oscillator vacuum in the literal twisted module, with arbitrary ground factor. -/
def evenGround (g : ActualGround D hu) : ActualTensor D hu :=
  (1 : Oscillator D) ⊗ₜ[ℂ] g

/-- The first oscillator in one coordinate, at physical frequency −1/2. -/
def oddGround (i : Fin D.rank) (g : ActualGround D hu) : ActualTensor D hu :=
  (X (i, 0) : Oscillator D) ⊗ₜ[ℂ] g

private abbrev seed : NativeField D hu :=
  FieldNormalProduct.identityField

private theorem jet_even_nonneg (index : Index D) (m : ℤ) (hm : 0 ≤ m)
    (g : ActualGround D hu) :
    jetCurrent D hu index m (evenGround D hu g) = 0 := by
  simp [jetCurrent, evenGround, tensorCurrent, tensorEnd,
    current_ground_nonneg D index.1 m hm]

private theorem jet_odd_nonneg (index : Index D) (i : Fin D.rank) (m : ℤ) (hm : 0 ≤ m)
    (g : ActualGround D hu) :
    jetCurrent D hu index m (oddGround D hu i g) =
      if m = 0 then (jetScalar index.2 m * ((D.G index.1 i : ℂ) / 2)) • evenGround D hu g
      else 0 := by
  simp only [jetCurrent, LinearMap.smul_apply, oddGround, tensorCurrent, tensorEnd,
    TensorProduct.map_tmul, LinearMap.id_apply, current_X_nonneg D _ _ m hm]
  split_ifs <;> simp [evenGround, TensorProduct.smul_tmul', smul_smul]

private theorem jet_even_neg_one (i : Fin D.rank) (a : ℕ) (g : ActualGround D hu) :
    jetCurrent D hu (i, a) (-1) (evenGround D hu g) =
      jetScalar a (-1) • oddGround D hu i g := by
  have h := current_negative D i 0
  change current D i (-1) = _ at h
  simp [jetCurrent, evenGround, oddGround, tensorCurrent, tensorEnd, h]

/- Normal ordering applies all nonnegative modes before any creation.
On the vacuum each nonnegative mode kills. -/
private theorem right_even_bound (g : ActualGround D hu) (word : List (Index D))
    (modes : ModeTuple D word)
    (hne : rightAction D hu word modes (evenGround D hu g) ≠ 0) :
    modeSum D word modes ≤ -(word.length : ℤ) := by
  induction word with
  | nil => simp [modeSum]
  | cons index word ih =>
    rcases modes with ⟨m, rest⟩
    by_cases hm : m < 0
    · simp only [rightAction, ite_eq_left hm] at hne
      have := ih rest hne
      simp only [modeSum, List.length_cons, Nat.cast_succ]
      omega
    · simp [rightAction, hm, jet_even_nonneg D hu index m (by omega) g] at hne

/- On the first oscillator the only possible nonnegative mode is index 0,
and its action gives a scalar times the vacuum. -/
private theorem right_odd_bound (i : Fin D.rank) (g : ActualGround D hu)
    (word : List (Index D)) (modes : ModeTuple D word)
    (hne : rightAction D hu word modes (oddGround D hu i g) ≠ 0) :
    modeSum D word modes ≤ -(word.length : ℤ) + 1 := by
  induction word with
  | nil => simp [modeSum]
  | cons index word ih =>
    rcases modes with ⟨m, rest⟩
    by_cases hm : m < 0
    · simp only [rightAction, ite_eq_left hm] at hne
      have := ih rest hne
      simp only [modeSum, List.length_cons, Nat.cast_succ]
      omega
    · simp only [rightAction, ite_eq_right hm, Module.End.mul_apply,
        jet_odd_nonneg D hu index i m (by omega) g] at hne
      by_cases hz : m = 0
      · simp only [ite_eq_left hz, map_smul] at hne
        have hv : rightAction D hu word rest (evenGround D hu g) ≠ 0 := by
          intro h
          exact hne (by rw [h, smul_zero])
        have := right_even_bound D hu g word rest hv
        simp only [modeSum, List.length_cons, Nat.cast_succ]
        omega
      · simp [hz] at hne

private theorem jetShift_weight (word : List (Index D)) :
    jetShift D word = 2 * (wordWeight D word : ℤ) + word.length := by
  induction word with
  | nil => simp [jetShift, wordWeight]
  | cons index word ih =>
    simp only [jetShift, ih, wordWeight, List.map_cons, List.sum_cons,
      sourceWeight, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

private theorem flat_zeroMode (word : List (Index D)) (modes : ModeTuple D word)
    (v : ActualTensor D hu) :
    flatTerm D hu (seed D hu) word (-2 * (wordWeight D word : ℤ)) v modes =
      if 2 * modeSum D word modes + (word.length : ℤ) = 0 then
        leftAction D hu word modes (rightAction D hu word modes v)
      else 0 := by
  rw [flatTerm, flatCoefficient_factorization]
  simp only [Module.End.mul_apply, current_identity_coefficient, jetShift_weight]
  rw [show -2 * (wordWeight D word : ℤ) + 2 * modeSum D word modes +
    (2 * (wordWeight D word : ℤ) + word.length) =
    2 * modeSum D word modes + word.length by ring]
  split_ifs <;> simp

private theorem word_even (word : List (Index D)) (hw : word ≠ []) (g : ActualGround D hu) :
    (wordField D hu (seed D hu) word).coeff (-2 * (wordWeight D word : ℤ))
      (evenGround D hu g) = 0 := by
  rw [wordField_coefficient]
  apply finsum_eq_zero_of_forall_eq_zero
  intro modes
  rw [flat_zeroMode]
  split_ifs with he
  · have hn : 0 < word.length := List.length_pos_iff.mpr hw
    have hz : rightAction D hu word modes (evenGround D hu g) = 0 := by
      by_contra h
      have := right_even_bound D hu g word modes h
      omega
    rw [hz, map_zero]
  · rfl

private theorem word_odd_long (i : Fin D.rank) (word : List (Index D))
    (hw : 2 < word.length) (g : ActualGround D hu) :
    (wordField D hu (seed D hu) word).coeff (-2 * (wordWeight D word : ℤ))
      (oddGround D hu i g) = 0 := by
  rw [wordField_coefficient]
  apply finsum_eq_zero_of_forall_eq_zero
  intro modes
  rw [flat_zeroMode]
  split_ifs with he
  · have hz : rightAction D hu word modes (oddGround D hu i g) = 0 := by
      by_contra h
      have := right_odd_bound D hu i g word modes h
      omega
    rw [hz, map_zero]
  · rfl

private theorem word_pair_odd (i : Fin D.rank) (a b : ℕ) (g : ActualGround D hu) :
    (wordField D hu (seed D hu) [(i, a), (i, b)]).coeff
      (-2 * (wordWeight D [(i, a), (i, b)] : ℤ)) (oddGround D hu i g) =
      ((jetScalar a (-1) * jetScalar b 0 + jetScalar a 0 * jetScalar b (-1)) *
        (gram D i / 2)) • oddGround D hu i g := by
  classical
  let word : List (Index D) := [(i, a), (i, b)]
  let v := oddGround D hu i g
  let left : ModeTuple D word := (-1, 0, ())
  let right : ModeTuple D word := (0, -1, ())
  let term := flatTerm D hu (seed D hu) word (-2 * (wordWeight D word : ℤ)) v
  have support : Function.support term ⊆ (↑({left, right} : Finset (ModeTuple D word)) : Set _) := by
    rintro ⟨m, n, ⟨⟩⟩ hn
    change term (m, n, ()) ≠ 0 at hn
    have hsum : m + n = -1 := by
      by_contra hs
      apply hn
      dsimp only [term]
      rw [flat_zeroMode, ite_eq_right]
      · simp [word, modeSum] at hs ⊢
        omega
    have hm : m ≤ 0 := by
      by_contra! hm
      apply hn
      dsimp only [term]
      rw [flat_zeroMode]
      simp [word, rightAction, show ¬ m < 0 by omega, show n < 0 by omega, v,
        jet_odd_nonneg D hu (i, a) i m (by omega) g, show m ≠ 0 by omega]
    have hn' : n ≤ 0 := by
      by_contra! hp
      apply hn
      dsimp only [term]
      rw [flat_zeroMode]
      simp [word, rightAction, show m < 0 by omega, show ¬ n < 0 by omega, v,
        jet_odd_nonneg D hu (i, b) i n (by omega) g, show n ≠ 0 by omega]
    change (m, n, ()) ∈ ({left, right} : Finset (ModeTuple D word))
    have hcases : (m = -1 ∧ n = 0) ∨ (m = 0 ∧ n = -1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [left, right]
  change (wordField D hu (seed D hu) word).coeff _ v = _
  rw [wordField_coefficient]
  change (∑ᶠ modes, term modes) = _
  rw [finsum_eq_sum_of_support_subset _ support, Finset.sum_insert (by
    rw [Finset.mem_singleton]
    intro h
    have h' := congrArg Prod.fst h
    change (-1 : ℤ) = 0 at h'
    omega),
    Finset.sum_singleton]
  dsimp only [term]
  rw [flat_zeroMode, flat_zeroMode]
  have h₁ : 2 * modeSum D word left + (word.length : ℤ) = 0 := by rfl
  have h₂ : 2 * modeSum D word right + (word.length : ℤ) = 0 := by rfl
  rw [ite_eq_left h₁, ite_eq_left h₂]
  simp only [left, right, word, leftAction, rightAction, show (-1 : ℤ) < 0 by decide,
    show ¬ (0 : ℤ) < 0 by decide, ite_true, ite_false, Module.End.mul_apply,
    Module.End.one_apply, v, jet_odd_nonneg D hu (i, a) i 0 (by decide) g,
    jet_odd_nonneg D hu (i, b) i 0 (by decide) g, ite_true,
    map_smul, jet_even_neg_one, smul_smul, ← add_smul]
  congr 1
  ring_nf

private def wordExponent : List (Index D) → (Index D →₀ ℕ)
  | [] => 0
  | index :: tail => wordExponent tail + Finsupp.single index 1

private def wordMonomial : List (Index D) → Oscillator D
  | [] => 1
  | index :: tail => X index * wordMonomial tail

private theorem wordMonomial_eq (word : List (Index D)) :
    monomial (wordExponent D word) 1 = wordMonomial D word := by
  induction word with
  | nil => simp [wordExponent, wordMonomial]
  | cons index tail ih =>
    rw [wordExponent, monomial_add_single, ih, pow_one, wordMonomial, mul_comm]

private theorem occurrences_word (word : List (Index D)) :
    ((wordExponent D word).toMultiset : Multiset (Index D)) = word := by
  induction word with
  | nil => simp [wordExponent]
  | cons index tail ih =>
    rw [wordExponent, Finsupp.toMultiset_add, ih]
    simp only [Finsupp.toMultiset_single, one_smul]
    rw [add_comm, Multiset.singleton_add]
    rfl

private theorem normal_word (word : List (Index D)) :
    polynomialField D hu 0 (wordMonomial D word) = wordField D hu (seed D hu) word := by
  rw [← wordMonomial_eq, polynomialField_monomial_public, current_charged_zero_identity]
  apply wordField_perm
  rw [← Multiset.coe_eq_coe]
  simp [LatticeHalfFockFockNormalField.occurrences, occurrences_word]

private theorem corr_word (word : List (Index D)) :
    Corr D 0 (wordMonomial D word) =
      shiftCoefficients D (optionEquivLeft ℂ (Index D) (correctionWord D 0 word)) := by
  rw [← wordMonomial_eq]
  apply Corr_monomial_enumeration
  rw [← Multiset.coe_eq_coe]
  simp [LatticeAllStateField.occurrences, occurrences_word]

private theorem correctedSum_term (s : ℕ) (p : Oscillator D) :
    correctedSum D hu 0 (shiftCoefficients D (Polynomial.C p * Polynomial.X ^ s)) =
      shiftField D hu s (polynomialField D hu 0 p) := by
  have h : shiftCoefficients D (Polynomial.C p * Polynomial.X ^ s) = Finsupp.single s p := by
    apply Finsupp.ext
    intro n
    change (Polynomial.C p * Polynomial.X ^ s).coeff n = _
    rw [Polynomial.coeff_C_mul_X_pow]
    simp only [Finsupp.single_apply, eq_comm]
  rw [h, correctedSum, Finsupp.lsum_single, LinearMap.comp_apply]

private theorem shift_zero (A : NativeField D hu) : shiftField D hu 0 A = A := by
  apply HVertexOperator.coeff_inj
  funext e
  rw [shiftField_coefficient_public]
  simp

private theorem correction_pair (i : Fin D.rank) (a b : ℕ) :
    correctionWord D 0 [(i, a), (i, b)] =
      X (some (i, a)) * X (some (i, b)) +
        C (pairScalar (a + 1) (b + 1) * gram D i) * X none ^ ((a + 1) + (b + 1)) := by
  rw [correctionWord_matching]
  simp [labelledRemainders, correctionWord, insertion, singletonPolynomial,
    LatticeGeneratingFieldLocality.bilinear, pairPolynomial, sourceWeight]

private theorem correction_four (i : Fin D.rank) :
    correctionWord D 0 (List.replicate 4 (i, 0)) =
      X (some (i, 0)) ^ 4 +
        C ((3 / 4 : ℂ) * gram D i) * X (some (i, 0)) ^ 2 * X none ^ 2 +
        C ((3 / 64 : ℂ) * gram D i ^ 2) * X none ^ 4 := by
  have hp : pairScalar 1 1 = (1 / 8 : ℂ) := by
    norm_num [pairScalar, halfBinomial]
  simp [List.replicate_succ, correctionWord_matching,
    show correctionWord D 0 [] = 1 from rfl, labelledRemainders, singletonPolynomial,
    LatticeGeneratingFieldLocality.bilinear, pairPolynomial, sourceWeight, hp,
    map_mul, map_pow]
  have hc₁ : C (σ := Option (Index D)) (3 / 4 : ℂ) = 6 * C (1 / 8 : ℂ) := by
    simpa only [map_mul, map_ofNat] using congrArg (C (σ := Option (Index D)))
      (show (3 / 4 : ℂ) = 6 * (1 / 8) by norm_num)
  have hc₂ : C (σ := Option (Index D)) (3 / 64 : ℂ) = 3 * C (1 / 8 : ℂ) ^ 2 := by
    simpa only [map_mul, map_ofNat, map_pow] using congrArg (C (σ := Option (Index D)))
      (show (3 / 64 : ℂ) = 3 * (1 / 8) ^ 2 by norm_num)
  rw [hc₁, hc₂]
  ring_nf

private theorem corrected_pair (i : Fin D.rank) (a b : ℕ) :
    correctedField D hu (Finsupp.single 0 (X (i, a) * X (i, b))) =
      wordField D hu (seed D hu) [(i, a), (i, b)] +
        (pairScalar (a + 1) (b + 1) * gram D i) •
          shiftField D hu ((a + 1) + (b + 1)) (seed D hu) := by
  have hw : wordMonomial D [(i, a), (i, b)] = X (i, a) * X (i, b) := by
    simp [wordMonomial]
  rw [← hw, correctedField, Finsupp.lsum_single, correctedPolynomial,
    LinearMap.comp_apply, corr_word, correction_pair]
  simp only [map_add, map_mul, map_pow, optionEquivLeft_X_some,
    optionEquivLeft_X_none, optionEquivLeft_C]
  simp only [← Polynomial.C_mul, ← MvPolynomial.C_mul]
  rw [← mul_one (Polynomial.C (X (i, a) * X (i, b))),
    ← pow_zero (Polynomial.X : Polynomial (Oscillator D))]
  rw [correctedSum_term, correctedSum_term, shift_zero, ← hw, normal_word]
  have hc : C (pairScalar (a + 1) (b + 1) * gram D i) =
      (pairScalar (a + 1) (b + 1) * gram D i) • (1 : Oscillator D) := by
    simp [smul_eq_C_mul]
  rw [hc, map_smul, map_smul, polynomialField_one, current_charged_zero_identity]

private theorem corrected_four (i : Fin D.rank) :
    correctedField D hu (Finsupp.single 0 (X (i, 0) ^ 4)) =
      wordField D hu (seed D hu) (List.replicate 4 (i, 0)) +
        ((3 / 4 : ℂ) * gram D i) • shiftField D hu 2
          (wordField D hu (seed D hu) [(i, 0), (i, 0)]) +
        ((3 / 64 : ℂ) * gram D i ^ 2) • shiftField D hu 4 (seed D hu) := by
  have hw : wordMonomial D (List.replicate 4 (i, 0)) = X (i, 0) ^ 4 := by
    simp [wordMonomial, pow_succ']
  have hp : wordMonomial D [(i, 0), (i, 0)] = X (i, 0) ^ 2 := by
    simp [wordMonomial, pow_two]
  rw [← hw, correctedField, Finsupp.lsum_single, correctedPolynomial,
    LinearMap.comp_apply, corr_word, correction_four]
  simp only [map_add, map_mul, map_pow, optionEquivLeft_X_some,
    optionEquivLeft_X_none, optionEquivLeft_C]
  simp only [← Polynomial.C_pow, ← Polynomial.C_mul, ← MvPolynomial.C_mul,
    ← MvPolynomial.C_pow]
  rw [← mul_one (Polynomial.C (X (i, 0) ^ 4)),
    ← pow_zero (Polynomial.X : Polynomial (Oscillator D))]
  rw [correctedSum_term, correctedSum_term,
    correctedSum_term, shift_zero, ← hw, normal_word, ← smul_eq_C_mul, map_smul,
    map_smul, ← hp, normal_word]
  have hc : C ((3 / 64 : ℂ) * gram D i ^ 2) =
      ((3 / 64 : ℂ) * gram D i ^ 2) • (1 : Oscillator D) := by
    simp [smul_eq_C_mul]
  rw [hc, map_smul, map_smul, polynomialField_one, current_charged_zero_identity]

/-- Native Hahn exponents double the physical exponents: the zero mode
of a homogeneous weight-`k` state lies at exponent `-2*k`. -/
def twistedZeroMode (k : ℕ) : Carrier D →ₗ[ℂ] Module.End ℂ (ActualTensor D hu) where
  toFun p := (correctedField D hu p).coeff (-2 * (k : ℤ))
  map_add' p q := by simp
  map_smul' c p := by simp

private def neutralZeroMode (k : ℕ) :
    Oscillator D →ₗ[ℂ] Module.End ℂ (ActualTensor D hu) :=
  (twistedZeroMode D hu k).comp (Finsupp.lsingle 0)

private theorem pair_even (i : Fin D.rank) (a b : ℕ) (g : ActualGround D hu) :
    neutralZeroMode D hu ((a + 1) + (b + 1)) (X (i, a) * X (i, b)) (evenGround D hu g) =
      (pairScalar (a + 1) (b + 1) * gram D i) • evenGround D hu g := by
  change (correctedField D hu (Finsupp.single 0 (X (i, a) * X (i, b)))).coeff _ _ = _
  rw [corrected_pair]
  simp only [map_add, Pi.add_apply, LinearMap.add_apply, map_smul, Pi.smul_apply,
    LinearMap.smul_apply, shiftField_coefficient_public,
    show ∀ k : ℕ, -2 * (k : ℤ) + 2 * (k : ℤ) = 0 by intro k; ring,
    current_identity_coefficient, ite_true]
  have hw : wordWeight D [(i, a), (i, b)] = (a + 1) + (b + 1) := by
    simp [wordWeight, sourceWeight]
  rw [← hw, word_even D hu [(i, a), (i, b)] (by simp) g, zero_add]

private theorem pair_odd (i : Fin D.rank) (a b : ℕ) (g : ActualGround D hu) :
    neutralZeroMode D hu ((a + 1) + (b + 1)) (X (i, a) * X (i, b)) (oddGround D hu i g) =
      (((jetScalar a (-1) * jetScalar b 0 + jetScalar a 0 * jetScalar b (-1)) *
        (gram D i / 2)) + (pairScalar (a + 1) (b + 1) * gram D i)) • oddGround D hu i g := by
  change (correctedField D hu (Finsupp.single 0 (X (i, a) * X (i, b)))).coeff _ _ = _
  rw [corrected_pair]
  simp only [map_add, Pi.add_apply, LinearMap.add_apply, map_smul, Pi.smul_apply,
    LinearMap.smul_apply, shiftField_coefficient_public,
    show ∀ k : ℕ, -2 * (k : ℤ) + 2 * (k : ℤ) = 0 by intro k; ring,
    current_identity_coefficient, ite_true]
  have hw : wordWeight D [(i, a), (i, b)] = (a + 1) + (b + 1) := by
    simp [wordWeight, sourceWeight]
  rw [← hw, word_pair_odd, add_smul]

private theorem four_even (i : Fin D.rank) (g : ActualGround D hu) :
    neutralZeroMode D hu 4 (X (i, 0) ^ 4) (evenGround D hu g) =
      ((3 / 64 : ℂ) * gram D i ^ 2) • evenGround D hu g := by
  change (correctedField D hu (Finsupp.single 0 (X (i, 0) ^ 4))).coeff (-8) _ = _
  rw [corrected_four]
  have h₄ := word_even D hu (List.replicate 4 (i, 0)) (by simp) g
  have h₂ := word_even D hu [(i, 0), (i, 0)] (by simp) g
  change (wordField D hu (seed D hu) (List.replicate 4 (i, 0))).coeff (-8) _ = 0 at h₄
  change (wordField D hu (seed D hu) [(i, 0), (i, 0)]).coeff (-4) _ = 0 at h₂
  simp only [map_add, Pi.add_apply, LinearMap.add_apply, map_smul, Pi.smul_apply,
    LinearMap.smul_apply, shiftField_coefficient_public,
    show (-8 : ℤ) + 2 * ((2 : ℕ) : ℤ) = -4 by decide,
    show (-8 : ℤ) + 2 * ((4 : ℕ) : ℤ) = 0 by decide,
    current_identity_coefficient, ite_true, h₄, h₂, smul_zero, add_zero, zero_add]

private theorem four_odd (i : Fin D.rank) (g : ActualGround D hu) :
    neutralZeroMode D hu 4 (X (i, 0) ^ 4) (oddGround D hu i g) =
      ((3 / 4 + 3 / 64 : ℂ) * gram D i ^ 2) • oddGround D hu i g := by
  change (correctedField D hu (Finsupp.single 0 (X (i, 0) ^ 4))).coeff (-8) _ = _
  rw [corrected_four]
  have h₄ := word_odd_long D hu i (List.replicate 4 (i, 0)) (by simp) g
  have h₂ := word_pair_odd D hu i 0 0 g
  change (wordField D hu (seed D hu) (List.replicate 4 (i, 0))).coeff (-8) _ = 0 at h₄
  change (wordField D hu (seed D hu) [(i, 0), (i, 0)]).coeff (-4) _ = _ at h₂
  simp only [map_add, Pi.add_apply, LinearMap.add_apply, map_smul, Pi.smul_apply,
    LinearMap.smul_apply, shiftField_coefficient_public,
    show (-8 : ℤ) + 2 * ((2 : ℕ) : ℤ) = -4 by decide,
    show (-8 : ℤ) + 2 * ((4 : ℕ) : ℤ) = 0 by decide,
    current_identity_coefficient, ite_true, h₄, h₂, zero_add, smul_smul, ← add_smul]
  norm_num [jetScalar]
  congr 1
  ring_nf

/-- The weight-four state in the original zero charge slice.
`s` scales the chosen coordinate to a unit current when `s^2 * Gᵢᵢ = 1`. -/
def J (i : Fin D.rank) (s : ℂ) : Carrier D :=
  (Finsupp.lsingle 0 : Oscillator D →ₗ[ℂ] Carrier D)
    (s ^ 4 • X (i, 0) ^ 4 - (2 * s ^ 2) • (X (i, 2) * X (i, 0)) +
      (3 / 2 * s ^ 2) • (X (i, 1) * X (i, 1)))

/-- The rank-one conformal vector for the same normalized current. -/
def omega (i : Fin D.rank) (s : ℂ) : Carrier D :=
  (Finsupp.lsingle 0 : Oscillator D →ₗ[ℂ] Carrier D)
    ((s ^ 2 / 2) • (X (i, 0) * X (i, 0)))

open LatticePositiveEnergy in
private theorem neutralWord_grade (word : List (Index D)) :
    (Finsupp.single (0 : Charge D) (wordMonomial D word) : Carrier D) ∈
      grade D (wordWeight D word : ℤ) := by
  have he : oscillatorEnergy (wordExponent D word) = wordWeight D word := by
    induction word with
    | nil => simp [wordExponent, oscillatorEnergy, wordWeight]
    | cons index tail ih =>
      simp only [wordExponent, oscillatorEnergy, map_add, Finsupp.weight_single] at ih ⊢
      simpa [wordWeight, sourceWeight, add_comm, ← ih, oscillatorEnergy]
  rw [grade_eq_span, ← wordMonomial_eq]
  apply Submodule.subset_span
  exact ⟨(0, wordExponent D word), by simp [LatticePositiveEnergy.energy, chargeEnergy, LatticeGeneratingFieldLocality.bilinear, he], carrierBasis_apply D _⟩

open LatticePositiveEnergy in
theorem J_grade (i : Fin D.rank) (s : ℂ) : J D i s ∈ grade D 4 := by
  have quartic := neutralWord_grade D (List.replicate 4 (i, 0))
  have derivativePair := neutralWord_grade D [(i, 2), (i, 0)]
  have firstJets := neutralWord_grade D [(i, 1), (i, 1)]
  have h₄ : (Finsupp.single 0 (X (i, 0) ^ 4) : Carrier D) ∈ grade D 4 := by
    simpa [wordMonomial, wordWeight, sourceWeight, pow_succ'] using quartic
  have h₃₁ : (Finsupp.single 0 (X (i, 2) * X (i, 0)) : Carrier D) ∈ grade D 4 := by
    simpa [wordMonomial, wordWeight, sourceWeight] using derivativePair
  have h₂₂ : (Finsupp.single 0 (X (i, 1) * X (i, 1)) : Carrier D) ∈ grade D 4 := by
    simpa [wordMonomial, wordWeight, sourceWeight] using firstJets
  simp only [J, map_add, map_sub, map_smul, Finsupp.lsingle_apply]
  exact (grade D 4).add_mem
    ((grade D 4).sub_mem ((grade D 4).smul_mem _ h₄) ((grade D 4).smul_mem _ h₃₁))
    ((grade D 4).smul_mem _ h₂₂)

open LatticePositiveEnergy in
theorem omega_grade (i : Fin D.rank) (s : ℂ) : omega D i s ∈ grade D 2 := by
  have h₂ : (Finsupp.single 0 (X (i, 0) * X (i, 0)) : Carrier D) ∈ grade D 2 := by
    simpa [wordMonomial, wordWeight, sourceWeight] using neutralWord_grade D [(i, 0), (i, 0)]
  simpa only [omega, map_smul, Finsupp.lsingle_apply] using (grade D 2).smul_mem (s ^ 2 / 2) h₂

theorem J_even (i : Fin D.rank) (s : ℂ) (unit : s ^ 2 * (D.G i i : ℂ) = 1)
    (g : ActualGround D hu) :
    twistedZeroMode D hu 4 (J D i s) (evenGround D hu g) =
      (3 / 128 : ℂ) • evenGround D hu g := by
  change neutralZeroMode D hu 4
    (s ^ 4 • X (i, 0) ^ 4 - (2 * s ^ 2) • (X (i, 2) * X (i, 0)) +
      (3 / 2 * s ^ 2) • (X (i, 1) * X (i, 1))) (evenGround D hu g) = _
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, four_even D hu i g, pair_even D hu i 2 0 g,
    pair_even D hu i 1 1 g, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  norm_num [pairScalar, halfBinomial, Finset.prod_range_succ]
  change s ^ 2 * gram D i = 1 at unit
  linear_combination ((3 / 64 : ℂ) * (s ^ 2 * gram D i + 1) -
    3 / 128) * unit

theorem J_odd (i : Fin D.rank) (s : ℂ) (unit : s ^ 2 * (D.G i i : ℂ) = 1)
    (g : ActualGround D hu) :
    twistedZeroMode D hu 4 (J D i s) (oddGround D hu i g) =
      (-45 / 128 : ℂ) • oddGround D hu i g := by
  change neutralZeroMode D hu 4
    (s ^ 4 • X (i, 0) ^ 4 - (2 * s ^ 2) • (X (i, 2) * X (i, 0)) +
      (3 / 2 * s ^ 2) • (X (i, 1) * X (i, 1))) (oddGround D hu i g) = _
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, four_odd D hu i g, pair_odd D hu i 2 0 g,
    pair_odd D hu i 1 1 g, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  norm_num [jetScalar, pairScalar, halfBinomial, Finset.prod_range_succ]
  change s ^ 2 * gram D i = 1 at unit
  linear_combination ((51 / 64 : ℂ) * (s ^ 2 * gram D i + 1) -
    147 / 128) * unit

theorem omega_even (i : Fin D.rank) (s : ℂ) (unit : s ^ 2 * (D.G i i : ℂ) = 1)
    (g : ActualGround D hu) :
    twistedZeroMode D hu 2 (omega D i s) (evenGround D hu g) =
      (1 / 16 : ℂ) • evenGround D hu g := by
  change neutralZeroMode D hu 2 ((s ^ 2 / 2) • (X (i, 0) * X (i, 0))) (evenGround D hu g) = _
  simp only [map_smul, LinearMap.smul_apply, pair_even D hu i 0 0 g, smul_smul]
  congr 1
  norm_num [pairScalar, halfBinomial, Finset.prod_range_succ]
  change s ^ 2 * gram D i = 1 at unit
  linear_combination (1 / 16 : ℂ) * unit

theorem omega_odd (i : Fin D.rank) (s : ℂ) (unit : s ^ 2 * (D.G i i : ℂ) = 1)
    (g : ActualGround D hu) :
    twistedZeroMode D hu 2 (omega D i s) (oddGround D hu i g) =
      (9 / 16 : ℂ) • oddGround D hu i g := by
  change neutralZeroMode D hu 2 ((s ^ 2 / 2) • (X (i, 0) * X (i, 0))) (oddGround D hu i g) = _
  simp only [map_smul, LinearMap.smul_apply, pair_odd D hu i 0 0 g, smul_smul]
  congr 1
  norm_num [jetScalar, pairScalar, halfBinomial, Finset.prod_range_succ]
  change s ^ 2 * gram D i = 1 at unit
  linear_combination (9 / 16 : ℂ) * unit


open LatticeInvolution LatticeHalfFockParityT LatticeHalfFockParityField
open scoped VertexOperator

theorem J_fixed (i : Fin D.rank) (s : ℂ) : J D i s ∈ fixedSpace D := by
  rw [mem_fixedSpace]
  change thetaLinear D (Finsupp.single 0 _) = _
  simp only [J, Finsupp.lsingle_apply, theta_single, neg_zero, map_add, map_sub, map_mul,
    map_pow, sigma_smul, sigma_X, neg_mul_neg]
  rw [show ∀ p : Oscillator D, (-p) ^ 4 = p ^ 4 by intro p; ring]
  simp only [Finsupp.single_add, Finsupp.single_sub]

theorem omega_fixed (i : Fin D.rank) (s : ℂ) : omega D i s ∈ fixedSpace D := by
  rw [mem_fixedSpace]
  change thetaLinear D (Finsupp.single 0 _) = _
  simp [omega, map_mul]

theorem evenGround_mem (g : ActualGround D hu) : evenGround D hu g ∈ paritySpace D hu 1 := by
  simp only [paritySpace, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, one_smul, sub_eq_zero]
  simp [evenGround, actualParity, sigmaLinear]

theorem oddGround_mem (i : Fin D.rank) (g : ActualGround D hu) :
    oddGround D hu i g ∈ paritySpace D hu (-1) := by
  simp only [paritySpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, neg_one_smul, sub_eq_zero]
  simp [oddGround, actualParity, sigmaLinear, TensorProduct.neg_tmul]

/-- The ordinary mode indexed by `k-1` on the literal fixed-source parity slice. -/
theorem fixedParitySlice_zeroMode (k : ℕ) (p : FixedCarrier D) (sign : ℂ)
    (v : paritySpace D hu sign) :
    (((fixedParitySlice D hu sign p)[[((k : ℤ) - 1)]]) v).val =
      twistedZeroMode D hu k p.val v.val := by
  change (correctedField D hu p.val).coeff (2 * (-((k : ℤ) - 1) - 1)) v.val =
    (correctedField D hu p.val).coeff (-2 * (k : ℤ)) v.val
  rw [show 2 * (-((k : ℤ) - 1) - 1) = -2 * (k : ℤ) by ring]

theorem J_even_slice (i : Fin D.rank) (s : ℂ) (unit : s ^ 2 * (D.G i i : ℂ) = 1)
    (g : ActualGround D hu) :
    let j : FixedCarrier D := ⟨J D i s, J_fixed D i s⟩
    let v : paritySpace D hu 1 := ⟨evenGround D hu g, evenGround_mem D hu g⟩
    ((fixedParitySlice D hu 1 j)[[3]]) v = (3 / 128 : ℂ) • v := by
  intro j v
  apply Subtype.ext
  exact (fixedParitySlice_zeroMode D hu 4 j 1 v).trans (J_even D hu i s unit g)

theorem J_odd_slice (i : Fin D.rank) (s : ℂ) (unit : s ^ 2 * (D.G i i : ℂ) = 1)
    (g : ActualGround D hu) :
    let j : FixedCarrier D := ⟨J D i s, J_fixed D i s⟩
    let v : paritySpace D hu (-1) := ⟨oddGround D hu i g, oddGround_mem D hu i g⟩
    ((fixedParitySlice D hu (-1) j)[[3]]) v = (-45 / 128 : ℂ) • v := by
  intro j v
  apply Subtype.ext
  exact (fixedParitySlice_zeroMode D hu 4 j (-1) v).trans (J_odd D hu i s unit g)

/-- The operator whose top eigenvalue is the coefficient in Abe's diagonal relation. -/
def diagonalObstruction (i : Fin D.rank) (s : ℂ) : Module.End ℂ (ActualTensor D hu) :=
  twistedZeroMode D hu 4 (J D i s) -
    (4 : ℂ) • (twistedZeroMode D hu 2 (omega D i s)) ^ 2 +
    twistedZeroMode D hu 2 (omega D i s)

theorem diagonalObstruction_even (i : Fin D.rank) (s : ℂ)
    (unit : s ^ 2 * (D.G i i : ℂ) = 1) (g : ActualGround D hu) :
    diagonalObstruction D hu i s (evenGround D hu g) =
      (9 / 128 : ℂ) • evenGround D hu g := by
  simp only [diagonalObstruction, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    pow_two, Module.End.mul_apply, J_even D hu i s unit g, omega_even D hu i s unit g,
    map_smul, smul_smul]
  module

theorem diagonalObstruction_odd (i : Fin D.rank) (s : ℂ)
    (unit : s ^ 2 * (D.G i i : ℂ) = 1) (g : ActualGround D hu) :
    diagonalObstruction D hu i s (oddGround D hu i g) =
      (-135 / 128 : ℂ) • oddGround D hu i g := by
  simp only [diagonalObstruction, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    pow_two, Module.End.mul_apply, J_odd D hu i s unit g, omega_odd D hu i s unit g,
    map_smul, smul_smul]
  module

private def readGround (exponent : Index D →₀ ℕ) :
    ActualTensor D hu →ₗ[ℂ] ActualGround D hu :=
  (TensorProduct.lid ℂ (ActualGround D hu)).toLinearMap.comp
    (TensorProduct.map (MvPolynomial.lcoeff ℂ exponent) LinearMap.id)

theorem diagonalObstruction_even_ne_zero (i : Fin D.rank) (s : ℂ)
    (unit : s ^ 2 * (D.G i i : ℂ) = 1) (g : ActualGround D hu) (hg : g ≠ 0) :
    diagonalObstruction D hu i s (evenGround D hu g) ≠ 0 := by
  have hv : evenGround D hu g ≠ 0 := by
    intro h
    have h' := congrArg (readGround D hu 0) h
    exact hg (by simpa [readGround, evenGround, MvPolynomial.lcoeff] using h')
  rw [diagonalObstruction_even D hu i s unit]
  exact smul_ne_zero (by norm_num) hv

theorem diagonalObstruction_odd_ne_zero (i : Fin D.rank) (s : ℂ)
    (unit : s ^ 2 * (D.G i i : ℂ) = 1) (g : ActualGround D hu) (hg : g ≠ 0) :
    diagonalObstruction D hu i s (oddGround D hu i g) ≠ 0 := by
  have hv : oddGround D hu i g ≠ 0 := by
    intro h
    have h' := congrArg (readGround D hu (Finsupp.single (i, 0) 1)) h
    exact hg (by simpa [readGround, oddGround, MvPolynomial.lcoeff, MvPolynomial.X] using h')
  rw [diagonalObstruction_odd D hu i s unit]
  exact smul_ne_zero (by norm_num) hv

end
end D5.S3.VertexAlgebra.HalfFock.ActualHeisenbergTwistedJ

#print axioms D5.S3.VertexAlgebra.HalfFock.ActualHeisenbergTwistedJ.J_even
#print axioms D5.S3.VertexAlgebra.HalfFock.ActualHeisenbergTwistedJ.J_odd
#print axioms D5.S3.VertexAlgebra.HalfFock.ActualHeisenbergTwistedJ.omega_even
#print axioms D5.S3.VertexAlgebra.HalfFock.ActualHeisenbergTwistedJ.omega_odd
#print axioms D5.S3.VertexAlgebra.HalfFock.ActualHeisenbergTwistedJ.fixedParitySlice_zeroMode
#print axioms D5.S3.VertexAlgebra.HalfFock.ActualHeisenbergTwistedJ.diagonalObstruction_even_ne_zero
#print axioms D5.S3.VertexAlgebra.HalfFock.ActualHeisenbergTwistedJ.diagonalObstruction_odd_ne_zero
#print axioms D5.S3.VertexAlgebra.HalfFock.ActualHeisenbergTwistedJ.J_grade
#print axioms D5.S3.VertexAlgebra.HalfFock.ActualHeisenbergTwistedJ.omega_grade
#print axioms D5.S3.VertexAlgebra.HalfFock.ActualHeisenbergTwistedJ.J_even_slice
#print axioms D5.S3.VertexAlgebra.HalfFock.ActualHeisenbergTwistedJ.J_odd_slice
