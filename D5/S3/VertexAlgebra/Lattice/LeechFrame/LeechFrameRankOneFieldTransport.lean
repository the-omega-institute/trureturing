/- GID: D5/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneFieldTransport
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/LeechFrame/LeechFrameRankOneFieldTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Common field coefficients in the normalized frame and standard coordinates. -/

import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechHalfFockQuadraticTransport
import D5.S3.VertexAlgebra.LatticeHalfFockCurrentCorrection
import D5.S3.VertexAlgebra.LatticeAllStateLocality
import D5.S3.VertexAlgebra.ActualTensorGroundIntersection
import D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockParityField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace D5.S3.VertexAlgebra.LeechFrameRankOneFieldTransport

noncomputable section

open LatticeGeneratingFieldLocality LatticeLightConeCoordinates
open LatticeHalfFock LatticeHalfFockChargedTensorCoefficients
open LatticeHalfFockFiniteCorrection LatticeHalfFockCurrentCorrection
open LatticeHalfFockFockNormalField LatticeHalfFockCorrectedField
open ActualLeechHalfFockCurrents (orthonormalBasis orthonormalBasis_pairing)
open ActualLeechHalfFockTensorSplit
open ActualLeechHalfFockQuadraticTransport (polarizedTensorCurrent)
open ActualLeechHyperbolic (leechData)
open LatticeHalfFockCorrectedConformal (current_charged_zero_identity current_identity_coefficient)
open MvPolynomial
open scoped BigOperators TensorProduct

open private polarizedCurrent_negative_apply polarizedCurrent_nonnegative_apply
  from D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechOrthogonalHalfFockCurrents

variable {D : LatticeData}

/-- The oscillator variable of label k is sent to the actual polarized creation state. -/
def embed (u : E D) : SinglePolynomial →ₐ[ℂ] Oscillator D :=
  aeval (fun k => lin k u)

@[simp] theorem embed_X (u : E D) (k : ℕ) : embed u (X k) = lin k u :=
  aeval_X _ _

/-- The same polynomial placed in the zero-charge summand of the actual lattice. -/
def source (u : E D) : SinglePolynomial →ₗ[ℂ] Carrier D :=
  (Finsupp.lsingle 0).comp (embed u).toLinearMap

theorem source_apply (u : E D) (p : SinglePolynomial) :
    source u p = Finsupp.single 0 (embed u p) := rfl

/-- The normalization parameter agrees with the one in the checked fusion row. -/
def standard (i : Fin D.rank) (a : ℂ) : E D := a • standardBasis D i

theorem standard_unit (i : Fin D.rank) (a : ℂ)
    (ha : a^2 * (D.G i i : ℂ) = 1) : g D (standard i a) (standard i a) = 1 := by
  rw [standard, g_smul_left, g_smul_right]
  simpa [g, standardBasis, Pi.single_apply, pow_two, mul_assoc, mul_comm, mul_left_comm] using ha

theorem frame_unit (c : ActualLeechNormFourFrame.Index) :
    g leechData (orthonormalBasis c) (orthonormalBasis c) = 1 := by
  simpa using orthonormalBasis_pairing c c

theorem embed_sign (u : E D) (p : SinglePolynomial) :
    polynomialSign _ (embed u p) = embed u (polynomialSign ℕ p) := by
  have h : (polynomialSign _).comp (embed u) = (embed u).comp (polynomialSign ℕ) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, embed_X, polynomialSign_X, map_neg]
    simp [lin, map_sum, Finset.sum_neg_distrib]
  exact DFunLike.congr_fun h p

theorem oldDerivative_embed (u : E D) (hu : g D u u = 1) (k : ℕ) (p : SinglePolynomial) :
    oldDerivative u k (embed u p) = embed u (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [embed]
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp =>
    simp only [map_mul, embed_X, Derivation.leibniz, smul_eq_mul, hp, map_add,
      oldDerivative_lin, hu, one_smul, pderiv_X, Pi.single_apply]
    by_cases h : k = l
    · subst l
      simp
    · simp [h, Ne.symm h]

theorem embed_injective (u : E D) (hu : g D u u = 1) :
    Function.Injective (embed u) := by
  let back : Oscillator D →ₐ[ℂ] SinglePolynomial :=
    aeval (fun x : Index D => g D u (standardBasis D x.1) • X x.2)
  have h : back.comp (embed u) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, embed_X, AlgHom.id_apply]
    change back (∑ j : Fin D.rank, u j • X (j,k)) = _
    have hh := congrArg (pairing D u) ((standardBasis D).sum_repr u)
    have hsum : (∑ j : Fin D.rank, u j * g D u (standardBasis D j)) = 1 := by
      simpa [pairing, hu] using hh
    simp only [map_sum, map_smul, back, aeval_X, smul_smul, ← Finset.sum_smul]
    rw [hsum, one_smul]
  exact Function.LeftInverse.injective (g := back) (f := embed u) (fun p => DFunLike.congr_fun h p)

/-- A spectator polynomial is annihilated by all positive currents in this direction. -/
def IsSpectator (u : E D) (r : Oscillator D) : Prop :=
  ∀ k : ℕ, oldDerivative u k r = 0

theorem one_spectator (u : E D) : IsSpectator u 1 := fun _ => Derivation.map_one_eq_zero _

theorem twistedCurrent_embed (u : E D) (hu : g D u u = 1)
    (r : Oscillator D) (hr : IsSpectator u r) (m : ℤ) (p : SinglePolynomial) :
    polarizedCurrent m u (embed u p * r) = embed u (singleCurrent m p) * r := by
  cases m with
  | ofNat k =>
    change polarizedCurrent (k : ℤ) u (embed u p * r) =
      embed u (((k : ℂ) + 1/2) • pderiv k p) * r
    rw [polarizedCurrent_nonnegative_apply, Derivation.leibniz, hr, smul_zero, zero_add,
      oldDerivative_embed u hu]
    simp [frequency, mul_comm]
  | negSucc k =>
    rw [show Int.negSucc k = -(k : ℤ) - 1 by omega, polarizedCurrent_negative_apply]
    rw [show -(k : ℤ) - 1 = Int.negSucc k by omega]
    simp [oscillatorMode, ← mul_assoc]

/-- Use an extra variable for the integer shift of the native finite correction. -/
def correctionEmbed (u : E D) : MvPolynomial (Option ℕ) ℂ →ₐ[ℂ] CorrectionPolynomial D :=
  aeval (fun x => x.elim (X none) (fun k => ∑ i : Fin D.rank, u i • X (some (i,k))))

private def correctionDerivative (k : ℕ) :
    Derivation ℂ (MvPolynomial (Option ℕ) ℂ) (MvPolynomial (Option ℕ) ℂ) :=
  mkDerivation ℂ (fun x => x.elim 0
    (fun l => C (pairScalar (k+1) (l+1)) * X none ^ (k+1 + (l+1))))

private def polarizedPairDerivative (u : E D) (k : ℕ) :
    Derivation ℂ (CorrectionPolynomial D) (CorrectionPolynomial D) :=
  ∑ i, u i • pairDerivation D (i,k)

private theorem correction_derivative_embed (u : E D) (hu : g D u u = 1)
    (k : ℕ) (p : MvPolynomial (Option ℕ) ℂ) :
    polarizedPairDerivative u k (correctionEmbed u p) =
      correctionEmbed u (correctionDerivative k p) := by
  have hX (x : Option ℕ) :
      polarizedPairDerivative u k (correctionEmbed u (X x)) =
        correctionEmbed u (correctionDerivative k (X x)) := by
    cases x with
    | none => simp [polarizedPairDerivative, correctionEmbed, correctionDerivative,
        pairDerivation, mkDerivation_X, Derivation.smul_apply]
    | some l =>
      simp only [correctionEmbed, aeval_X, Option.elim_some, correctionDerivative,
        mkDerivation_X, map_mul, map_pow, Option.elim_none, aeval_C]
      change (Derivation.coeFnAddMonoidHom
        (∑ i, u i • pairDerivation D (i,k))) (∑ j, u j • X (some (j,l))) = _
      simp only [map_sum, Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply,
        Derivation.smul_apply, Derivation.map_smul, pairDerivation_variable,
        pairPolynomial, sourceWeight]
      simp only [MvPolynomial.algebraMap_eq, ← smul_eq_C_mul, smul_smul]
      simp_rw [← Finset.sum_smul]
      have hs : (∑ i, ∑ j, u j * (u i * (pairScalar (k+1) (l+1) * (D.G i j : ℂ)))) =
          pairScalar (k+1) (l+1) := by
        conv_rhs => rw [← mul_one (pairScalar (k+1) (l+1)), ← hu]
        simp only [g, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hs]
  induction p using MvPolynomial.induction_on with
  | C a => simp [correctionEmbed]
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]

/-- Neutral correction recurses in the shared polynomial ring since each contraction
uses the norm of the polarization and each shift variable is fixed. -/
theorem correctionLift_embed (p : SinglePolynomial) :
    ∃ q : MvPolynomial (Option ℕ) ℂ, ∀ (u : E D), g D u u = 1 →
      correctionLift D 0 (embed u p) = correctionEmbed u q := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a, fun u _ => ?_⟩
    rw [show (C a : SinglePolynomial) = a • 1 by rw [smul_eq_C_mul, mul_one] ]
    have h : correctionLift D 0 1 = 1 := by
      have h := (basisMonomials (Index D) ℂ).constr_basis ℂ
        (fun exponent => correctionWord D 0 (LatticeAllStateField.occurrences D exponent)) 0
      simpa [correctionLift, LatticeAllStateField.occurrences, correctionWord] using h
    simp only [map_smul, map_one, h, correctionEmbed, aeval_C]
    rw [smul_eq_C_mul, mul_one, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨p' + q', fun u hu => by simp [hp u hu, hq u hu]⟩
  | mul_X p k hp =>
    obtain ⟨q, hq⟩ := hp
    refine ⟨X (some k) * q + correctionDerivative k q, fun u hu => ?_⟩
    simp only [map_mul, embed_X, map_add, correctionEmbed, aeval_X, Option.elim_some]
    change correctionLift D 0 (embed u p * (∑ i : Fin D.rank, u i • X (i,k))) = _
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, correctionLift_X_mul, hq u hu]
    have hz (i : Fin D.rank) : singletonPolynomial D 0 (i,k) = 0 := by
      simp [singletonPolynomial, bilinear]
    simp only [insertion, LinearMap.add_apply, LinearMap.mulLeft_apply, hz, add_zero,
      smul_add, Finset.sum_add_distrib]
    have hm : (∑ i, u i • (X (some (i,k)) * correctionEmbed u q)) =
        (∑ i, u i • X (some (i,k))) * correctionEmbed u q := by
      simp [Finset.sum_mul]
    rw [hm]
    congr 1
    have hd := correction_derivative_embed u hu k q
    change (Derivation.coeFnAddMonoidHom
      (∑ i, u i • pairDerivation D (i,k))) (correctionEmbed u q) = _ at hd
    change (∑ i, u i • pairDerivation D (i,k) (correctionEmbed u q)) =
      correctionEmbed u (correctionDerivative k q)
    simpa only [map_sum, Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply,
      Derivation.smul_apply] using hd


private theorem correctionEmbed_as_polynomial (u : E D) (p : MvPolynomial (Option ℕ) ℂ) :
    optionEquivLeft ℂ (Index D) (correctionEmbed u p) =
      Polynomial.mapAlgHom (embed u) (optionEquivLeft ℂ ℕ p) := by
  have h : (optionEquivLeft ℂ (Index D)).toAlgHom.comp (correctionEmbed u) =
      (Polynomial.mapAlgHom (embed u)).comp (optionEquivLeft ℂ ℕ).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro x
    cases x with
    | none => simp [correctionEmbed]
    | some k =>
      simp [correctionEmbed]
      change (∑ i, Polynomial.C (u i • X (i,k))) = Polynomial.C (∑ i, u i • X (i,k))
      exact (map_sum Polynomial.C (fun i : Fin D.rank => u i • X (i,k)) Finset.univ).symm
  exact DFunLike.congr_fun h p

/-- The shift coefficients of the actual neutral correction are the same
polynomials for all normalized directions. -/
theorem corr_embed (p : SinglePolynomial) :
    ∃ q : Polynomial SinglePolynomial, ∀ (u : E D), g D u u = 1 →
      ∀ n : ℕ, Corr D 0 (embed u p) n = embed u (q.coeff n) := by
  obtain ⟨r, hr⟩ := correctionLift_embed (D := D) p
  refine ⟨optionEquivLeft ℂ ℕ r, fun u hu n => ?_⟩
  change (optionEquivLeft ℂ (Index D) (correctionLift D 0 (embed u p))).coeff n = _
  rw [hr u hu, correctionEmbed_as_polynomial, Polynomial.coeff_mapAlgHom_apply]

private theorem native_normal_insert (hu : IsUnit D.G.det) (u : E D)
    (k : ℕ) (p : Oscillator D) :
    polynomialField D hu 0 (lin k u * p) =
      ∑ i, u i • singletonLinear D hu (i,k) (polynomialField D hu 0 p) := by
  change polynomialField D hu 0 ((∑ i : Fin D.rank, u i • X (i,k)) * p) = _
  simp [Finset.sum_mul, polynomialField_X_mul]

private def twistedInsertion (hu : IsUnit D.G.det) (u : E D) (k : ℕ)
    (F : NativeField D hu) (e m : ℤ) (w : ActualTensor D hu) : ActualTensor D hu :=
  let jet := jetScalar k m • polarizedTensorCurrent hu u m
  let B := F.coeff (e + 2*m + 2*(k : ℤ) + 3)
  if m < 0 then jet (B w) else B (jet w)

private theorem twistedInsertion_expand (hu : IsUnit D.G.det) (u : E D) (k : ℕ)
    (F : NativeField D hu) (e m : ℤ) (w : ActualTensor D hu) :
    twistedInsertion hu u k F e m w =
      ∑ i, u i • flatTerm D hu F [(i,k)] e w (m, ()) := by
  rw [twistedInsertion]
  have h : polarizedTensorCurrent hu u m =
      ∑ i, u i • tensorCurrent D (ActualGround D hu) i m := by
    change tensorEndLinear D (ActualGround D hu) (∑ i, u i • current D i m) = _
    simp only [map_sum, map_smul]
    rfl
  simp only [h, flatTerm, flatCoefficient, jetCurrent]
  split_ifs <;> simp [Finset.smul_sum, smul_smul, mul_comm]

private theorem twisted_normal_coefficient_insert (hu : IsUnit D.G.det) (u : E D) (k : ℕ)
    (p : Oscillator D) (e : ℤ) (w : ActualTensor D hu) :
    (polynomialField D hu 0 (lin k u * p)).coeff e w =
      ∑ᶠ m : ℤ, twistedInsertion hu u k (polynomialField D hu 0 p) e m w := by
  rw [native_normal_insert]
  simp only [map_sum, Finset.sum_apply, LinearMap.sum_apply, map_smul, Pi.smul_apply,
    LinearMap.smul_apply, singletonLinear_coefficient]
  simp_rw [twistedInsertion_expand]
  have finite (i : Fin D.rank) : Function.HasFiniteSupport
      (fun m : ℤ => flatTerm D hu (polynomialField D hu 0 p) [(i,k)] e w (m, ())) :=
    (flatTerm_finite D hu (polynomialField D hu 0 p) [(i,k)] e w).preimage
      (Set.injOn_of_injective (fun m n h => congrArg Prod.fst h))
  rw [finsum_sum_comm]
  · apply Finset.sum_congr rfl
    intro i _
    exact smul_finsum' _ (finite i)
  · intro i _
    exact (finite i).subset (fun m hm => by
      simp only [Function.mem_support] at hm ⊢
      exact fun hz => hm (by rw [hz, smul_zero]))

private theorem polynomialField_one (hu : IsUnit D.G.det) :
    polynomialField D hu 0 1 = FieldNormalProduct.identityField := by
  rw [show (1 : Oscillator D) = monomial 0 1 by rfl, polynomialField_monomial_public]
  rw [show occurrences D 0 = [] by simp [occurrences]]
  apply HVertexOperator.coeff_inj
  funext e
  apply LinearMap.ext
  intro v
  rw [wordField_coefficient, finsum_unique]
  change (chargedField D hu 0).coeff e v = _
  rw [current_charged_zero_identity]

/-- Unlike the integral untwisted modes, the twisted singleton is split by the
sign of its half-integral oscillator frequency before taking the jet. -/
private def singleJet (k : ℕ) (m : ℤ) (p : SinglePolynomial) : SinglePolynomial :=
  jetScalar k m • singleCurrent m p

private def normalInsert (k : ℕ) (f : ℤ → SinglePolynomial → SinglePolynomial)
    (e m : ℤ) (p : SinglePolynomial) : SinglePolynomial :=
  let d := e + 2*m + 2*(k : ℤ) + 3
  if m < 0 then singleJet k m (f d p) else f d (singleJet k m p)

/-- The normal field acts by one common coefficient on every realization of the
single oscillator current. This applies to each tensor with an orthogonal spectator. -/
private theorem normal_coeff_model (hu : IsUnit D.G.det) (p : SinglePolynomial) :
    ∃ f : ℤ → SinglePolynomial → SinglePolynomial,
      ∀ (u : E D) (J : SinglePolynomial →ₗ[ℂ] ActualTensor D hu)
        (_ : Function.Injective J)
        (_ : ∀ m q, polarizedTensorCurrent hu u m (J q) = J (singleCurrent m q))
        (e : ℤ) (q : SinglePolynomial),
        (polynomialField D hu 0 (embed u p)).coeff e (J q) = J (f e q) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨fun e q => if e = 0 then c • q else 0, fun u J _ _ e q => ?_⟩
    rw [show (C c : SinglePolynomial) = c • 1 by rw [smul_eq_C_mul, mul_one] ]
    simp only [map_smul, map_one, polynomialField_one, Pi.smul_apply,
      LinearMap.smul_apply, current_identity_coefficient]
    split_ifs <;> simp
  | add p q hp hq =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hq
    exact ⟨fun e w => f e w + g e w, fun u J hinj hcur e w => by
      simp only [map_add, Pi.add_apply, LinearMap.add_apply, hf u J hinj hcur, hg u J hinj hcur]⟩
  | mul_X p k hp =>
    obtain ⟨f, hf⟩ := hp
    refine ⟨fun e q => ∑ᶠ m : ℤ, normalInsert k f e m q, fun u J hinj hcur e q => ?_⟩
    rw [map_mul, embed_X, mul_comm, twisted_normal_coefficient_insert]
    refine Eq.trans ?_ (J.toAddMonoidHom.map_finsum_of_injective hinj
      (normalInsert k f e · q)).symm
    apply finsum_congr
    intro m
    simp only [twistedInsertion, normalInsert, LinearMap.smul_apply, singleJet]
    simp only [LinearMap.toAddMonoidHom_coe]
    split_ifs
    · rw [hf u J hinj hcur, hcur, map_smul]
    · rw [hcur, ← J.map_smul, hf u J hinj hcur]

private def tensorEmbed (hu : IsUnit D.G.det) (u : E D) (r : Oscillator D)
    (z : ActualGround D hu) : SinglePolynomial →ₗ[ℂ] ActualTensor D hu :=
  ((TensorProduct.mk ℂ (Oscillator D) (ActualGround D hu)).flip z).comp
    ((LinearMap.mulRight ℂ r).comp (embed u).toLinearMap)

private theorem tensorEmbed_apply (hu : IsUnit D.G.det) (u : E D) (r : Oscillator D)
    (z : ActualGround D hu) (p : SinglePolynomial) :
    tensorEmbed hu u r z p = (embed u p * r) ⊗ₜ[ℂ] z := rfl

private theorem tensorEmbed_current (hu : IsUnit D.G.det) (u : E D) (hn : g D u u = 1)
    (r : Oscillator D) (hr : IsSpectator u r) (z : ActualGround D hu) (m : ℤ)
    (p : SinglePolynomial) :
    polarizedTensorCurrent hu u m (tensorEmbed hu u r z p) =
      tensorEmbed hu u r z (singleCurrent m p) := by
  simp only [tensorEmbed_apply, polarizedTensorCurrent, tensorEnd, TensorProduct.map_tmul,
    LinearMap.id_apply, twistedCurrent_embed u hn r hr]

private theorem tensorEmbed_injective (hu : IsUnit D.G.det) (u : E D) (hn : g D u u = 1)
    (r : Oscillator D) (hr : r ≠ 0) (z : ActualGround D hu) (hz : z ≠ 0) :
    Function.Injective (tensorEmbed hu u r z) := by
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  intro p q hpq
  have h := congrArg (fun t => ActualTensorGroundIntersection.coordinates D hu t b) hpq
  simp only [tensorEmbed_apply, ActualTensorGroundIntersection.coordinates_tmul] at h
  exact embed_injective u hn (mul_right_cancel₀ hr ((smul_right_injective _ hb) h))

/-- The actual corrected doubled-exponent coefficients, on all single-direction
states and with an arbitrary orthogonal spectator on the input. -/
theorem twisted_coefficient_model (hu : IsUnit D.G.det) (p : SinglePolynomial)
    (e : ℤ) (q : SinglePolynomial) :
    ∃ w : SinglePolynomial,
      ∀ (u : E D), g D u u = 1 → ∀ (r : Oscillator D), IsSpectator u r →
        ∀ z : ActualGround D hu,
          (correctedField D hu (source u p)).coeff e ((embed u q * r) ⊗ₜ[ℂ] z) =
            (embed u w * r) ⊗ₜ[ℂ] z := by
  classical
  obtain ⟨c, hc⟩ := corr_embed (D := D) p
  choose f hf using normal_coeff_model hu
  refine ⟨∑ n ∈ c.support, f (c.coeff n) (e + 2 * (n : ℤ)) q, ?_⟩
  intro u hn r hr z
  by_cases hr0 : r = 0
  · simp [hr0]
  by_cases hz0 : z = 0
  · simp [hz0]
  let J := tensorEmbed hu u r z
  have hinj := tensorEmbed_injective hu u hn r hr0 z hz0
  have hcur := tensorEmbed_current hu u hn r hr z
  change (correctedField D hu (source u p)).coeff e (J q) = J _
  rw [source_apply, correctedField, Finsupp.lsum_single]
  change (correctedSum D hu 0 (Corr D 0 (embed u p))).coeff e (J q) = J _
  have hs : Corr D 0 (embed u p) = ∑ n ∈ c.support, Finsupp.single n (embed u (c.coeff n)) := by
    ext n
    by_cases h : n ∈ c.support
    · simp [Finsupp.single_apply, h, hc u hn, eq_comm]
    · have hz : c.coeff n = 0 := Polynomial.notMem_support_iff.mp h
      simp [Finsupp.single_apply, h, hc u hn, eq_comm, hz]
  rw [hs]
  simp only [map_sum, Finset.sum_apply, LinearMap.sum_apply, correctedSum,
    Finsupp.lsum_single, LinearMap.comp_apply, shiftField_coefficient_public]
  apply Finset.sum_congr rfl
  intro n _
  exact hf _ u J hinj hcur _ q

section Untwisted

open scoped VertexOperator
open LatticeAllStateField (Y vacuum)
open LatticeAllStateReconstruction (stateField_iterate)
open LatticeFiniteNegativeGeneration (neutralField neutralMode)

private def integralCurrent : ℤ → Module.End ℂ SinglePolynomial
  | .negSucc k => LinearMap.mulLeft ℂ (X k)
  | .ofNat 0 => 0
  | .ofNat (k+1) => (k+1 : ℂ) • (pderiv k).toLinearMap

/-- The actual integer modes recover the integral oscillator on the same
polynomial variables as the half-Fock realization. -/
theorem untwisted_current (u : E D) (hn : g D u u = 1) (m : ℤ) (q : SinglePolynomial) :
    ((Y D (source u (X 0)))[[m]]) (source u q) = source u (integralCurrent m q) := by
  have h (i : Fin D.rank) :
      Y D (Finsupp.single 0 (X (i,0))) = neutralField D i := by
    have hc := LatticeAllStateField.stateField_current D i
    rw [LatticeSugawaraCurrents.neutralField_ncoeff] at hc
    simpa [vacuum, LatticeSugawaraCurrents.neutralMode_single,
      LatticeFiniteNegativeGeneration.neutralPolynomialMode] using hc
  have hfield : Y D (source u (X 0)) = ∑ i, u i • neutralField D i := by
    simp only [source_apply, embed_X]
    change Y D (Finsupp.lsingle (R := ℂ) (0 : Charge D) (∑ i, u i • X (i,0))) = _
    simp only [map_sum, map_smul, Finsupp.lsingle_apply, h]
  rw [hfield]
  change VertexOperator.ncoeff (∑ i, u i • neutralField D i) m (source u q) = _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    LatticeSugawaraCurrents.neutralField_ncoeff]
  change a u m (source u q) = source u (integralCurrent m q)
  rw [source_apply, a_single, source_apply]
  congr 1
  cases m with
  | negSucc k =>
    rw [show Int.negSucc k = -(k : ℤ) - 1 by omega, polynomialCurrent_negative,
      show -(k : ℤ) - 1 = Int.negSucc k by omega]
    simp [integralCurrent]
  | ofNat k =>
    cases k with
    | zero =>
      change polynomialCurrent u 0 0 (embed u q) = embed u 0
      simp [polynomialCurrent_zero]
    | succ k =>
      have hk : Int.ofNat (k+1) = (k : ℤ) + 1 := Nat.cast_succ k
      rw [show integralCurrent (Int.ofNat (k+1)) q = (k+1 : ℂ) • pderiv k q by rfl,
        hk, polynomialCurrent_positive, oldDerivative_embed u hn, map_smul]

/-- Each actual untwisted coefficient on two arbitrary charge-zero polynomials
in a normalized direction is the embedding of one common polynomial. -/
theorem untwisted_coefficient_model (p : SinglePolynomial) :
    ∃ f : ℤ → SinglePolynomial → SinglePolynomial,
      ∀ (u : E D), g D u u = 1 → ∀ m q,
        ((Y D (source u p))[[m]]) (source u q) = source u (f m q) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨fun m q => if m = -1 then c • q else 0, fun u _ m q => ?_⟩
    rw [show (C c : SinglePolynomial) = c • 1 by rw [smul_eq_C_mul, mul_one] ]
    have hv : source u 1 = vacuum D := by simp [source_apply, vacuum]
    simp only [map_smul, hv, LatticeAllStateField.stateField_vacuum, Pi.smul_apply,
      LinearMap.smul_apply]
    have h := LatticeAllStateField.identity_modes D m
    rw [h]
    split_ifs <;> simp
  | add p q hp hq =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨j, hj⟩ := hq
    exact ⟨fun m w => f m w + j m w, fun u hn m w => by
      simp only [map_add, Pi.add_apply, LinearMap.add_apply, hf u hn, hj u hn]⟩
  | mul_X p k hp =>
    obtain ⟨f, hf⟩ := hp
    let r : ℤ := -(k : ℤ) - 1
    let l (m : ℤ) (q : SinglePolynomial) (i : ℕ) :=
      (((-1 : ℂ)^i) * ((Ring.choose r i : ℤ) : ℂ)) •
        integralCurrent (r - (i : ℤ)) (f (m + (i : ℤ)) q)
    let t (m : ℤ) (q : SinglePolynomial) (i : ℕ) :=
      (((-1 : ℂ)^i) * ((Ring.choose r i : ℤ) : ℂ)) •
        f (r + m - (i : ℤ)) (integralCurrent (i : ℤ) q)
    refine ⟨fun m q => (∑ᶠ i : ℕ, l m q i) - (-1 : ℂ)^r • (∑ᶠ i : ℕ, t m q i),
      fun u hn m q => ?_⟩
    have hi : Function.Injective (source u) := by
      intro x y h
      apply embed_injective u hn
      simpa [source_apply] using congrArg (fun p : Carrier D => p 0) h
    have hcreate : ((Y D (source u (X 0)))[[r]]) (source u p) = source u (p * X k) := by
      rw [untwisted_current u hn, show r = Int.negSucc k by dsimp [r]; omega]
      simp [integralCurrent, mul_comm]
    have h := (stateField_iterate D (source u (X 0)) (source u p) (source u q) r m).2.2
    dsimp only at h
    rw [hcreate] at h
    rw [h]
    simp only [hf u hn, untwisted_current u hn, map_sub, map_smul]
    have hl : source u (∑ᶠ i : ℕ, l m q i) = ∑ᶠ i : ℕ, source u (l m q i) :=
      (source u).toAddMonoidHom.map_finsum_of_injective hi _
    have ht : source u (∑ᶠ i : ℕ, t m q i) = ∑ᶠ i : ℕ, source u (t m q i) :=
      (source u).toAddMonoidHom.map_finsum_of_injective hi _
    rw [hl, ht]
    simp only [l, t, map_smul]

/-- Literal standard-coordinate substitution by the normalizing scalar. -/
theorem standard_embed (i : Fin D.rank) (a : ℂ) :
    embed (standard i a) = aeval (fun k => a • (X (i,k) : Oscillator D)) := by
  apply MvPolynomial.algHom_ext
  intro k
  simp [standard, lin, standardBasis, Pi.single_apply]

/-- Common untwisted coefficients for the genuine normalized frame vector and
the normalized standard lattice coordinate used in the rank-one realization. -/
theorem frame_standard_untwisted (c : ActualLeechNormFourFrame.Index)
    (i : Fin leechData.rank) (a : ℂ) (ha : a^2 * (leechData.G i i : ℂ) = 1)
    (p q : SinglePolynomial) (m : ℤ) :
    ∃ w : SinglePolynomial,
      ((Y leechData (source (orthonormalBasis c) p))[[m]]) (source (orthonormalBasis c) q) =
          source (orthonormalBasis c) w ∧
      ((Y leechData (source (standard i a) p))[[m]]) (source (standard i a) q) =
          source (standard i a) w := by
  obtain ⟨f, hf⟩ := untwisted_coefficient_model (D := leechData) p
  exact ⟨f m q, hf _ (frame_unit c) m q, hf _ (standard_unit i a ha) m q⟩

end Untwisted

open ActualLeechNormFourFrame (Index) in
/-- The complementary polynomial realized by the original Leech creation operators. -/
def spectator (c : Index) : ComplementPolynomial c →ₐ[ℂ] Oscillator leechData :=
  aeval (fun x => lin x.2 (orthonormalBasis x.1.val))

theorem spectator_isSpectator (c : ActualLeechNormFourFrame.Index)
    (r : ComplementPolynomial c) :
    IsSpectator (orthonormalBasis c) (spectator c r) := by
  intro k
  induction r using MvPolynomial.induction_on with
  | C a => simp [spectator]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p x hp =>
    obtain ⟨d, l⟩ := x
    have hx : spectator c (X (d,l)) = lin l (orthonormalBasis d.val) := aeval_X _ _
    simp only [map_mul, Derivation.leibniz, hp, smul_zero, add_zero, hx, oldDerivative_lin,
      orthonormalBasis_pairing, ite_eq_right d.property, zero_smul, ite_self]

theorem nativeSplit_embed_spectator (c : ActualLeechNormFourFrame.Index)
    (p : SinglePolynomial) (r : ComplementPolynomial c) :
    nativeSplit c (embed (orthonormalBasis c) p * spectator c r) = p ⊗ₜ[ℂ] r := by
  have h (d : ActualLeechNormFourFrame.Index) (k : ℕ) :
      polynomialEquiv orthonormalBasis (lin k (orthonormalBasis d)) = X (d,k) := by
    apply (polynomialEquiv orthonormalBasis).symm.injective
    rw [AlgEquiv.symm_apply_apply]
    exact (aeval_X (fun x : ActualLeechNormFourFrame.Index × ℕ =>
      lin x.2 (orthonormalBasis x.1)) (d,k)).symm
  have left : (nativeSplit c).toAlgHom.comp (embed (orthonormalBasis c)) =
      Algebra.TensorProduct.includeLeft := by
    apply MvPolynomial.algHom_ext
    intro k
    change split c (polynomialEquiv orthonormalBasis (embed (orthonormalBasis c) (X k))) =
      X k ⊗ₜ[ℂ] 1
    rw [embed_X, h, split_X_single]
  have right : (nativeSplit c).toAlgHom.comp (spectator c) =
      Algebra.TensorProduct.includeRight := by
    apply MvPolynomial.algHom_ext
    rintro ⟨d,k⟩
    change split c (polynomialEquiv orthonormalBasis
      (spectator c (X (d,k)))) = 1 ⊗ₜ[ℂ] X (d,k)
    rw [show spectator c (X (d,k)) = lin k (orthonormalBasis d.val) from aeval_X _ _,
      h, split_X_complement]
  rw [map_mul, show nativeSplit c (embed (orthonormalBasis c) p) =
      p ⊗ₜ[ℂ] 1 from DFunLike.congr_fun left p,
    show nativeSplit c (spectator c r) =
      1 ⊗ₜ[ℂ] r from DFunLike.congr_fun right r]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Exact native twisted coefficient comparison in the actual Leech splitting.
The same output polynomial works for every complementary polynomial and ground vector. -/
theorem frame_standard_twisted (hu : IsUnit leechData.G.det)
    (c : ActualLeechNormFourFrame.Index)
    (i : Fin leechData.rank) (a : ℂ) (ha : a^2 * (leechData.G i i : ℂ) = 1)
    (p q : SinglePolynomial) (e : ℤ) :
    ∃ w : SinglePolynomial,
      (∀ (r : ComplementPolynomial c) (z : ActualGround leechData hu),
        nativeTensorSplit c hu
          ((correctedField leechData hu (source (orthonormalBasis c) p)).coeff e
            ((nativeTensorSplit c hu).symm ((q ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] z))) =
          (w ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] z) ∧
      (∀ z : ActualGround leechData hu,
        (correctedField leechData hu (source (standard i a) p)).coeff e
          (embed (standard i a) q ⊗ₜ[ℂ] z) =
          embed (standard i a) w ⊗ₜ[ℂ] z) := by
  obtain ⟨w, hw⟩ := twisted_coefficient_model hu p e q
  refine ⟨w, ?_, ?_⟩
  · intro r z
    have h (v : SinglePolynomial) :
        nativeTensorSplit c hu ((embed (orthonormalBasis c) v * spectator c r) ⊗ₜ[ℂ] z) =
          (v ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] z := by
      change nativeSplit c (embed (orthonormalBasis c) v * spectator c r) ⊗ₜ[ℂ] z = _
      rw [nativeSplit_embed_spectator]
    rw [← h q, LinearEquiv.symm_apply_apply, hw _ (frame_unit c) _ (spectator_isSpectator c r), h]
  · intro z
    simpa using hw (standard i a) (standard_unit i a ha) 1 (one_spectator _) z

/-- Both polynomial parity eigenspaces map to the corresponding native
charge-zero eigenspaces. -/
theorem source_parity (u : E D) (p : SinglePolynomial) :
    LatticeInvolution.theta D (source u p) = source u (polynomialSign ℕ p) := by
  simp only [source_apply]
  change LatticeInvolution.thetaLinear D (Finsupp.single 0 (embed u p)) = _
  rw [LatticeInvolution.theta_single, neg_zero]
  exact congrArg (Finsupp.single 0) (embed_sign u p)

/-- The twisted oscillator parity on a single coordinate, tensored with the
identity on the actual ground representation. -/
theorem tensor_parity (hu : IsUnit D.G.det) (u : E D) (p : SinglePolynomial)
    (z : ActualGround D hu) :
    LatticeHalfFockParityT.actualParity D hu (embed u p ⊗ₜ[ℂ] z) =
      embed u (polynomialSign ℕ p) ⊗ₜ[ℂ] z := by
  rw [LatticeHalfFockParityT.actualParity, TensorProduct.map_tmul, LinearMap.id_apply]
  exact congrArg (· ⊗ₜ[ℂ] z) (embed_sign u p)

/-- The common twisted coefficient takes source and input parities to their
product. This is the native parity covariance evaluated on a nonzero ground line. -/
theorem twisted_output_parity (hu : IsUnit D.G.det) (u : E D) (hn : g D u u = 1)
    (z : ActualGround D hu) (hz : z ≠ 0)
    (s t : ℂ) (p q w : SinglePolynomial) (e : ℤ)
    (hp : polynomialSign ℕ p = s • p) (hq : polynomialSign ℕ q = t • q)
    (hw : (correctedField D hu (source u p)).coeff e (embed u q ⊗ₜ[ℂ] z) =
      embed u w ⊗ₜ[ℂ] z) :
    polynomialSign ℕ w = (s*t) • w := by
  have h := HalfFock.LatticeHalfFockParityField.correctedField_target_parity D hu
    (source u p) e (embed u q ⊗ₜ[ℂ] z)
  rw [hw, tensor_parity, source_parity, tensor_parity, hp, hq] at h
  have ht : embed u (t • q) ⊗ₜ[ℂ] z = t • (embed u q ⊗ₜ[ℂ] z) := by
    rw [map_smul, TensorProduct.smul_tmul']
  rw [ht] at h
  simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, smul_smul, hw] at h
  apply tensorEmbed_injective hu u hn 1 one_ne_zero z hz
  rw [mul_comm s t]
  simpa only [tensorEmbed_apply, mul_one, map_smul, TensorProduct.smul_tmul'] using h

section UntwistedParity

open scoped VertexOperator

/-- The common untwisted coefficient takes the two source parities to their product. -/
theorem untwisted_output_parity (u : E D) (hn : g D u u = 1)
    (s t : ℂ) (p q w : SinglePolynomial) (m : ℤ)
    (hp : polynomialSign ℕ p = s • p) (hq : polynomialSign ℕ q = t • q)
    (hw : ((LatticeAllStateField.Y D (source u p))[[m]]) (source u q) = source u w) :
    polynomialSign ℕ w = (s*t) • w := by
  have h := LatticeInvolution.mode_eigenvalue_selection D s t (source u p) (source u q)
    (by rw [source_parity, hp, map_smul]) (by rw [source_parity, hq, map_smul]) m
  rw [hw, source_parity, ← map_smul] at h
  apply embed_injective u hn
  simpa [source_apply] using congrArg (fun y : Carrier D => y 0) h

end UntwistedParity

/-- The shared twisted model acts linearly on its input. Conjugating the actual
frame coefficient gives this endomorphism tensored with the two identities.
The identical endomorphism acts on each standard-coordinate ground line. -/
theorem frame_standard_twisted_linear (hu : IsUnit leechData.G.det)
    (c : ActualLeechNormFourFrame.Index)
    (i : Fin leechData.rank) (a : ℂ) (ha : a^2 * (leechData.G i i : ℂ) = 1)
    (z₀ : ActualGround leechData hu) (hz₀ : z₀ ≠ 0)
    (p : SinglePolynomial) (e : ℤ) :
    ∃ A : Module.End ℂ SinglePolynomial,
      (nativeTensorSplit c hu).conj
          ((correctedField leechData hu (source (orthonormalBasis c) p)).coeff e) =
        ActualLeechHalfFockQuadraticTransport.onSingle c hu A ∧
      ∀ z : ActualGround leechData hu, ∀ q : SinglePolynomial,
        (correctedField leechData hu (source (standard i a) p)).coeff e
          (embed (standard i a) q ⊗ₜ[ℂ] z) =
          embed (standard i a) (A q) ⊗ₜ[ℂ] z := by
  choose w hf hs using fun q => frame_standard_twisted hu c i a ha p q e
  let J := tensorEmbed hu (standard i a) 1 z₀
  have hi : Function.Injective J := tensorEmbed_injective hu _ (standard_unit i a ha)
    1 one_ne_zero z₀ hz₀
  let F := (correctedField leechData hu (source (standard i a) p)).coeff e
  have hw (q : SinglePolynomial) : F (J q) = J (w q) := by
    simpa only [F, J, tensorEmbed_apply, mul_one] using hs q z₀
  let A : Module.End ℂ SinglePolynomial :=
    { toFun := w
      map_add' := fun q v => hi (by rw [← hw, map_add, map_add, hw, hw, map_add])
      map_smul' := fun b q => hi (by
        rw [← hw, map_smul, map_smul, hw, map_smul, RingHom.id_apply]) }
  refine ⟨A, ?_, fun z q => hs q z⟩
  apply TensorProduct.ext'
  intro pq z
  induction pq using TensorProduct.inductionOn with
  | add pq rs hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
  | tmul q r =>
    change nativeTensorSplit c hu
      ((correctedField leechData hu (source (orthonormalBasis c) p)).coeff e
        ((nativeTensorSplit c hu).symm ((q ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] z))) =
      ActualLeechHalfFockQuadraticTransport.onSingle c hu A ((q ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] z)
    simpa only [ActualLeechHalfFockQuadraticTransport.onSingle, TensorProduct.map_tmul,
      LinearMap.id_apply, show A q = w q from rfl] using hf q r z

end
end D5.S3.VertexAlgebra.LeechFrameRankOneFieldTransport

#print axioms D5.S3.VertexAlgebra.LeechFrameRankOneFieldTransport.corr_embed
#print axioms D5.S3.VertexAlgebra.LeechFrameRankOneFieldTransport.frame_standard_untwisted
#print axioms D5.S3.VertexAlgebra.LeechFrameRankOneFieldTransport.frame_standard_twisted
#print axioms D5.S3.VertexAlgebra.LeechFrameRankOneFieldTransport.frame_standard_twisted_linear
#print axioms D5.S3.VertexAlgebra.LeechFrameRankOneFieldTransport.untwisted_output_parity
#print axioms D5.S3.VertexAlgebra.LeechFrameRankOneFieldTransport.twisted_output_parity
