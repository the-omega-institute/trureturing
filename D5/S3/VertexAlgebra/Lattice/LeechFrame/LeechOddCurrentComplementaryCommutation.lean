/- GID: D5/S3/VertexAlgebra/Lattice/LeechFrame/LeechOddCurrentComplementaryCommutation
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/LeechFrame/LeechOddCurrentComplementaryCommutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native mixed Jacobi actions and complementary-current commutation. -/

import D5.S3.VertexAlgebra.Lattice.LeechFrame.LeechHalfFockQuadraticTransport
import D5.S3.VertexAlgebra.Modules.Zhu.IntertwinerZhuTop
import D5.S3.VertexAlgebra.TwistedGround.Orbifold.NativeOddTwistedIntertwiner
import D5.S3.VertexAlgebra.LatticeActualConformalState

/-! Complementary quadratics acting on an actual Leech current and its
intertwining coefficients. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace D5.S3.VertexAlgebra.ActualLeechOddCurrentComplementaryCommutation

open ActualLeechHyperbolic (leechData)
open ActualLeechHalfFockCurrents (orthonormalBasis orthonormalBasis_pairing)
open ActualLeechHalfFockQuadraticTransport
  (FrameIndex quadraticSource frameQuadraticSource polarizedNeutralMode)
open LatticeLightConeCoordinates (E g lin)
open LatticeGeneratingFieldLocality
open LatticeFiniteNegativeGeneration (neutralField neutralMode neutralPolynomialMode)
open LatticeSugawaraCurrents (neutralField_ncoeff neutralMode_single neutralPolynomialMode_negative
  neutralPolynomialMode_positive weightedPartial)
open LatticeAllStateField (Y vacuum)
open LatticeAllStateReconstruction (stateField_iterate)
open LatticeActualConformalState (currentState current_state_field)
open MvPolynomial
open scoped BigOperators VertexOperator

variable {D : LatticeData}

/-- The one-oscillator state at creation label a+1 in the native charge-zero sector. -/
def currentJet (u : E D) (a : ℕ) : Carrier D :=
  Finsupp.single 0 (lin a u)

private theorem polarized_creation (u : E D) (a : ℕ) (P : Oscillator D) :
    polarizedNeutralMode u (-(a : ℤ) - 1) (Finsupp.single 0 P) =
      Finsupp.single 0 (lin a u * P) := by
  change (∑ i, u i • neutralMode D i (-(a : ℤ) - 1)) (Finsupp.single 0 P) =
    Finsupp.lsingle (R := ℂ) (0 : Charge D) (lin a u * P)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, neutralMode_single,
    neutralPolynomialMode_negative, LinearMap.mulLeft_apply]
  change (∑ i, u i • Finsupp.lsingle (R := ℂ) (0 : Charge D) (X (i,a) * P)) = _
  simp only [← map_smul, ← map_sum]
  congr 1
  change (∑ i, u i • (X (i,a) * P)) = (∑ i, u i • X (i,a)) * P
  simp only [Finset.sum_mul, smul_mul_assoc]

theorem currentJet_eq_creation (u : E D) (a : ℕ) :
    currentJet u a = polarizedNeutralMode u (-(a : ℤ) - 1) (vacuum D) := by
  rw [vacuum, polarized_creation, mul_one, currentJet]

private theorem current_mode (u : E D) (m : ℤ) (v : Carrier D) :
    ((Y D (currentJet u 0))[[m]]) v = polarizedNeutralMode u m v := by
  have hstate : currentJet u 0 = ∑ i, u i • currentState D i := by
    change Finsupp.lsingle (R := ℂ) (0 : Charge D) (∑ i, u i • X (i, 0)) = _
    simp only [map_sum, map_smul, Finsupp.lsingle_apply, currentState]
  rw [hstate]
  simp only [map_sum, map_smul, current_state_field, Finset.sum_apply, Pi.smul_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, neutralField_ncoeff, polarizedNeutralMode]

private theorem weightedPartial_lin (i : Fin D.rank) (a : ℕ) (w : E D) :
    weightedPartial D i a (lin 0 w) =
      if a = 0 then (∑ j, (D.G i j : ℂ) * w j) • (1 : Oscillator D) else 0 := by
  classical
  change weightedPartial D i a (∑ j, w j • X (j, 0)) = _
  rw [map_sum]
  by_cases ha : a = 0
  · subst a
    simp only [ite_true, map_smul, weightedPartial, LinearMap.sum_apply, LinearMap.smul_apply,
      Derivation.coeFn_coe, pderiv_X, Pi.single_apply, Prod.mk.injEq, and_true]
    simp_rw [smul_ite, smul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, mul_comm (w j)]
  · simp [ha, weightedPartial, LinearMap.sum_apply, pderiv_X]

private theorem orthogonal_current_mode (u w : E D) (h : g D u w = 0)
    (m : ℤ) (hm : 0 ≤ m) :
    ((Y D (currentJet u 0))[[m]]) (currentJet w 0) = 0 := by
  rw [current_mode, currentJet]
  change (∑ i, u i • neutralMode D i m) (Finsupp.single 0 (lin 0 w)) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, neutralMode_single]
  obtain rfl | hpos := hm.eq_or_lt
  · simp [neutralPolynomialMode, bilinear]
  · let a := (m - 1).toNat
    have hm' : m = (a : ℤ) + 1 := by dsimp [a]; omega
    rw [hm']
    simp only [neutralPolynomialMode_positive, LinearMap.smul_apply, weightedPartial_lin]
    split_ifs with ha
    · simp only [ha, Nat.cast_zero, zero_add, one_smul]
      change (∑ i, u i • Finsupp.lsingle (R := ℂ) (0 : Charge D)
        ((∑ j, (D.G i j : ℂ) * w j) • (1 : Oscillator D))) = _
      have hg : ∑ i, u i * (∑ j, (D.G i j : ℂ) * w j) = 0 := by
        simpa only [g, Finset.mul_sum, mul_assoc] using h
      rw [← map_zero (Finsupp.lsingle (R := ℂ) (0 : Charge D)), ← zero_smul ℂ (1 : Oscillator D),
        ← hg, Finset.sum_smul, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_smul, mul_smul]
    · simp

/-- The public finite negative-product (normal-product) formula preserves
regularity on the indicated input when both ordered summands vanish. -/
private theorem negativeProduct_mode_eq_zero (a b w : Carrier D) (r n : ℤ) (hn : 0 ≤ n)
    (ha : ∀ m : ℤ, 0 ≤ m → ((Y D a)[[m]]) w = 0)
    (hb : ∀ m : ℤ, 0 ≤ m → ((Y D b)[[m]]) w = 0) :
    ((Y D (((Y D a)[[r]]) b))[[n]]) w = 0 := by
  rw [(stateField_iterate D a b w r n).2.2]
  have hl (j : ℕ) : ((Y D b)[[n + (j : ℤ)]]) w = 0 :=
    hb _ (by omega)
  have hr (j : ℕ) : ((Y D a)[[(j : ℤ)]]) w = 0 :=
    ha _ (by omega)
  simp only [hl, hr, map_zero, smul_zero, finsum_zero, sub_zero]

private theorem orthogonal_jet_mode (u w : E D) (h : g D u w = 0) (a : ℕ)
    (n : ℤ) (hn : 0 ≤ n) :
    ((Y D (currentJet u a))[[n]]) (currentJet w 0) = 0 := by
  rw [currentJet_eq_creation u a, ← current_mode]
  apply negativeProduct_mode_eq_zero _ _ _ _ n hn (orthogonal_current_mode u w h)
  intro m hm
  rw [LatticeAllStateField.stateField_vacuum, LatticeAllStateField.identity_modes, ite_eq_right]
  · rfl
  · omega

/-- Every nonnegative native untwisted mode of the complementary quadratic
annihilates the actual frame current. The creation labels are a+1 and b+1. -/
theorem complementary_quadratic_mode_eq_zero (c d : FrameIndex) (hd : d ≠ c)
    (a b : ℕ) (n : ℤ) (hn : 0 ≤ n) :
    ((Y leechData (frameQuadraticSource d a b))[[n]]) (currentJet (orthonormalBasis c) 0) = 0 := by
  let u := orthonormalBasis d
  let w := orthonormalBasis c
  have hgram : g leechData u w = 0 := by
    exact (orthonormalBasis_pairing d c).trans (ite_eq_right (Ne.symm hd))
  have hstate : frameQuadraticSource d a b =
      ((Y leechData (currentJet u 0))[[ -(a : ℤ) - 1 ]]) (currentJet u b) := by
    rw [current_mode, currentJet, polarized_creation]
    rfl
  rw [hstate]
  exact negativeProduct_mode_eq_zero _ _ _ _ n hn
    (orthogonal_current_mode u w hgram) (orthogonal_jet_mode u w hgram b)

open LatticeInvolution
open LatticeHalfFockChargedTensorCoefficients (ActualTensor)
open LatticeHalfFockCorrectedField (correctedField)
open HalfFock.LatticeHalfFockParityField (fixedParitySlice)
open TwistedGround.Orbifold.NativeOddTwistedIntertwiner (OddCarrier Twisted oddMode paritySign)
open IntertwinerZhuTop (Modes Borcherds shiftedModes iterateTerm firstTerm secondTerm)
open StateFieldResidueReconstruction (integerBinomial)
open ActualLeechHalfFockTensorSplit (nativeTensorSplit)
open ActualLeechHalfFockQuadraticTransport
  (doubledExponent nativeTensorSplit_quadratic_mode onSingle singleQuadraticMode)

private theorem sigma_lin (a : ℕ) (u : E D) : sigma D (lin a u) = -lin a u := by
  change sigma D (∑ i, u i • X (i, a)) = -(∑ i, u i • X (i, a))
  simp only [map_sum, sigma_smul, sigma_X, smul_neg, Finset.sum_neg_distrib]

/-- The current as a member of the actual odd untwisted module. -/
def frameOddCurrent (c : FrameIndex) : OddCarrier leechData :=
  ⟨currentJet (orthonormalBasis c) 0, by
    apply (mem_eigenspace leechData (-1) _).mpr
    change thetaLinear leechData (Finsupp.single 0 (lin 0 (orthonormalBasis c))) =
      (-1 : ℂ) • Finsupp.single 0 (lin 0 (orthonormalBasis c))
    rw [theta_single, neg_zero, sigma_lin, Finsupp.single_neg, neg_one_smul]⟩

/-- The quadratic as a member of the actual fixed vertex algebra. -/
def frameFixedQuadratic (d : FrameIndex) (a b : ℕ) : FixedCarrier leechData :=
  ⟨frameQuadraticSource d a b, (mem_fixedSpace leechData _).mpr (by
    change thetaLinear leechData (Finsupp.single 0
      (lin a (orthonormalBasis d) * lin b (orthonormalBasis d))) = _
    rw [theta_single, neg_zero, map_mul, sigma_lin, sigma_lin, neg_mul_neg]
    rfl)⟩

theorem oddMode_complementary_quadratic_eq_zero (c d : FrameIndex) (hd : d ≠ c)
    (a b : ℕ) (n : ℤ) (hn : 0 ≤ n) :
    oddMode leechData (frameFixedQuadratic d a b) n (frameOddCurrent c) = 0 :=
  Subtype.ext (complementary_quadratic_mode_eq_zero c d hd a b n hn)

private theorem oddMode_val (m : ℤ) (a : FixedCarrier leechData)
    (u : OddCarrier leechData) :
    (oddMode leechData a m u).val = ((Y leechData a.val)[[m]]) u.val := rfl

private def untwistedModes :
    Modes (FixedCarrier leechData) (OddCarrier leechData) (OddCarrier leechData) := fun m =>
  { toFun := fun a => oddMode leechData a m
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro u
      apply Subtype.ext
      simp only [LinearMap.add_apply, Submodule.coe_add, oddMode_val, map_add, Pi.add_apply]
    map_smul' := by
      intro z a
      apply LinearMap.ext
      intro u
      apply Subtype.ext
      simp only [LinearMap.smul_apply, Submodule.coe_smul, oddMode_val, map_smul, Pi.smul_apply,
        RingHom.id_apply] }

private theorem fixedParityMode_val (hu : IsUnit leechData.G.det) (s : Bool)
    (a : FixedCarrier leechData) (n : ℤ) (v : Twisted leechData hu s) :
    (((fixedParitySlice leechData hu (paritySign s) a)[[n]]) v).val =
      (correctedField leechData hu a.val).coeff (-2*n-2) v.val := by
  change (correctedField leechData hu a.val).coeff (2*(-n-1)) v.val = _
  rw [show 2*(-n-1) = -2*n-2 by omega]

/-- The native fixed-algebra action on the indicated actual twisted parity. -/
def twistedModes (hu : IsUnit leechData.G.det) (s : Bool) :
    Modes (FixedCarrier leechData) (Twisted leechData hu s) (Twisted leechData hu s) := fun m =>
  { toFun := fun a => (fixedParitySlice leechData hu (paritySign s) a)[[m]]
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      simp only [LinearMap.add_apply, Submodule.coe_add, fixedParityMode_val, map_add, Pi.add_apply]
    map_smul' := by
      intro z a
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      simp only [LinearMap.smul_apply, Submodule.coe_smul, fixedParityMode_val, map_smul,
        Pi.smul_apply, RingHom.id_apply] }

variable {hu : IsUnit leechData.G.det} {s t : Bool}

/-- The full finite mixed Jacobi condition with the three native actions. -/
abbrev MixedJacobi
    (I : Modes (OddCarrier leechData) (Twisted leechData hu s) (Twisted leechData hu t)) : Prop :=
  Borcherds untwistedModes (twistedModes hu s) (twistedModes hu t) I

/-- The native parity-changing family satisfies this exact admission condition. -/
theorem native_mixedJacobi (hu : IsUnit leechData.G.det) (s : Bool) :
    MixedJacobi (TwistedGround.Orbifold.NativeOddTwistedIntertwiner.J leechData hu s) := by
  intro a b v m q r
  exact TwistedGround.Orbifold.NativeOddTwistedIntertwiner.J_borcherds leechData hu s a b v m q r

private theorem twistedModes_val (s : Bool) (a : FixedCarrier leechData) (n : ℤ)
    (v : Twisted leechData hu s) :
    (twistedModes hu s n a v).val =
      (correctedField leechData hu a.val).coeff (-2*n-2) v.val := by
  exact fixedParityMode_val hu s a n v

/-- Specialize the actual finite mixed Jacobi law at r=0. The iterate vanishes
termwise and each product has only its zeroth term. This works for both
parities of the input and output and every integer label of the physical coset. -/
theorem complementary_quadratic_commutes
    {I : Modes (OddCarrier leechData) (Twisted leechData hu s) (Twisted leechData hu t)}
    (hI : MixedJacobi I) (c d : FrameIndex) (hd : d ≠ c) (a b : ℕ) (m q : ℤ) :
    (twistedModes hu t m (frameFixedQuadratic d a b)).comp (I q (frameOddCurrent c)) =
      (I q (frameOddCurrent c)).comp (twistedModes hu s m (frameFixedQuadratic d a b)) := by
  apply LinearMap.ext
  intro v
  change twistedModes hu t m (frameFixedQuadratic d a b) (I q (frameOddCurrent c) v) =
    I q (frameOddCurrent c) (twistedModes hu s m (frameFixedQuadratic d a b) v)
  have h := (hI (frameFixedQuadratic d a b) (frameOddCurrent c) v m q 0).2.2.2
  have hzero (j : ℕ) : oddMode leechData (frameFixedQuadratic d a b) (0 + (j : ℤ))
      (frameOddCurrent c) = 0 :=
    oddMode_complementary_quadratic_eq_zero c d hd a b _ (by omega)
  have hz (j : ℕ) : iterateTerm untwistedModes I (frameFixedQuadratic d a b)
      (frameOddCurrent c) v m q 0 j = 0 := by
    change integerBinomial m j • I (m + q - j)
      (oddMode leechData (frameFixedQuadratic d a b) (0 + (j : ℤ)) (frameOddCurrent c)) v = _
    rw [hzero, map_zero, LinearMap.zero_apply, smul_zero]
  simp only [hz, finsum_zero] at h
  rw [finsum_eq_single _ 0, finsum_eq_single _ 0] at h
  · have hproducts := sub_eq_zero.mp h.symm
    simpa only [firstTerm, secondTerm, integerBinomial, StateFieldResidueReconstruction.epsilon,
      Ring.choose_zero_right, Int.cast_one, pow_zero, zpow_zero, one_mul, one_smul,
      Nat.cast_zero, add_zero, sub_zero] using hproducts
  · intro j hj
    simp only [secondTerm, integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj),
      Int.cast_zero, mul_zero, zero_smul]
  · intro j hj
    simp only [firstTerm, integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj),
      Int.cast_zero, mul_zero, zero_smul]

/-- Physical-index version for any admitting coset. The off-coset branch
uses the stated support of the family. In both parity-changing channels the
physical coset is 1/2 + ℤ. -/
theorem complementary_quadratic_commutes_physical
    {F : ℂ → OddCarrier leechData →ₗ[ℂ] Twisted leechData hu s →ₗ[ℂ] Twisted leechData hu t}
    {σ : ℂ} (hF : MixedJacobi (shiftedModes F σ))
    (hsupport : ∀ p : ℂ, (∀ q : ℤ, p ≠ σ + (q : ℂ)) → F p = 0)
    (c d : FrameIndex) (hd : d ≠ c) (a b : ℕ) (m : ℤ) (p : ℂ) :
    (twistedModes hu t m (frameFixedQuadratic d a b)).comp (F p (frameOddCurrent c)) =
      (F p (frameOddCurrent c)).comp (twistedModes hu s m (frameFixedQuadratic d a b)) := by
  by_cases hp : ∃ q : ℤ, p = σ + (q : ℂ)
  · obtain ⟨q, rfl⟩ := hp
    exact complementary_quadratic_commutes hF c d hd a b m q
  · rw [hsupport p (fun q hq => hp ⟨q, hq⟩)]
    simp


open ActualLeechHalfFockTensorSplit
  (Complement ComplementPolynomial SinglePolynomial SplitPolynomial complementCurrent)
open ActualLeechHalfFockQuadraticTransport
  (modeInterval normalProduct quadratic_coefficient polarizedTensorCurrent
    nativeTensorSplit_current_complement)
open LatticeHalfFock (tensorCurrent tensor_current_truncation)
open LatticeHalfFockChargedTensorCoefficients (ActualGround)
open LatticeHalfFockFockNormalField (jetScalar)
open LatticeHalfFockFiniteCorrection (pairScalar)
open scoped TensorProduct

private def complementBound {c : FrameIndex} (p : ComplementPolynomial c) : ℕ :=
  p.vars.sup (fun x => x.2 + 1)

private theorem complementCurrent_vanish {c : FrameIndex} (d : Complement c)
    (p : ComplementPolynomial c) (k : ℤ) (hk : (complementBound p : ℤ) ≤ k) :
    complementCurrent d k p = 0 := by
  have hkn : 0 ≤ k := by omega
  lift k to ℕ using hkn
  have hp : (d, k) ∉ p.vars := by
    intro h
    have hbound := Finset.le_sup (f := fun x : Complement c × ℕ => x.2 + 1) h
    change k + 1 ≤ complementBound p at hbound
    omega
  change (k + 1 / 2 : ℂ) • pderiv (d, k) p = 0
  rw [pderiv_eq_zero_of_notMem_vars hp, smul_zero]

private abbrev complementTerm {c : FrameIndex} (d : Complement c)
    (a b : ℕ) (m : ℤ) (p : ComplementPolynomial c) (k : ℤ) :=
  (jetScalar a k * jetScalar b (m-k-1)) •
    normalProduct (complementCurrent d) (complementCurrent d) k (m-k-1) p

private theorem complementTerm_support {c : FrameIndex} (d : Complement c)
    (a b : ℕ) (m : ℤ) (p : ComplementPolynomial c) (R : ℕ) (hR : complementBound p ≤ R) :
    Function.support (complementTerm d a b m p) ⊆ ↑(modeInterval m R) := by
  intro k hk
  by_contra hout
  simp only [Finset.mem_coe, modeInterval, Finset.mem_Icc] at hout
  have hR' : (complementBound p : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  apply hk
  by_cases h : k < 0
  · have hv := complementCurrent_vanish d p (m-k-1) (by omega)
    simp only [complementTerm, normalProduct, ite_eq_left h, Module.End.mul_apply,
      hv, map_zero, smul_zero]
  · have hv := complementCurrent_vanish d p k (by omega)
    simp only [complementTerm, normalProduct, ite_eq_right h, Module.End.mul_apply,
      hv, map_zero, smul_zero]

private theorem complementTerm_finite {c : FrameIndex} (d : Complement c)
    (a b : ℕ) (m : ℤ) (p : ComplementPolynomial c) :
    Function.HasFiniteSupport (complementTerm d a b m p) :=
  (modeInterval m (complementBound p)).finite_toSet.subset
    (complementTerm_support d a b m p _ le_rfl)

/-- The corrected unit-direction quadratic on the complementary polynomial factor. -/
def complementQuadraticMode {c : FrameIndex} (d : Complement c) (a b : ℕ) (m : ℤ) :
    Module.End ℂ (ComplementPolynomial c) :=
  (show Module.End ℂ (ComplementPolynomial c) from
    { toFun := fun p => ∑ᶠ k, complementTerm d a b m p k
      map_add' := by
        intro p q
        simp only [complementTerm, map_add, smul_add]
        exact finsum_add_distrib (complementTerm_finite d a b m p)
          (complementTerm_finite d a b m q)
      map_smul' := by
        intro z p
        simp only [complementTerm, map_smul, RingHom.id_apply, smul_comm _ z]
        exact (smul_finsum' z (complementTerm_finite d a b m p)).symm }) +
  (if m = 0 then pairScalar (a+1) (b+1) • LinearMap.id else 0)

private theorem complementQuadraticMode_interval {c : FrameIndex} (d : Complement c)
    (a b : ℕ) (m : ℤ) (p : ComplementPolynomial c) (R : ℕ) (hR : complementBound p ≤ R) :
    complementQuadraticMode d a b m p = (∑ k ∈ modeInterval m R, complementTerm d a b m p k) +
      (if m = 0 then pairScalar (a+1) (b+1) • p else 0) := by
  unfold complementQuadraticMode
  rw [LinearMap.add_apply]
  change (∑ᶠ k, complementTerm d a b m p k) + _ = _
  rw [finsum_eq_sum_of_support_subset _ (complementTerm_support d a b m p R hR)]
  split_ifs <;> simp

/-- Lift a complementary-factor endomorphism by the two identity maps. -/
abbrev onComplement (c : FrameIndex) (hu : IsUnit leechData.G.det)
    (A : Module.End ℂ (ComplementPolynomial c)) :
    Module.End ℂ (SplitPolynomial c ⊗[ℂ] ActualGround leechData hu) :=
  TensorProduct.map (TensorProduct.map LinearMap.id A) LinearMap.id

private theorem split_complement_normal (c : FrameIndex) (hu : IsUnit leechData.G.det)
    (d : Complement c) (k l : ℤ) :
    (nativeTensorSplit c hu).conj
      (normalProduct (polarizedTensorCurrent hu (orthonormalBasis d.val))
        (polarizedTensorCurrent hu (orthonormalBasis d.val)) k l) =
      onComplement c hu (normalProduct (complementCurrent d) (complementCurrent d) k l) := by
  simp only [normalProduct]
  split_ifs <;>
    simp only [Module.End.mul_eq_comp, LinearEquiv.conj_comp,
      nativeTensorSplit_current_complement, onComplement, ← TensorProduct.map_comp,
      LinearMap.id_comp]

/-- In the split at c, the quadratic along d acts only on the complement. -/
theorem nativeTensorSplit_complementary_quadratic_mode (c : FrameIndex)
    (hu : IsUnit leechData.G.det) (d : Complement c) (a b : ℕ) (m : ℤ) :
    (nativeTensorSplit c hu).conj
        ((correctedField leechData hu (frameQuadraticSource d.val a b)).coeff
          (doubledExponent a b m)) =
      onComplement c hu (complementQuadraticMode d a b m) := by
  apply TensorProduct.ext'
  intro pq t
  induction pq using TensorProduct.inductionOn with
  | add pq qr hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
  | tmul p q =>
    let y : SplitPolynomial c ⊗[ℂ] ActualGround leechData hu := (p ⊗ₜ[ℂ] q) ⊗ₜ[ℂ] t
    let v := (nativeTensorSplit c hu).symm y
    have hv : nativeTensorSplit c hu v = y := (nativeTensorSplit c hu).apply_symm_apply y
    obtain ⟨N, hN⟩ := tensor_current_truncation leechData (ActualGround leechData hu) v
    let R := max N (complementBound q)
    have hR (i : Fin leechData.rank) (k : ℤ) (hk : (R : ℤ) ≤ k) :
        tensorCurrent leechData (ActualGround leechData hu) i k v = 0 :=
      hN i k ((by exact_mod_cast le_max_left N (complementBound q) :
        (N : ℤ) ≤ (R : ℤ)).trans hk)
    have hnormal (k l : ℤ) : nativeTensorSplit c hu
        (normalProduct (polarizedTensorCurrent hu (orthonormalBasis d.val))
          (polarizedTensorCurrent hu (orthonormalBasis d.val)) k l v) =
        onComplement c hu (normalProduct (complementCurrent d) (complementCurrent d) k l) y := by
      simpa only [LinearEquiv.conj_apply_apply] using
        LinearMap.congr_fun (split_complement_normal c hu d k l) y
    change nativeTensorSplit c hu
      ((correctedField leechData hu (frameQuadraticSource d.val a b)).coeff
        (doubledExponent a b m) v) = onComplement c hu (complementQuadraticMode d a b m) y
    rw [quadratic_coefficient hu _ _ a b m v R hR]
    simp only [orthonormalBasis_pairing, ite_true, mul_one, map_add, map_sum, map_smul,
      apply_ite (nativeTensorSplit c hu), map_zero, hnormal, hv]
    let put : ComplementPolynomial c →ₗ[ℂ] SplitPolynomial c ⊗[ℂ] ActualGround leechData hu :=
      ((TensorProduct.mk ℂ (SplitPolynomial c) (ActualGround leechData hu)).flip t).comp
        (TensorProduct.mk ℂ SinglePolynomial (ComplementPolynomial c) p)
    have hput (C : Module.End ℂ (ComplementPolynomial c)) :
        onComplement c hu C y = put (C q) := by
      simp only [onComplement, y, put, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    simp only [hput, complementQuadraticMode_interval d a b m q R (le_max_right _ _),
      complementTerm, map_add, map_sum, map_smul, apply_ite put, map_zero, show put q = y from rfl]

/-- The commutation formula in the exact split at the current direction.
The transported quadratic acts on the complementary factor alone. -/
theorem complementary_quadratic_commutes_current_split
    {I : Modes (OddCarrier leechData) (Twisted leechData hu s) (Twisted leechData hu t)}
    (hI : MixedJacobi I) (c : FrameIndex) (d : Complement c) (a b : ℕ) (m q : ℤ)
    (v : Twisted leechData hu s) :
    onComplement c hu (complementQuadraticMode d a b (m - (a : ℤ) - b - 1))
        (nativeTensorSplit c hu (I q (frameOddCurrent c) v).val) =
      nativeTensorSplit c hu
        (I q (frameOddCurrent c) (twistedModes hu s m (frameFixedQuadratic d.val a b) v)).val := by
  have hm : doubledExponent a b (m - (a : ℤ) - b - 1) = -2*m-2 := by
    unfold doubledExponent
    omega
  have hsplit := LinearMap.congr_fun
    (nativeTensorSplit_complementary_quadratic_mode c hu d a b (m - (a : ℤ) - b - 1))
    (nativeTensorSplit c hu (I q (frameOddCurrent c) v).val)
  rw [hm, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at hsplit
  rw [← hsplit]
  have h := LinearMap.congr_fun
    (complementary_quadratic_commutes hI c d.val d.property a b m q) v
  have hv := twistedModes_val t (frameFixedQuadratic d.val a b) m (I q (frameOddCurrent c) v)
  change (twistedModes hu t m (frameFixedQuadratic d.val a b) (I q (frameOddCurrent c) v)).val =
    (correctedField leechData hu (frameQuadraticSource d.val a b)).coeff (-2*m-2)
      (I q (frameOddCurrent c) v).val at hv
  rw [← hv]
  exact congrArg (fun x : Twisted leechData hu t => nativeTensorSplit c hu x.val) h

end D5.S3.VertexAlgebra.ActualLeechOddCurrentComplementaryCommutation
