/- GID: D5/S3/VertexAlgebra/Modules/RankOne/ActualRankOneDiagonalTop
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/RankOne/ActualRankOneDiagonalTop
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Top calculations for the actual rank-one diagonal sector. -/

import D5.S3.VertexAlgebra.Modules.RankOne.ActualRankOneOddZhu
import D5.S3.VertexAlgebra.Modules.RankOne.ActualHeisenbergTwistedJ
import D5.S3.VertexAlgebra.Modules.Zhu.IntertwinerZhuTop
import D5.S3.VertexAlgebra.Sectors.LatticeSectorBorcherds
import D5.S3.VertexAlgebra.LatticeHalfFockOriginalTranslation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.ActualRankOneDiagonalTop

open LatticeGeneratingFieldLocality LatticePositiveEnergy LatticeAllStateReconstruction
open LatticeInvolution LatticeSectorIntertwiner LatticeSugawaraConformal
open LatticeHalfFockChargedTensorCoefficients LatticeHalfFockCorrectedField
open LatticeHalfFockFiniteCorrection (pairScalar halfBinomial)
open LatticeHalfFockFockNormalField (jetScalar)
open HalfFock.LatticeHalfFockParityField
open scoped BigOperators DirectSum VertexOperator

noncomputable section

open _root_.D5.S3.VertexAlgebra.Lattice HalfFock
open LatticeAllStateField (vacuum)
open private omega1_eq two_currents_eq a31_grade v_eq
  circle_vacuum_two circle_vacuum_three translation_omega1
  translation_translation_omega1 omega1_star_omega1 from D5.S3.VertexAlgebra.Modules.RankOne.ActualRankOneOddZhu
open private neutralZeroMode pair_even pair_odd from D5.S3.VertexAlgebra.Modules.RankOne.ActualHeisenbergTwistedJ

variable {D : LatticeData}

/-- The actual fixed charge-zero states. On rank-one data this is the acting Heisenberg algebra. -/
def fixedNeutral (D : LatticeData) : Submodule ℂ (Carrier D) :=
  fixedSpace D ⊓ chargeSpace D 0

private def coordinatePolynomials (i : Fin D.rank) : Subalgebra ℂ (Oscillator D) :=
  Algebra.adjoin ℂ (Set.range fun n : ℕ => MvPolynomial.X (i, n))

private def coordinateImage (i : Fin D.rank) : Submodule ℂ (Carrier D) :=
  (coordinatePolynomials i).toSubmodule.map (Finsupp.lsingle 0)

/-- The embedded fixed polynomials in the oscillator variables of the chosen coordinate. -/
def fixedCoordinate (i : Fin D.rank) : Submodule ℂ (Carrier D) :=
  fixedSpace D ⊓ coordinateImage i

/-- For rank-one data the fixed neutral carrier is exactly the embedded fixed
polynomials in the jets of the chosen current. -/
theorem fixedNeutral_eq_fixedCoordinate (i : Fin D.rank) (hRank : D.rank = 1) :
    fixedNeutral D = fixedCoordinate i := by
  have hr : Set.range (fun n : ℕ => (MvPolynomial.X (i, n) : Oscillator D)) =
      Set.range (MvPolynomial.X : Index D → Oscillator D) := by
    ext p
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨(i, n), rfl⟩
    · rintro ⟨⟨j, n⟩, rfl⟩
      have hji : j = i := by
        apply Fin.ext
        omega
      subst j
      exact ⟨n, rfl⟩
  have ht : (⊤ : Subalgebra ℂ (Oscillator D)).toSubmodule = ⊤ := by
    ext p
    simp
  rw [fixedCoordinate, coordinateImage, coordinatePolynomials, hr, MvPolynomial.adjoin_range_X,
    ht, Submodule.map_top,
    fixedNeutral, chargeSpace]

theorem J_eq (i : Fin D.rank) (s : ℂ) : ActualRankOneOddZhu.J i s = ActualHeisenbergTwistedJ.J D i s := by
  simp only [ActualRankOneOddZhu.J, ActualHeisenbergTwistedJ.J, map_add, map_sub, map_smul, Finsupp.lsingle_apply]

theorem omega_eq (i : Fin D.rank) (s : ℂ) : ActualRankOneOddZhu.omega1 i s = ActualHeisenbergTwistedJ.omega D i s := by
  rw [omega1_eq, ActualHeisenbergTwistedJ.omega, map_smul, Finsupp.lsingle_apply]
  rw [div_eq_mul_inv, mul_comm]

private theorem a31_eq (i : Fin D.rank) (s : ℂ) :
    ActualRankOneOddZhu.a31 i s = s^2 • (Finsupp.single 0 (MvPolynomial.X (i, 2) *
      MvPolynomial.X (i, 0)) : Carrier D) :=
  two_currents_eq i s 2

private theorem single_mem_neutral (p : Oscillator D) :
    Finsupp.single (0 : Charge D) p ∈ chargeSpace D 0 := ⟨p, rfl⟩

theorem J_mem (i : Fin D.rank) (s : ℂ) : ActualRankOneOddZhu.J i s ∈ fixedNeutral D := by
  rw [J_eq]
  exact ⟨ActualHeisenbergTwistedJ.J_fixed D i s, ⟨_, rfl⟩⟩

theorem omega_mem (i : Fin D.rank) (s : ℂ) : ActualRankOneOddZhu.omega1 i s ∈ fixedNeutral D := by
  rw [omega_eq]
  exact ⟨ActualHeisenbergTwistedJ.omega_fixed D i s, ⟨_, rfl⟩⟩

theorem a31_mem (i : Fin D.rank) (s : ℂ) : ActualRankOneOddZhu.a31 i s ∈ fixedNeutral D := by
  rw [a31_eq]
  apply (fixedNeutral D).smul_mem
  refine ⟨(mem_fixedSpace D _).mpr ?_, single_mem_neutral _⟩
  change thetaLinear D (Finsupp.single 0 _) = _
  simp [theta_single, map_mul]

theorem vacuum_mem (D : LatticeData) : vacuum D ∈ fixedNeutral D :=
  ⟨(fixedVacuum D).property, single_mem_neutral 1⟩

theorem mode_mem {a b : Carrier D} (ha : a ∈ fixedNeutral D)
    (hb : b ∈ fixedNeutral D) (n : ℤ) : mu D a n b ∈ fixedNeutral D := by
  refine ⟨fixed_mode_closed D a b ha.1 hb.1 n, ?_⟩
  obtain ⟨p, rfl⟩ := ha.2
  obtain ⟨q, rfl⟩ := hb.2
  exact ⟨action D 0 p n q, single_action D 0 p q n⟩

theorem translation_mem {a : Carrier D} (ha : a ∈ fixedNeutral D) :
    translation D a ∈ fixedNeutral D := by
  rw [LatticeActualVertexAlgebra.translation_as_mode]
  exact mode_mem ha (vacuum_mem D) (-2)

private theorem omega_grade (i : Fin D.rank) (s : ℂ) :
    ActualRankOneOddZhu.omega1 i s ∈ grade D 2 := omega_eq i s ▸ ActualHeisenbergTwistedJ.omega_grade D i s

private theorem vacuum_grade (D : LatticeData) : vacuum D ∈ grade D 0 := by
  have h : energy D ((0 : Charge D), (0 : Exponent D)) = 0 := by
    simp [energy, chargeEnergy_zero, oscillatorEnergy]
  rw [← h, grade_eq_span]
  exact Submodule.subset_span ⟨_, rfl, by simp [vacuum]⟩

private theorem translation_grade (k : ℕ) {a : Carrier D} (ha : a ∈ grade D (k : ℤ)) :
    translation D a ∈ grade D ((k + 1 : ℕ) : ℤ) := by
  rw [LatticeActualVertexAlgebra.translation_as_mode]
  have h := LatticeCoefficientEnergy.actual_mode_grade D (k : ℤ) 0 (-2) a
    (vacuum D) ha (vacuum_grade D)
  rwa [show (k : ℤ) + 0 - (-2) - 1 = ((k + 1 : ℕ) : ℤ) by omega] at h

/-- The original coefficients on the fixed charge-zero source, with both inputs restricted. -/
def actingModes (D : LatticeData) :
    IntertwinerZhuTop.Modes (fixedNeutral D) (fixedNeutral D) (fixedNeutral D) :=
  fun n => LinearMap.mk₂ ℂ
    (fun a b => ⟨mu D a.val n b.val, mode_mem a.property b.property n⟩)
    (fun a b u => Subtype.ext (by simp [mu, map_add]))
    (fun c a b => Subtype.ext (by simp [mu, map_smul]))
    (fun a b u => Subtype.ext (by simp [mu, map_add]))
    (fun c a b => Subtype.ext (by simp [mu, map_smul]))

private theorem residue_val (k : ℕ) (r : ℤ) (a b : fixedNeutral D) :
    (IntertwinerZhuTop.residueProduct (actingModes D) k r a b).val =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) • mu D a.val (r + j) b.val := by
  simp [IntertwinerZhuTop.residueProduct, LinearMap.sum_apply, actingModes]

/-- Abe (6.0) as an equality inside the actual fixed charge-zero acting states. -/
theorem abe_6_0_fixedNeutral (i : Fin D.rank) (s : ℂ) (unit : s^2 * (D.G i i : ℂ) = 1) :
    let w : fixedNeutral D := ⟨ActualRankOneOddZhu.omega1 i s, omega_mem i s⟩
    let tw : fixedNeutral D := ⟨translation D w.val, translation_mem w.property⟩
    let j : fixedNeutral D := ⟨ActualRankOneOddZhu.J i s, J_mem i s⟩
    let a : fixedNeutral D := ⟨ActualRankOneOddZhu.a31 i s, a31_mem i s⟩
    let v : fixedNeutral D := ⟨vacuum D, vacuum_mem D⟩
    j - (4 : ℂ) • IntertwinerZhuTop.leftStar (actingModes D) 2 w w -
      (17 : ℂ) • w + (9 : ℂ) • a =
    (3 / 2 : ℂ) • IntertwinerZhuTop.circle (actingModes D) 3 tw v -
      (25 / 2 : ℂ) • IntertwinerZhuTop.circle (actingModes D) 2 w v := by
  dsimp only
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, residue_val]
  have h := ActualRankOneOddZhu.abe_6_0_circles i s unit
  rw [Lattice.ActualZhuProduct.star_homogeneous D 2 _ _ (omega_grade i s)] at h
  simpa only [Lattice.NormFourZhuFinite.circle, add_comm (-1 : ℤ),
    sub_eq_add_neg, add_comm (-2 : ℤ)] using h

/-- Every term of (6.0) lies in the embedded fixed rank-one coordinate algebra,
including when the ambient lattice has other oscillator coordinates. -/
theorem abe_6_0_fixedCoordinate (i : Fin D.rank) (s : ℂ)
    (unit : s^2 * (D.G i i : ℂ) = 1) :
    let ω := ActualRankOneOddZhu.omega1 i s
    ∃ j w q a c₃ c₂ : fixedCoordinate i,
      j.val = ActualRankOneOddZhu.J i s ∧ w.val = ω ∧
      q.val = Lattice.ActualZhuProduct.star D ω ω ∧
      a.val = ActualRankOneOddZhu.a31 i s ∧
      c₃.val = Lattice.NormFourZhuFinite.circle D 3 (translation D ω) (vacuum D) ∧
      c₂.val = Lattice.NormFourZhuFinite.circle D 2 ω (vacuum D) ∧
      j - (4 : ℂ) • q - (17 : ℂ) • w + (9 : ℂ) • a =
        (3 / 2 : ℂ) • c₃ - (25 / 2 : ℂ) • c₂ := by
  dsimp only
  let P := coordinatePolynomials i
  let S := coordinateImage i
  let N := fixedNeutral D
  let X (n : ℕ) : Oscillator D := MvPolynomial.X (i, n)
  let e (p : Oscillator D) : Carrier D := Finsupp.single 0 p
  let ω := ActualRankOneOddZhu.omega1 i s
  have hv (n : ℕ) : X n ∈ P := Algebra.subset_adjoin ⟨n, rfl⟩
  have single {p : Oscillator D} (hp : p ∈ P) : e p ∈ S := ⟨p, hp, rfl⟩
  have pair (a b : ℕ) : e (X a * X b) ∈ S := single (P.mul_mem (hv a) (hv b))
  have quartic : e (X 0 ^ 4) ∈ S := single (P.pow_mem (hv 0) 4)
  have w : ω ∈ S := by
    change ActualRankOneOddZhu.omega1 i s ∈ S
    rw [omega1_eq]
    exact S.smul_mem _ (pair 0 0)
  have j : ActualRankOneOddZhu.J i s ∈ S :=
    S.add_mem (S.sub_mem (S.smul_mem _ quartic) (S.smul_mem _ (pair 2 0)))
      (S.smul_mem _ (pair 1 1))
  have a : ActualRankOneOddZhu.a31 i s ∈ S := by
    rw [a31_eq]
    exact S.smul_mem _ (pair 2 0)
  have tw : translation D ω ∈ S := by
    rw [translation_omega1]
    exact S.smul_mem _ (pair 1 0)
  have ttw : translation D (translation D ω) ∈ S := by
    rw [translation_translation_omega1]
    exact S.add_mem (S.smul_mem _ (pair 2 0)) (S.smul_mem _ (pair 1 1))
  have q : Lattice.ActualZhuProduct.star D ω ω ∈ fixedCoordinate i := by
    constructor
    · apply (show N ≤ fixedSpace D from inf_le_left)
      rw [Lattice.ActualZhuProduct.star_homogeneous D 2 _ _ (omega_grade i s)]
      exact N.sum_mem (fun _ _ => N.smul_mem _ (mode_mem (omega_mem i s) (omega_mem i s) _))
    · rw [omega1_star_omega1 i s unit]
      exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ quartic)
        (S.smul_mem _ (pair 2 0))) (S.smul_mem _ (pair 1 0))) (S.smul_mem _ w)
  have wn : ω ∈ N := omega_mem i s
  have c3 : Lattice.NormFourZhuFinite.circle D 3 (translation D ω) (vacuum D)
      ∈ fixedCoordinate i := by
    rw [circle_vacuum_three]
    exact ⟨(N.add_mem (translation_mem (translation_mem wn))
      (N.smul_mem _ (translation_mem wn))).1, S.add_mem ttw (S.smul_mem _ tw)⟩
  have c2 : Lattice.NormFourZhuFinite.circle D 2 ω (vacuum D) ∈ fixedCoordinate i := by
    rw [circle_vacuum_two]
    exact ⟨(N.add_mem (translation_mem wn) (N.smul_mem _ wn)).1,
      S.add_mem tw (S.smul_mem _ w)⟩
  refine ⟨⟨_, (J_mem i s).1, j⟩, ⟨_, wn.1, w⟩, ⟨_, q⟩,
    ⟨_, (a31_mem i s).1, a⟩, ⟨_, c3⟩, ⟨_, c2⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact Subtype.ext (ActualRankOneOddZhu.abe_6_0_circles i s unit)

variable (D) (hu : IsUnit D.G.det)

private def coefficientAt (e : ℤ) :
    Carrier D →ₗ[ℂ] Module.End ℂ (ActualTensor D hu) where
  toFun a := (correctedField D hu a).coeff e
  map_add' a b := by simp
  map_smul' c a := by simp

/-- Use each signed homogeneous weight in the original energy decomposition to extract
its native corrected-field zero mode. -/
def zeroMode : Carrier D →ₗ[ℂ] Module.End ℂ (ActualTensor D hu) :=
  (DirectSum.toModule ℂ ℤ (Module.End ℂ (ActualTensor D hu)) (fun k =>
    (coefficientAt D hu (-2 * k)).comp (grade D k).subtype)).comp
    (carrierEnergyDecomposition D).toLinearMap

theorem zeroMode_homogeneous (k : ℕ) {a : Carrier D} (ha : a ∈ grade D (k : ℤ)) :
    zeroMode D hu a = ActualHeisenbergTwistedJ.twistedZeroMode D hu k a := by
  have he : carrierEnergyDecomposition D a =
      DirectSum.lof ℂ ℤ (fun n => grade D n) (k : ℤ) ⟨a, ha⟩ := by
    apply (carrierEnergyDecomposition D).symm.injective
    simp [carrierEnergyDecomposition]
  change DirectSum.toModule ℂ ℤ _ _ (carrierEnergyDecomposition D a) = _
  rw [he, DirectSum.toModule_lof]
  rfl

theorem zeroMode_translation (k : ℕ) {a : Carrier D} (ha : a ∈ grade D (k : ℤ)) :
    zeroMode D hu (translation D a) = -(k : ℂ) • zeroMode D hu a := by
  rw [zeroMode_homogeneous D hu (k + 1) (translation_grade k ha),
    zeroMode_homogeneous D hu k ha]
  apply LinearMap.ext
  intro v
  change (LatticeHalfFockCorrectedField.correctedField D hu (translation D a)).coeff
    (-2 * ((k + 1 : ℕ) : ℤ)) v =
      -(k : ℂ) • (LatticeHalfFockCorrectedField.correctedField D hu a).coeff (-2 * (k : ℤ)) v
  rw [LatticeHalfFockOriginalTranslation.correctedField_translation_physical,
    show -2 * ((k + 1 : ℕ) : ℤ) + 2 = -2 * (k : ℤ) by omega]
  congr 1
  push_cast
  ring

theorem zeroMode_omega_circle (i : Fin D.rank) (s : ℂ) :
    zeroMode D hu (Lattice.NormFourZhuFinite.circle D 2 (ActualRankOneOddZhu.omega1 i s) (vacuum D)) =
      0 := by
  rw [circle_vacuum_two, map_add, map_smul, zeroMode_translation D hu 2 (omega_grade i s)]
  rw [← add_smul]
  norm_num

theorem zeroMode_translation_omega_circle (i : Fin D.rank) (s : ℂ) :
    zeroMode D hu (Lattice.NormFourZhuFinite.circle D 3
      (translation D (ActualRankOneOddZhu.omega1 i s)) (vacuum D)) = 0 := by
  rw [circle_vacuum_three, map_add, map_smul,
    zeroMode_translation D hu 3 (translation_grade 2 (omega_grade i s))]
  rw [← add_smul]
  norm_num

/-- The actual native zero mode of the Abe representative vanishes on the whole corrected
tensor carrier, hence on both actual twisted lowest lines. -/
theorem zeroMode_abe_6_0 (i : Fin D.rank) (s : ℂ) (unit : s^2 * (D.G i i : ℂ) = 1) :
    zeroMode D hu (ActualRankOneOddZhu.J i s -
      (4 : ℂ) • Lattice.ActualZhuProduct.star D (ActualRankOneOddZhu.omega1 i s) (ActualRankOneOddZhu.omega1 i s) -
      (17 : ℂ) • ActualRankOneOddZhu.omega1 i s + (9 : ℂ) • ActualRankOneOddZhu.a31 i s) = 0 := by
  rw [ActualRankOneOddZhu.abe_6_0_circles i s unit, map_sub, map_smul, map_smul,
    zeroMode_translation_omega_circle, zeroMode_omega_circle]
  simp

/-- On the actual fixed-field slice a homogeneous native zero mode is the ordinary
mode of index `k - 1`. -/
theorem zeroMode_fixedParitySlice (k : ℕ) (a : fixedNeutral D)
    (ha : a.val ∈ grade D (k : ℤ)) (sign : ℂ) (w : paritySpace D hu sign) :
    zeroMode D hu a.val w.val =
      (((fixedParitySlice D hu sign ⟨a.val, a.property.1⟩)[[((k : ℤ) - 1)]]) w).val := by
  rw [zeroMode_homogeneous D hu k ha]
  exact (ActualHeisenbergTwistedJ.fixedParitySlice_zeroMode D hu k
    ⟨a.val, a.property.1⟩ sign w).symm

/-- The representative from the restricted acting modes has zero native action on either
twisted parity slice, in particular on its lowest line. -/
theorem zeroMode_abe_6_0_fixedNeutral (i : Fin D.rank) (s : ℂ)
    (unit : s^2 * (D.G i i : ℂ) = 1) :
    let w : fixedNeutral D := ⟨ActualRankOneOddZhu.omega1 i s, omega_mem i s⟩
    let j : fixedNeutral D := ⟨ActualRankOneOddZhu.J i s, J_mem i s⟩
    let a : fixedNeutral D := ⟨ActualRankOneOddZhu.a31 i s, a31_mem i s⟩
    zeroMode D hu (j - (4 : ℂ) • IntertwinerZhuTop.leftStar (actingModes D) 2 w w -
      (17 : ℂ) • w + (9 : ℂ) • a).val = 0 := by
  have h := zeroMode_abe_6_0 D hu i s unit
  rw [Lattice.ActualZhuProduct.star_homogeneous D 2 _ _ (omega_grade i s)] at h
  simpa only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_neg,
    Submodule.coe_smul, residue_val, sub_eq_add_neg, add_comm (-1 : ℤ)] using h

/-- The established eigenvalues on the even lowest line, for the actual source states. -/
theorem even_zeroModes (i : Fin D.rank) (s : ℂ) (unit : s^2 * (D.G i i : ℂ) = 1)
    (g : ActualGround D hu) :
    zeroMode D hu (ActualRankOneOddZhu.J i s) (ActualHeisenbergTwistedJ.evenGround D hu g) =
      (3 / 128 : ℂ) • ActualHeisenbergTwistedJ.evenGround D hu g ∧
    zeroMode D hu (ActualRankOneOddZhu.omega1 i s) (ActualHeisenbergTwistedJ.evenGround D hu g) =
      (1 / 16 : ℂ) • ActualHeisenbergTwistedJ.evenGround D hu g := by
  rw [J_eq, omega_eq, zeroMode_homogeneous D hu 4 (ActualHeisenbergTwistedJ.J_grade D i s),
    zeroMode_homogeneous D hu 2 (ActualHeisenbergTwistedJ.omega_grade D i s)]
  exact ⟨ActualHeisenbergTwistedJ.J_even D hu i s unit g, ActualHeisenbergTwistedJ.omega_even D hu i s unit g⟩

/-- The established eigenvalues on the odd lowest line, for the actual source states. -/
theorem odd_zeroModes (i : Fin D.rank) (s : ℂ) (unit : s^2 * (D.G i i : ℂ) = 1)
    (g : ActualGround D hu) :
    zeroMode D hu (ActualRankOneOddZhu.J i s) (ActualHeisenbergTwistedJ.oddGround D hu i g) =
      (-45 / 128 : ℂ) • ActualHeisenbergTwistedJ.oddGround D hu i g ∧
    zeroMode D hu (ActualRankOneOddZhu.omega1 i s) (ActualHeisenbergTwistedJ.oddGround D hu i g) =
      (9 / 16 : ℂ) • ActualHeisenbergTwistedJ.oddGround D hu i g := by
  rw [J_eq, omega_eq, zeroMode_homogeneous D hu 4 (ActualHeisenbergTwistedJ.J_grade D i s),
    zeroMode_homogeneous D hu 2 (ActualHeisenbergTwistedJ.omega_grade D i s)]
  exact ⟨ActualHeisenbergTwistedJ.J_odd D hu i s unit g, ActualHeisenbergTwistedJ.omega_odd D hu i s unit g⟩

/-- The weight-four quadratic state uses the same native rank-one coefficient
calculation as the two established (J\) eigenvalues. -/
theorem a31_even_zeroMode (i : Fin D.rank) (s : ℂ) (unit : s^2 * (D.G i i : ℂ) = 1)
    (g : ActualGround D hu) :
    zeroMode D hu (ActualRankOneOddZhu.a31 i s) (ActualHeisenbergTwistedJ.evenGround D hu g) =
      (15 / 128 : ℂ) • ActualHeisenbergTwistedJ.evenGround D hu g := by
  rw [zeroMode_homogeneous D hu 4 (a31_grade i s), a31_eq, map_smul, LinearMap.smul_apply]
  change s^2 • neutralZeroMode D hu 4 _ _ = _
  rw [pair_even D hu i 2 0 g, smul_smul]
  congr 1
  norm_num [pairScalar, halfBinomial, Finset.prod_range_succ]
  linear_combination (15 / 128 : ℂ) * unit

theorem a31_odd_zeroMode (i : Fin D.rank) (s : ℂ) (unit : s^2 * (D.G i i : ℂ) = 1)
    (g : ActualGround D hu) :
    zeroMode D hu (ActualRankOneOddZhu.a31 i s) (ActualHeisenbergTwistedJ.oddGround D hu i g) =
      (159 / 128 : ℂ) • ActualHeisenbergTwistedJ.oddGround D hu i g := by
  rw [zeroMode_homogeneous D hu 4 (a31_grade i s), a31_eq, map_smul, LinearMap.smul_apply]
  change s^2 • neutralZeroMode D hu 4 _ _ = _
  rw [pair_odd D hu i 2 0 g, smul_smul]
  congr 1
  norm_num [jetScalar, pairScalar, halfBinomial, Finset.prod_range_succ]
  linear_combination (159 / 128 : ℂ) * unit

/-! The diagonal obstruction uses only the finite left-star evaluation and the
diagonal specialization of the Virasoro evaluation of Abe's expansion. -/

open IntertwinerZhuTop

variable {D}

/-- The actual charge-zero first-input module of odd states. -/
def oddNeutral (D : LatticeData) : Submodule ℂ (Carrier D) :=
  minusSpace D ⊓ chargeSpace D 0

private theorem odd_mode_mem {a b : Carrier D} (ha : a ∈ fixedNeutral D)
    (hb : b ∈ oddNeutral D) (n : ℤ) : mu D a n b ∈ oddNeutral D := by
  constructor
  · apply (mem_eigenspace D (-1) _).mpr
    have hs := (mem_fixedSpace D _).mp ha.1
    have ht := (mem_eigenspace D (-1) _).mp hb.1
    simpa only [mu, one_smul, one_mul] using mode_eigenvalue_selection D 1 (-1) a b
      (by rw [one_smul]; exact hs) ht n
  · obtain ⟨p, rfl⟩ := ha.2
    obtain ⟨q, rfl⟩ := hb.2
    exact ⟨action D 0 p n q, single_action D 0 p q n⟩

/-- The original fixed-state modes on the actual charge-zero odd first input. -/
def oddModes (D : LatticeData) : Modes (fixedNeutral D) (oddNeutral D) (oddNeutral D) :=
  fun n => LinearMap.mk₂ ℂ
    (fun a b => ⟨mu D a.val n b.val, odd_mode_mem a.property b.property n⟩)
    (fun a b u => Subtype.ext (by simp [mu, map_add]))
    (fun c a b => Subtype.ext (by simp [mu, map_smul]))
    (fun a b u => Subtype.ext (by simp [mu, map_add]))
    (fun c a b => Subtype.ext (by simp [mu, map_smul]))

private theorem v_mem (i : Fin D.rank) (s : ℂ) :
    ActualRankOneOddZhu.v i s ∈ oddNeutral D := by
  rw [v_eq]
  apply (oddNeutral D).smul_mem
  refine ⟨(mem_eigenspace D (-1) _).mpr ?_, single_mem_neutral _⟩
  change thetaLinear D (Finsupp.single 0 _) = _
  simp [theta_single, Finsupp.single_neg]

/-- The actual unit-current state in the odd first input. -/
def current (i : Fin D.rank) (s : ℂ) : oddNeutral D :=
  ⟨ActualRankOneOddZhu.v i s, v_mem i s⟩

/-- The actual fixed quadratic state (h(-3)h(-1)mathbf 1). -/
def quadraticState (i : Fin D.rank) (s : ℂ) : fixedNeutral D :=
  ⟨ActualRankOneOddZhu.a31 i s, a31_mem i s⟩

private abbrev conformalState (i : Fin D.rank) (s : ℂ) : fixedNeutral D :=
  ⟨ActualRankOneOddZhu.omega1 i s, omega_mem i s⟩

private def conformalMode (i : Fin D.rank) (s : ℂ) (m : ℤ) :
    Module.End ℂ (oddNeutral D) :=
  oddModes D (m + 1) (conformalState i s)

/-- The original descendant expression on the right of Abe (6.3). -/
def abeDescendants (i : Fin D.rank) (s : ℂ) : oddNeutral D :=
  let v := current i s
  let L := conformalMode i s
  (3 : ℂ) • v + (12 : ℂ) • L (-1) v + (12 : ℂ) • L (-1) (L (-1) v) -
    (8 : ℂ) • L (-3) v + (16 : ℂ) • L (-2) (L (-1) v) -
    (1 / 2 : ℂ) • L (-4) v + (1 / 4 : ℂ) • L (-3) (L (-1) v) +
    (3 / 2 : ℂ) • L (-2) (L (-1) (L (-1) v))

theorem abe_6_3_oddNeutral (i : Fin D.rank) (s : ℂ)
    (unit : s^2 * (D.G i i : ℂ) = 1) :
    leftStar (oddModes D) 4 (quadraticState i s) (current i s) = abeDescendants i s := by
  apply Subtype.ext
  have hlo (m : ℤ) (b : oddNeutral D) :
      (conformalMode i s m b).val = ActualRankOneOddZhu.L i s m b.val := rfl
  have hstar : (leftStar (oddModes D) 4 (quadraticState i s) (current i s)).val =
      Lattice.ActualZhuProduct.star D (ActualRankOneOddZhu.a31 i s)
        (ActualRankOneOddZhu.v i s) := by
    rw [Lattice.ActualZhuProduct.star_homogeneous D 4 _ _ (a31_grade i s)]
    simp [residueProduct, LinearMap.sum_apply, oddModes, quadraticState, current,
      add_comm (-1 : ℤ), sub_eq_add_neg]
  rw [hstar]
  simp only [abeDescendants, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, hlo]
  exact ActualRankOneOddZhu.abe_6_3 i s unit

variable (D) (hu : IsUnit D.G.det)

def paritySign (odd : Bool) : ℂ := if odd then -1 else 1

/-- Ordinary fixed coefficients of the original corrected field, on one twisted parity. -/
def parityModes (odd : Bool) :
    Modes (fixedNeutral D) (paritySpace D hu (paritySign odd))
      (paritySpace D hu (paritySign odd)) :=
  fun n => LinearMap.mk₂ ℂ
    (fun a w => ((fixedParitySlice D hu (paritySign odd) ⟨a.val, a.property.1⟩)[[n]]) w)
    (fun a b w => Subtype.ext (by
      change (correctedField D hu (a.val + b.val)).coeff _ w.val = _
      simp only [map_add, Pi.add_apply, LinearMap.add_apply]
      rfl))
    (fun c a w => Subtype.ext (by
      change (correctedField D hu (c • a.val)).coeff _ w.val = _
      simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply]
      rfl))
    (fun a w v => map_add _ w v)
    (fun c a w => map_smul _ c w)

def lowestWeight (odd : Bool) : ℂ := if odd then 9 / 16 else 1 / 16
def jEigenvalue (odd : Bool) : ℂ := if odd then -45 / 128 else 3 / 128
private def a31Eigenvalue (odd : Bool) : ℂ := if odd then 159 / 128 else 15 / 128

/-- The native ground vectors for the selected rank-one twisted parity. -/
def lowestVector (i : Fin D.rank) (odd : Bool) (g : ActualGround D hu) :
    paritySpace D hu (paritySign odd) :=
  match odd with
  | false => ⟨ActualHeisenbergTwistedJ.evenGround D hu g,
      ActualHeisenbergTwistedJ.evenGround_mem D hu g⟩
  | true => ⟨ActualHeisenbergTwistedJ.oddGround D hu i g,
      ActualHeisenbergTwistedJ.oddGround_mem D hu i g⟩

private theorem quadratic_on_lowest (odd : Bool) (i : Fin D.rank) (s : ℂ)
    (unit : s^2 * (D.G i i : ℂ) = 1) (g : ActualGround D hu) :
    parityModes D hu odd 3 (quadraticState i s) (lowestVector D hu i odd g) =
      a31Eigenvalue odd • lowestVector D hu i odd g := by
  apply Subtype.ext
  change (((fixedParitySlice D hu (paritySign odd)
    ⟨ActualRankOneOddZhu.a31 i s, (a31_mem i s).1⟩)[[(4 : ℤ) - 1]])
      (lowestVector D hu i odd g)).val = _
  refine (zeroMode_fixedParitySlice D hu 4 (quadraticState i s) (a31_grade i s)
    (paritySign odd) (lowestVector D hu i odd g)).symm.trans ?_
  cases odd
  · exact a31_even_zeroMode D hu i s unit g
  · exact a31_odd_zeroMode D hu i s unit g

variable {D hu}

/-- Conditional diagonal top exclusion. The Ward premise is the evaluation of the
actual descendant expression. The output top is the indicated native lowest space. -/
theorem diagonal_top_obstruction (odd : Bool) (i : Fin D.rank) (s : ℂ)
    (unit : s^2 * (D.G i i : ℂ) = 1)
    {GV : ℤ → Submodule ℂ (fixedNeutral D)} {GU : ℤ → Submodule ℂ (oddNeutral D)}
    {GT : ℤ → Submodule ℂ (paritySpace D hu (paritySign odd))}
    [DirectSum.Decomposition GV] [DirectSum.Decomposition GU] [DirectSum.Decomposition GT]
    {I : Modes (oddNeutral D) (paritySpace D hu (paritySign odd))
      (paritySpace D hu (paritySign odd))}
    (jacobi : Borcherds (oddModes D) (parityModes D hu odd) (parityModes D hu odd) I)
    (hA : Shifts (oddModes D) GV GU GU)
    (hT : Shifts (parityModes D hu odd) GV GT GT) (hI : Shifts I GU GT GT)
    (hn : IntertwinerZhuTop.Nonnegative
      (M := ↥(paritySpace D hu (paritySign odd))) GT) (ha : quadraticState i s ∈ GV 4)
    (hv : current i s ∈ GU 0)
    (hLowest : ∀ y : GT 0, ∃ g, y.val = lowestVector D hu i odd g)
    (w : GT 0)
    (hWard : topMode I GU GT GT (abeDescendants i s) w =
      (2 * lowestWeight odd) • topMode I GU GT GT (current i s) w) :
    let y := topMode I GU GT GT (current i s) w
    (jEigenvalue odd - 4 * lowestWeight odd ^ 2 + lowestWeight odd) • y = 0 ∧ y = 0 := by
  have h := DFunLike.congr_fun
    (eval_leftStar jacobi hA hT hT hI hn hn (k := 4) ha hv) w
  rw [abe_6_3_oddNeutral i s unit, hWard, LinearMap.comp_apply] at h
  let y := topMode I GU GT GT (current i s) w
  have he : topMode (parityModes D hu odd) GV GT GT (quadraticState i s) y =
      a31Eigenvalue odd • y := by
    apply Subtype.ext
    rw [topMode_homogeneous hT (d := 4) ha]
    obtain ⟨g, hg⟩ := hLowest y
    rw [Submodule.coe_smul, hg]
    exact quadratic_on_lowest D hu odd i s unit g
  change (2 * lowestWeight odd) • y =
    topMode (parityModes D hu odd) GV GT GT (quadraticState i s) y at h
  rw [he] at h
  have heq : jEigenvalue odd - 4 * lowestWeight odd ^ 2 + lowestWeight odd =
      9 * (2 * lowestWeight odd - a31Eigenvalue odd) := by
    cases odd <;> norm_num [jEigenvalue, lowestWeight, a31Eigenvalue]
  let z : ActualTensor D hu := y.val.val
  have hz : (2 * lowestWeight odd) • z = a31Eigenvalue odd • z :=
    congrArg (fun t : GT 0 => t.val.val) h
  have hscalar : (jEigenvalue odd - 4 * lowestWeight odd ^ 2 + lowestWeight odd) • z = 0 := by
    rw [heq, mul_smul, sub_smul, hz, sub_self, smul_zero]
  have hne : jEigenvalue odd - 4 * lowestWeight odd ^ 2 + lowestWeight odd ≠ 0 := by
    cases odd <;> norm_num [jEigenvalue, lowestWeight]
  have hz0 : z = 0 := (smul_eq_zero.mp hscalar).resolve_left hne
  exact ⟨Subtype.ext (Subtype.ext hscalar), Subtype.ext (Subtype.ext hz0)⟩

#print axioms fixedNeutral_eq_fixedCoordinate
#print axioms abe_6_0_fixedNeutral
#print axioms abe_6_0_fixedCoordinate
#print axioms zeroMode_abe_6_0
#print axioms zeroMode_abe_6_0_fixedNeutral
#print axioms even_zeroModes
#print axioms odd_zeroModes
#print axioms a31_even_zeroMode
#print axioms a31_odd_zeroMode
#print axioms abe_6_3_oddNeutral
#print axioms diagonal_top_obstruction

end
end D5.S3.VertexAlgebra.ActualRankOneDiagonalTop
