/- GID: D5/S3/VertexAlgebra/Modules/RankOne/ActualCoordinateDiagonalCurrent
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/RankOne/ActualCoordinateDiagonalCurrent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual rank-one odd coordinate modes and the diagonal current calculation. -/

import D5.S3.VertexAlgebra.Modules.RankOne.RankOneTwistedTopDetection
import D5.S3.VertexAlgebra.Modules.RankOne.ActualRankOneDiagonalTop
import Mathlib.Analysis.Complex.Polynomial.Basic
import D5.S3.VertexAlgebra.Lattice.ActualLeechHyperbolic

/-! Abe's diagonal odd-current calculation on the literal one-coordinate
Heisenberg modules inside the ambient lattice. The relative twisted grading
is inherited from the ambient energy. The Ward calculation uses the local
conformal state and its own lowest weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.ActualCoordinateDiagonalCurrent

open LatticeGeneratingFieldLocality LatticeAllStateField LatticeInvolution
open LatticePositiveEnergy LatticeAllStateReconstruction LatticeSugawaraCurrents
open LatticeSectorIntertwiner (action single_action canonical)
open LatticeFiniteNegativeGeneration FieldNormalProduct
open RankOneTwistedParity RankOneTwistedTopDetection IntertwinerZhuTop MvPolynomial
open LatticeHalfFockChargedTensorCoefficients LatticeHalfFockCorrectedField
open LatticeHalfFockGradedTrace
open Lattice.ActualRankOneOddZhu (v omega1 a31 L)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open scoped VertexOperator DirectSum BigOperators TensorProduct

open private Supported coordinateSpace monomial_coordinate even_coordinate
  zero_word_off_coordinate from D5.S3.VertexAlgebra.Modules.RankOne.RankOneSource
open private canonical_coefficient_expansion from
  D5.S3.VertexAlgebra.Sewing.CanonicalOccupation
open private v_eq two_currents_eq x_grade a31_grade L_on_X
  quadratic_coeff_finite current_X_vanish current_positive_X current_negative current_zero
  current_positive_one jet_coeff omega1_coefficients from D5.S3.VertexAlgebra.Modules.RankOne.ActualRankOneOddZhu

noncomputable section

variable {D : LatticeData} {i : Fin D.rank} {a : ℂ}
variable {hu : IsUnit D.G.det} {g : ActualGround D hu} {e : ℕ}

/-- The odd zero-charge source supported on the selected oscillator coordinate. -/
def oddCoordinate (D : LatticeData) (i : Fin D.rank) : Submodule ℂ (Carrier D) :=
  minusSpace D ⊓ (coordinateSpace i).map (Finsupp.lsingle (0 : Charge D))

private theorem coordinate_mode {s t : Carrier D}
    (hs : s ∈ (coordinateSpace i).map (Finsupp.lsingle (0 : Charge D)))
    (ht : t ∈ (coordinateSpace i).map (Finsupp.lsingle (0 : Charge D))) (n : ℤ) :
    mu D s n t ∈ (coordinateSpace i).map (Finsupp.lsingle (0 : Charge D)) := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hs
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp ht
  refine Submodule.mem_map.mpr ⟨action D 0 p n q, ?_, single_action D 0 p q n⟩
  intro f hf
  change (canonical D 0 0 p n q).coeff f = 0
  rw [canonical_coefficient_expansion]
  apply Finset.sum_eq_zero
  intro u hu'
  apply Finset.sum_eq_zero
  intro d hd
  have hsu : Supported i u := by
    by_contra hn
    exact (mem_support_iff.mp hu') (hp u hn)
  have hsd : Supported i d := by
    by_contra hn
    exact (mem_support_iff.mp hd) (hq d hn)
  rw [zero_word_off_coordinate _ (fun x hx => hsu x
    ((Finsupp.mem_toMultiset _ _).mp (by simpa [occurrences] using hx))) n d f hsd hf,
    mul_zero]

theorem oddCoordinate_closed {s t : Carrier D} (hs : s ∈ evenHeisenberg D i)
    (ht : t ∈ oddCoordinate D i) (n : ℤ) : mu D s n t ∈ oddCoordinate D i := by
  refine ⟨(mem_eigenspace D (-1) _).mpr ?_, coordinate_mode (even_coordinate hs) ht.2 n⟩
  have hs' : theta D s = (1 : ℂ) • s := by
    simpa using evenHeisenberg_fixed D i s hs
  simpa only [mu, one_mul] using
    mode_eigenvalue_selection D 1 (-1) s t hs' ((mem_eigenspace D (-1) _).mp ht.1) n

def oddModes (D : LatticeData) (i : Fin D.rank) :
    Modes (evenHeisenberg D i) (oddCoordinate D i) (oddCoordinate D i) :=
  fun n => LinearMap.mk₂ ℂ
    (fun s t => ⟨mu D s.val n t.val, oddCoordinate_closed s.property t.property n⟩)
    (fun a b u => Subtype.ext (by simp [mu, map_add]))
    (fun c a b => Subtype.ext (by simp [mu, map_smul]))
    (fun a b u => Subtype.ext (by simp [mu, map_add]))
    (fun c a b => Subtype.ext (by simp [mu, map_smul]))

def oddGrade (D : LatticeData) (i : Fin D.rank) (d : ℤ) :
    Submodule ℂ (oddCoordinate D i) :=
  (grade D (1 + d)).comap (oddCoordinate D i).subtype

private theorem oddCoordinate_monomial {d : Exponent D} (hd : Supported i d)
    (hodd : (occurrences D d).length % 2 = 1) (c : ℂ) :
    Finsupp.single (0 : Charge D) (monomial d c) ∈ oddCoordinate D i := by
  refine ⟨(mem_eigenspace D (-1) _).mpr ?_, ⟨_, monomial_coordinate hd c, rfl⟩⟩
  change thetaLinear D (Finsupp.single 0 (monomial d c)) = _
  have hm : monomial d c = c • (monomial d (1 : ℂ) : Oscillator D) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, theta_single, neg_zero, sigma_smul, sigma_monomial, neg_one_pow_eq_pow_mod_two,
    hodd, pow_one, Finsupp.smul_single, smul_comm c]

theorem oddGrade_internal (D : LatticeData) (i : Fin D.rank) :
    DirectSum.IsInternal (oddGrade D i) := by
  classical
  let gen : Set (Carrier D) := {x | ∃ d : Exponent D, ∃ c : ℂ, Supported i d ∧
    (occurrences D d).length % 2 = 1 ∧ x = Finsupp.single 0 (monomial d c)}
  change DirectSum.IsInternal (fun d => (grade D (1 + d)).comap (oddCoordinate D i).subtype)
  apply internal_comap_of_span (fun d => grade D (1 + d))
    ((grades_independent D).comp (fun _ _ h => add_left_cancel h)) _ gen
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨d, c, hd, ho, rfl⟩
      exact oddCoordinate_monomial hd ho c
    · intro u hu'
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hu'.2
      have htheta := (mem_eigenspace D (-1) _).mp hu'.1
      change thetaLinear D (Finsupp.single 0 p) = (-1 : ℂ) • Finsupp.single 0 p at htheta
      rw [theta_single, neg_zero, Finsupp.smul_single] at htheta
      have hs := Finsupp.single_injective _ htheta
      have parity (d : Exponent D) (hd : d ∈ p.support) :
          (occurrences D d).length % 2 = 1 := by
        have h := congrArg (fun q : Oscillator D => q.coeff d) hs
        conv_lhs at h => rw [p.as_sum]
        have hmon (b : Exponent D) :
            sigma D (monomial b (p.coeff b)) =
              ((-1 : ℂ) ^ (occurrences D b).length * p.coeff b) • monomial b 1 := by
          have hc : monomial b (p.coeff b) = p.coeff b • monomial b 1 := by
            rw [smul_monomial, smul_eq_mul, mul_one]
          rw [hc, sigma_smul, sigma_monomial, smul_smul, mul_comm]
        simp only [map_sum, coeff_sum, hmon, coeff_smul, coeff_monomial,
          smul_eq_mul, mul_ite, mul_zero, mul_one] at h
        rw [Finset.sum_ite_eq', ite_eq_left hd] at h
        have hz := mul_right_cancel₀ (mem_support_iff.mp hd) h
        rw [neg_one_pow_eq_pow_mod_two] at hz
        by_contra hn
        rw [show (occurrences D d).length % 2 = 0 by omega, pow_zero] at hz
        norm_num at hz
      nth_rw 1 [p.as_sum]
      change (Finsupp.lsingle (0 : Charge D) : Oscillator D →ₗ[ℂ] Carrier D)
        (∑ d ∈ p.support, monomial d (p.coeff d)) ∈ _
      rw [map_sum]
      apply Submodule.sum_mem
      intro d hd
      exact Submodule.subset_span ⟨d, p.coeff d,
        by
          by_contra h
          exact (mem_support_iff.mp hd) (hp d h), parity d hd, rfl⟩
  · rintro _ ⟨d, c, _, _, rfl⟩
    refine ⟨energy D (0, d) - 1, ?_⟩
    rw [show 1 + (energy D (0,d) - 1) = energy D (0,d) by omega]
    have hb : carrierBasis D (0,d) ∈ grade D (energy D (0,d)) := by
      rw [grade_eq_span]
      exact Submodule.subset_span ⟨(0,d), rfl, rfl⟩
    simpa only [carrierBasis_apply, Finsupp.smul_single, smul_monomial, smul_eq_mul,
      mul_one] using (grade D _).smul_mem c hb

noncomputable instance (D : LatticeData) (i : Fin D.rank) :
    DirectSum.Decomposition (oddGrade D i) :=
  (oddGrade_internal D i).chooseDecomposition

theorem oddModes_shift :
    Shifts (oddModes D i) (sourceGrade D i) (oddGrade D i) (oddGrade D i) := by
  intro d b n s t hs ht
  change mu D s.val n t.val ∈ grade D (1 + (d+b-n-1))
  rw [show 1 + (d+b-n-1) = d+(1+b)-n-1 by omega]
  exact LatticeCoefficientEnergy.actual_mode_grade D d (1+b) n s.val t.val hs ht

private theorem even_word_mem (w : List ℕ) (hw : w.length % 2 = 0) :
    Finsupp.single (0 : Charge D) (coordinateWord D i w) ∈ evenHeisenberg D i :=
  Submodule.subset_span ⟨w, hw, rfl⟩

private theorem current_mem (i : Fin D.rank) (a : ℂ) :
    v i a ∈ oddCoordinate D i := by
  rw [v_eq]
  apply (oddCoordinate D i).smul_mem
  apply oddCoordinate_monomial (d := Finsupp.single (i, 0) 1)
  · intro x hx
    simpa using congrArg Prod.fst (Finset.mem_singleton.mp (Finsupp.support_single_subset hx))
  · simp [occurrences, Finsupp.toMultiset_single]

/-- The genuine normalized charge-zero current in the single-coordinate odd source. -/
def current (i : Fin D.rank) (a : ℂ) : oddCoordinate D i := ⟨v i a, current_mem i a⟩

private theorem current_grade : current i a ∈ oddGrade D i 0 := by
  change v i a ∈ grade D (1 + 0)
  rw [v_eq]
  exact (grade D 1).smul_mem a (x_grade i 0)

def omega (i : Fin D.rank) (a : ℂ) : evenHeisenberg D i := by
  refine ⟨omega1 i a, ?_⟩
  rw [ActualRankOneDiagonalTop.omega_eq]
  change (Finsupp.lsingle 0 : Oscillator D →ₗ[ℂ] Carrier D) (_ • _) ∈ _
  rw [map_smul]
  exact (evenHeisenberg D i).smul_mem _ (quadraticSource_mem D i 0)

def quadratic (i : Fin D.rank) (a : ℂ) : evenHeisenberg D i := by
  refine ⟨a31 i a, ?_⟩
  rw [show a31 i a = _ from two_currents_eq i a 2]
  exact (evenHeisenberg D i).smul_mem _ (quadraticSource_mem D i 2)

def jState (i : Fin D.rank) (a : ℂ) : evenHeisenberg D i := by
  refine ⟨Lattice.ActualRankOneOddZhu.J i a, ?_⟩
  rw [ActualRankOneDiagonalTop.J_eq]
  unfold HalfFock.ActualHeisenbergTwistedJ.J
  simp only [map_add, map_sub, map_smul]
  apply Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ ?_)
  · simpa [coordinateWord, pow_succ, mul_assoc] using (even_word_mem (D := D) (i := i) [0,0,0,0] (by decide))
  · exact quadraticSource_mem D i 2
  · simpa [coordinateWord] using (even_word_mem (D := D) (i := i) [1,1] (by decide))

private theorem omega_grade : omega i a ∈ sourceGrade D i 2 := by
  change omega1 i a ∈ grade D 2
  rw [ActualRankOneDiagonalTop.omega_eq]
  exact HalfFock.ActualHeisenbergTwistedJ.omega_grade D i a

private theorem quadratic_grade : quadratic i a ∈ sourceGrade D i 4 :=
  a31_grade i a

private theorem jState_grade : jState i a ∈ sourceGrade D i 4 := by
  change Lattice.ActualRankOneOddZhu.J i a ∈ grade D 4
  rw [ActualRankOneDiagonalTop.J_eq]
  exact HalfFock.ActualHeisenbergTwistedJ.J_grade D i a

private def sourceL (i : Fin D.rank) (a : ℂ) (m : ℤ) : Module.End ℂ (oddCoordinate D i) :=
  oddModes D i (m+1) (omega i a)

private theorem sourceL_grade (m d : ℤ) {u : oddCoordinate D i} (hd : u ∈ oddGrade D i d) :
    sourceL i a m u ∈ oddGrade D i (d-m) := by
  simpa only [sourceL, show (2 : ℤ) + d - (m+1) - 1 = d-m by omega] using
    oddModes_shift (n := m+1) (omega_grade (i := i) (a := a)) hd

private theorem sourceL_zero_jet (hn : a^2 * (D.G i i : ℂ) = 1)
    (r : ℕ) (hr : r ≤ 2) :
    L i a 0 (Finsupp.single 0 (X (i,r))) =
      ((r : ℂ) + 1) • Finsupp.single 0 (X (i,r)) := by
  have hquad :
      ((FieldNormalProduct.normalMinusOne (dividedDerivative 0 (neutralField D i))
        (neutralField D i)).1[[1]]) (Finsupp.single 0 (X (i,r))) =
      (2 * ((r : ℂ) + 1) * (D.G i i : ℂ)) • Finsupp.single 0 (X (i,r)) := by
    rw [quadratic_coeff_finite i 0 _ _ (by decide)
      (fun m hm => current_X_vanish i r m (by omega)) (by decide)]
    interval_cases r <;>
      norm_num [-neutralMode_single, -Finsupp.smul_single, Finset.sum_range_succ,
        jet_coeff, Ring.choose_zero_right, current_positive_X, current_negative,
        current_zero, current_positive_one, smul_smul] <;> try module
  rw [L_on_X]
  change ((2 : ℂ)⁻¹ * a^2) •
    (((FieldNormalProduct.normalMinusOne (dividedDerivative 0 (neutralField D i))
        (neutralField D i)).1[[1]]) (Finsupp.single 0 (X (i,r)))) = _
  rw [hquad, smul_smul]
  congr 1
  linear_combination ((r : ℂ) + 1) * hn

private theorem sourceL_neg_one_jet (hn : a^2 * (D.G i i : ℂ) = 1)
    (r : ℕ) (hr : r ≤ 1) :
    L i a (-1) (Finsupp.single 0 (X (i,r))) =
      ((r : ℂ) + 1) • Finsupp.single 0 (X (i,r+1)) := by
  obtain ⟨h₀, h₁, _⟩ := omega1_coefficients i
  have hquad :
      ((FieldNormalProduct.normalMinusOne (dividedDerivative 0 (neutralField D i))
        (neutralField D i)).1[[0]]) (Finsupp.single 0 (X (i,r))) =
      (2 * ((r : ℂ) + 1) * (D.G i i : ℂ)) • Finsupp.single 0 (X (i,r+1)) := by
    interval_cases r
    · convert h₀ using 2
      norm_num
    · convert h₁ using 2
      norm_num
  rw [L_on_X]
  change ((2 : ℂ)⁻¹ * a^2) •
    (((FieldNormalProduct.normalMinusOne (dividedDerivative 0 (neutralField D i))
        (neutralField D i)).1[[0]]) (Finsupp.single 0 (X (i,r)))) = _
  rw [hquad, smul_smul]
  congr 1
  linear_combination ((r : ℂ) + 1) * hn

private theorem normalized (hn : a^2 * (D.G i i : ℂ) = 1) :
    a * (a * (D.G i i : ℂ)) = 1 := by
  simpa only [pow_two, mul_assoc] using hn

private theorem normalized_ne_zero (hn : a^2 * (D.G i i : ℂ) = 1) : a ≠ 0 := by
  intro ha
  simp [ha] at hn


def localWeight (e : ℕ) : ℂ := 1 / 16 + (e : ℂ) / 2

def jEigenvalue (e : ℕ) : ℂ := if e = 0 then 3 / 128 else -45 / 128

private theorem on_top_line
    {K : Module.End ℂ (Sector D hu i a g e)} {c : ℂ} (he : e < 2)
    (h : K (lowestVector he) = c • lowestVector he)
    (w : sectorGrade D hu i a g e 0) : K w.val = c • w.val := by
  have hw : w.val ∈ ℂ ∙ lowestVector he := (sectorGrade_zero_eq_line he).le w.property
  rw [Submodule.mem_span_singleton] at hw
  obtain ⟨b, hb⟩ := hw
  rw [← hb, map_smul, h, smul_comm b c]

open HalfFock.ActualHeisenbergTwistedJ (twistedZeroMode evenGround oddGround)
open private seed from D5.S3.VertexAlgebra.Modules.RankOne.RankOneTwistedTopDetection
open private mode_eq_zero_of_negative from D5.S3.VertexAlgebra.Modules.Zhu.IntertwinerZhuTop

private theorem lowest_even_val (he : 0 < 2) :
    (lowestVector (D := D) (hu := hu) (i := i) (a := a) (g := g) he).val =
      evenGround D hu g := by
  simp [lowestVector, seed, put, evenGround]

private theorem lowest_odd_val (he : 1 < 2) :
    (lowestVector (D := D) (hu := hu) (i := i) (a := a) (g := g) he).val =
      a • oddGround D hu i g := by
  simp [lowestVector, seed, put, coordinate, oddGround, TensorProduct.smul_tmul']

private theorem omega_top (hn : a^2 * (D.G i i : ℂ) = 1) (he : e < 2)
    (w : sectorGrade D hu i a g e 0) :
    sectorModes (normalized hn) he 1 (omega i a) w.val = localWeight e • w.val := by
  apply on_top_line he _ w
  apply Subtype.ext
  rw [sectorModes_val]
  change twistedZeroMode D hu 2 (omega1 i a) (lowestVector he).val =
    localWeight e • (lowestVector he).val
  rw [ActualRankOneDiagonalTop.omega_eq]
  interval_cases e
  · rw [lowest_even_val]
    simpa [localWeight] using HalfFock.ActualHeisenbergTwistedJ.omega_even D hu i a hn g
  · rw [lowest_odd_val, map_smul, HalfFock.ActualHeisenbergTwistedJ.omega_odd D hu i a hn,
      smul_comm]
    norm_num [localWeight]

private theorem j_top (hn : a^2 * (D.G i i : ℂ) = 1) (he : e < 2)
    (w : sectorGrade D hu i a g e 0) :
    sectorModes (normalized hn) he 3 (jState i a) w.val = jEigenvalue e • w.val := by
  apply on_top_line he _ w
  apply Subtype.ext
  rw [sectorModes_val]
  change twistedZeroMode D hu 4 (Lattice.ActualRankOneOddZhu.J i a) (lowestVector he).val =
    jEigenvalue e • (lowestVector he).val
  rw [ActualRankOneDiagonalTop.J_eq]
  interval_cases e
  · rw [lowest_even_val]
    simpa [jEigenvalue] using HalfFock.ActualHeisenbergTwistedJ.J_even D hu i a hn g
  · rw [lowest_odd_val, map_smul, HalfFock.ActualHeisenbergTwistedJ.J_odd D hu i a hn, smul_comm]
    simp [jEigenvalue]

private theorem twistedL_positive (hn : a^2 * (D.G i i : ℂ) = 1) (he : e < 2)
    (w : sectorGrade D hu i a g e 0) (m : ℤ) (hm : 0 < m) :
    sectorModes (normalized hn) he (m+1) (omega i a) w.val = 0 := by
  have h := sectorModes_shift (normalized hn) he (n := m+1) (omega_grade (a := a)) w.property
  rwa [sectorGrade_nonnegative he _ (by omega), Submodule.mem_bot] at h

private def translationOmega (i : Fin D.rank) (a : ℂ) : evenHeisenberg D i :=
  sourceModes D i (-2) (omega i a) (sourceVacuum D i)

private theorem translationOmega_grade : translationOmega i a ∈ sourceGrade D i 3 := by
  simpa only [translationOmega, show (2 : ℤ) + 0 - (-2) - 1 = 3 by decide] using
    sourceModes_shift D i (n := -2) (omega_grade (a := a)) (sourceVacuum_mem_grade_zero D i)

private theorem residue_val {P : Submodule ℂ (Carrier D)} {M : Modes (evenHeisenberg D i) P P}
    (hM : ∀ n s (t : P), (M n s t).val = mu D s.val n t.val)
    (k : ℕ) (r : ℤ) (s : evenHeisenberg D i) (t : P) :
    (residueProduct M k r s t).val =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) • mu D s.val (r+j) t.val := by
  change P.subtype (residueProduct M k r s t) = _
  simp [residueProduct, LinearMap.sum_apply, map_sum, map_smul, hM]

/-- Abe (6.0) in the even coordinate algebra with the actual state modes. -/
theorem abe_6_0_coordinate (i : Fin D.rank) (a : ℂ) (hn : a^2 * (D.G i i : ℂ) = 1) :
    let ω := omega i a
    let u := sourceVacuum D i
    let M := sourceModes D i
    jState i a + (-4 : ℂ) • leftStar M 2 ω ω + (-17 : ℂ) • ω + (9 : ℂ) • quadratic i a =
      (3 / 2 : ℂ) • circle M 3 (translationOmega i a) u + (-25 / 2 : ℂ) • circle M 2 ω u := by
  dsimp only
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul,
    residue_val (M := sourceModes D i) (fun _ _ _ => rfl)]
  have h := Lattice.ActualRankOneOddZhu.abe_6_0_circles i a hn
  have hω : omega1 i a ∈ grade D 2 := omega_grade (i := i) (a := a)
  rw [Lattice.ActualZhuProduct.star_homogeneous D 2 _ _ hω,
    LatticeActualVertexAlgebra.translation_as_mode] at h
  have hJ : (jState i a).val = Lattice.ActualRankOneOddZhu.J i a := rfl
  have hW : (omega i a).val = omega1 i a := rfl
  have hA : (quadratic i a).val = a31 i a := rfl
  have hV : (sourceVacuum D i).val = vacuum D := rfl
  have hT : (translationOmega i a).val = mu D (omega1 i a) (-2) (vacuum D) := rfl
  simp only [hJ, hW, hA, hV, hT]
  simpa only [Lattice.NormFourZhuFinite.circle, add_comm (-1 : ℤ),
    sub_eq_add_neg, add_comm (-2 : ℤ), mu, neg_smul, neg_div] using h

section AbeSixZero

local notation "Gₜ" => sectorGrade D hu i a g e

/-- Evaluation of (6.0) on the genuine twisted highest line. -/
theorem abe_6_0_top (hn : a^2 * (D.G i i : ℂ) = 1) (he : e < 2)
    (w : sectorGrade D hu i a g e 0) :
    (9 : ℂ) • sectorModes (normalized hn) he 3 (quadratic i a) w.val =
      (4 * (localWeight e)^2 + 17 * localWeight e - jEigenvalue e) • w.val := by
  let M := sectorModes (hu := hu) (g := g) (normalized hn) he
  let T := topMode M (sourceGrade D i) Gₜ Gₜ
  have hM := sectorModes_shift (hu := hu) (g := g) (normalized hn) he
  have hJ := sectorModes_borcherds (hu := hu) (g := g) (normalized hn) he
  have hN : IntertwinerZhuTop.Nonnegative (M := Sector D hu i a g e) Gₜ := sectorGrade_nonnegative he
  have hS := sourceModes_shift D i
  have left := eval_leftStar hJ hS hM hM hM hN hN (k := 2) (omega_grade (a := a)) (omega_grade (a := a))
  have circle₃ := eval_circle hJ hS hM hM hN hN (k := 3)
    (translationOmega_grade (i := i) (a := a)) (sourceVacuum_mem_grade_zero D i)
  have circle₂ := eval_circle hJ hS hM hM hN hN (k := 2)
    (omega_grade (i := i) (a := a)) (sourceVacuum_mem_grade_zero D i)
  have hω : T (omega i a) w = localWeight e • w := by
    apply Subtype.ext
    rw [topMode_homogeneous hM (d := 2) omega_grade]
    exact omega_top hn he w
  have hj : T (jState i a) w = jEigenvalue e • w := by
    apply Subtype.ext
    rw [topMode_homogeneous hM (d := 4) jState_grade]
    exact j_top hn he w
  let atTop : evenHeisenberg D i →ₗ[ℂ] Sector D hu i a g e :=
    ((Gₜ 0).subtype.comp (LinearMap.applyₗ (R := ℂ) w)).comp T
  have h := congrArg atTop (abe_6_0_coordinate i a hn)
  simp only [map_add, map_smul] at h
  have atTop_apply (u : evenHeisenberg D i) : atTop u = (T u w).val := rfl
  simp only [atTop_apply] at h
  change T (circle _ 3 _ _) = _ at circle₃
  change T (circle _ 2 _ _) = _ at circle₂
  change T (leftStar (sourceModes D i) 2 (omega i a) (omega i a)) =
    (T (omega i a)).comp (T (omega i a)) at left
  rw [left, circle₃, circle₂, LinearMap.comp_apply, hω, map_smul, hω, hj] at h
  simp only [LinearMap.zero_apply, smul_smul] at h
  simp only [Submodule.coe_smul, Submodule.coe_zero] at h
  rw [topMode_homogeneous hM (d := 4) quadratic_grade] at h
  have h' := congrArg (fun v : Sector D hu i a g e => v.val) h
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, smul_zero, add_zero,
    smul_smul] at h' ⊢
  have hsum := eq_neg_of_add_eq_zero_right h'
  simp only [← add_smul, ← neg_smul] at hsum
  refine hsum.trans ?_
  congr 1
  ring

end AbeSixZero

private def abeDescendants (i : Fin D.rank) (a : ℂ) : oddCoordinate D i :=
  let v := current i a
  let L := sourceL i a
  (3 : ℂ) • v + (12 : ℂ) • L (-1) v + (12 : ℂ) • L (-1) (L (-1) v) -
    (8 : ℂ) • L (-3) v + (16 : ℂ) • L (-2) (L (-1) v) -
    (1 / 2 : ℂ) • L (-4) v + (1 / 4 : ℂ) • L (-3) (L (-1) v) +
    (3 / 2 : ℂ) • L (-2) (L (-1) (L (-1) v))

private theorem abe_6_3_coordinate (hn : a^2 * (D.G i i : ℂ) = 1) :
    leftStar (oddModes D i) 4 (quadratic i a) (current i a) = abeDescendants i a := by
  apply Subtype.ext
  rw [residue_val (fun _ _ _ => rfl)]
  have h := Lattice.ActualRankOneOddZhu.abe_6_3 i a hn
  rw [Lattice.ActualZhuProduct.star_homogeneous D 4 _ _ (a31_grade i a)] at h
  have hv (m : ℤ) (u : oddCoordinate D i) : (sourceL i a m u).val = L i a m u.val := rfl
  have hv' : (current i a).val = v i a := rfl
  have ha : (quadratic i a).val = a31 i a := rfl
  simpa only [abeDescendants, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_neg,
    Submodule.coe_smul, hv, hv', ha, add_comm (-1 : ℤ), sub_eq_add_neg] using h

section Ward

variable (hn : a^2 * (D.G i i : ℂ) = 1) (he : e < 2)
variable {I : Modes (oddCoordinate D i) (Sector D hu i a g e) (Sector D hu i a g e)}

local notation "G" => sectorGrade D hu i a g e
local notation "B" => sectorModes (hu := hu) (g := g) (normalized hn) he

/-- The `p = 1` Virasoro Jacobi recurrence on the top. The mode shifts force all
non-top forward inputs to vanish and the positive modes kill the reverse input. -/
private theorem descendant_top (jacobi : Borcherds (oddModes D i) B B I)
    (hI : Shifts I (oddGrade D i) G G) (w : G 0)
    (d : ℤ) {u : oddCoordinate D i} (hd : u ∈ oddGrade D i d)
    (h₀ : sourceL i a 0 u = (1 + (d : ℂ)) • u)
    (m : ℕ) (hm : 0 < m) :
    let T := fun v => topMode I (oddGrade D i) G G v w
    T (sourceL i a (-(m : ℤ)) u) =
      ((-1 : ℂ)^(m-1) * (localWeight e - (m : ℂ) * localWeight e - (1+(d : ℂ)))) • T u := by
  dsimp only
  let A (k : ℕ) := I (d + (k : ℤ) - 1) (sourceL i a (-(k : ℤ)) u) w.val
  let z := I (d-1) u w.val
  let h := localWeight e
  have vanish (k j : ℕ) (hkj : 0 < k+j) : I (d + (k : ℤ) - 1 + j) u w.val = 0 := by
    exact mode_eq_zero_of_negative hI (sectorGrade_nonnegative he) hd w.property (by omega)
  have recurse (k : ℕ) :
      A (k+1) + A k = (if k = 0 then h • z else 0) - ((-1 : ℂ)^k * h) • z := by
    let q : ℤ := d+(k : ℤ)-1
    let r : ℤ := -(k : ℤ)
    let ω := omega i a
    have H := (jacobi ω u w.val 1 q r).2.2.2
    have it : (∑ᶠ j, iterateTerm (oddModes D i) I ω u w.val 1 q r j) = A (k+1) + A k := by
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have b₀ : integerBinomial 1 0 = 1 := by simp [integerBinomial]
        have b₁ : integerBinomial 1 1 = 1 := by simp [integerBinomial]
        simp only [iterateTerm, b₀, b₁, one_smul, A, sourceL, ω]
        have hmode₀ : r + (0 : ℕ) = -(↑(k+1) : ℤ) + 1 := by dsimp [r]; omega
        have hmode₁ : r + (1 : ℕ) = -(k : ℤ) + 1 := rfl
        have hind₀ : (1 : ℤ) + q - (0 : ℕ) = d + (↑(k+1) : ℤ) - 1 := by dsimp [q]; omega
        have hind₁ : (1 : ℤ) + q - (1 : ℕ) = d + (k : ℤ) - 1 := by dsimp [q]; omega
        rw [hmode₀, hmode₁, hind₀, hind₁]
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range]
        by_contra! hj'
        have hb : integerBinomial 1 j = 0 := by
          change integerBinomial ((1 : ℕ) : ℤ) j = 0
          unfold integerBinomial
          rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : 1 < j)]
          simp
        exact hj (by simp [iterateTerm, hb])
    have fw : (∑ᶠ j, firstTerm B I ω u w.val 1 q r j) =
        if k = 0 then h • z else 0 := by
      rw [finsum_eq_single _ 0]
      · by_cases hk : k = 0
        · subst k
          have hz : z ∈ G 0 := by
            simpa only [z, show d + 0 - (d - 1) - 1 = 0 by omega] using
              hI (n := d-1) hd w.property
          simpa [firstTerm, integerBinomial, q, r, ω, h, z] using omega_top hn he ⟨z, hz⟩
        · have hz : I (q + (0 : ℕ)) u w.val = 0 := vanish k 0 (by omega)
          simp only [firstTerm, hz, map_zero, smul_zero, ite_eq_right hk]
      · intro j hj
        simp only [firstTerm, q, vanish k j (by omega), map_zero, smul_zero]
    have rv : (∑ᶠ j, secondTerm B I ω u w.val 1 q r j) = ((-1 : ℂ)^k * h) • z := by
      rw [finsum_eq_single _ 0]
      · have hr : q + r - (0 : ℕ) = d - 1 := by dsimp [q, r]; omega
        have sign : epsilon r = (-1 : ℂ)^k := by
          rw [show r = -(k : ℤ) from rfl, StateFieldResidueReconstruction.epsilon, zpow_neg, zpow_natCast, ← inv_pow,
            inv_neg, inv_one]
        rw [secondTerm, hr]
        simp [sign, integerBinomial, ω, omega_top hn he w, h, z, smul_smul]
      · intro j hj
        have hp := twistedL_positive hn he w (j : ℤ) (by omega)
        simp [secondTerm, ω, show (1 : ℤ) + j = j + 1 by omega, hp]
    rwa [it, fw, rv] at H
  have base : A 1 = -(1+(d : ℂ)) • z := by
    have hbase := recurse 0
    have ha : A 0 = (1+(d : ℂ)) • z := by simp [A, h₀, z]
    have hz : A 1 + (1+(d : ℂ)) • z = 0 := by
      rw [ha] at hbase
      change A 1 + (1+(d : ℂ)) • z = _ at hbase
      rw [hbase]
      simp only [ite_true, pow_zero, one_mul]
      apply Subtype.ext
      simp only [Submodule.coe_sub, Submodule.coe_zero]
      exact sub_self _
    calc
      A 1 = A 1 + (1+(d : ℂ)) • z - (1+(d : ℂ)) • z := by abel
      _ = _ := by
        rw [hz]
        apply Subtype.ext
        simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_zero, zero_sub, neg_smul]
  have factor (k : ℕ) :
      A (k+1) = ((-1 : ℂ)^k * (h - ((k+1 : ℕ) : ℂ) * h - (1+(d : ℂ)))) • z := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      have hrec := recurse (k+1)
      rw [ih, ite_eq_right (by omega : k+1 ≠ 0)] at hrec
      have heq :
          A (k+1+1) = (0 : Sector D hu i a g e) - ((-1 : ℂ)^(k+1) * h) • z -
            ((-1 : ℂ)^k * (h - ((k+1 : ℕ) : ℂ) * h - (1+(d : ℂ)))) • z :=
        calc
          _ = A (k+1+1) + ((-1 : ℂ)^k * (h - ((k+1 : ℕ) : ℂ) * h - (1+(d : ℂ)))) • z -
            ((-1 : ℂ)^k * (h - ((k+1 : ℕ) : ℂ) * h - (1+(d : ℂ)))) • z := by abel
          _ = _ := by rw [hrec]
      rw [heq]
      calc
        _ = (0 : ℂ) • z - ((-1 : ℂ)^(k+1) * h) • z -
            ((-1 : ℂ)^k * (h - ((k+1 : ℕ) : ℂ) * h - (1+(d : ℂ)))) • z := by rw [zero_smul]
        _ = _ := ?_
      apply Subtype.ext
      simp only [Submodule.coe_sub, Submodule.coe_smul, ← sub_smul]
      congr 1
      push_cast
      simp only [pow_succ]
      ring
  have hg : sourceL i a (-(m : ℤ)) u ∈ oddGrade D i (d+(m : ℤ)) := by
    simpa only [sub_neg_eq_add] using sourceL_grade (-(m : ℤ)) d hd
  apply Subtype.ext
  rw [Submodule.coe_smul, topMode_homogeneous hI hg, topMode_homogeneous hI hd]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simpa [A, h, z, Nat.succ_eq_add_one] using factor k

private theorem sourceL_jet_weights (hn : a^2 * (D.G i i : ℂ) = 1) :
    let u := current i a
    let K := sourceL i a
    K 0 u = (1 : ℂ) • u ∧
    K 0 (K (-1) u) = (2 : ℂ) • K (-1) u ∧
    K 0 (K (-1) (K (-1) u)) = (3 : ℂ) • K (-1) (K (-1) u) := by
  let u := current i a
  let K := sourceL i a
  have jet₀ : u.val = a • Finsupp.single 0 (X (i,0)) := v_eq i a
  have coeL (m : ℤ) (t : oddCoordinate D i) : (K m t).val = L i a m t.val := rfl
  have jet₁ : (K (-1) u).val = a • Finsupp.single 0 (X (i,1)) := by
    rw [coeL, jet₀, map_smul, sourceL_neg_one_jet hn 0 (by decide), Nat.cast_zero, zero_add, one_smul]
  have jet₂ : (K (-1) (K (-1) u)).val = (2*a) • Finsupp.single 0 (X (i,2)) := by
    rw [coeL, jet₁, map_smul, sourceL_neg_one_jet hn 1 (by decide), smul_smul]
    norm_num [mul_comm]
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · change (K 0 u).val = ((1 : ℂ) • u).val
    rw [coeL, Submodule.coe_smul, jet₀, map_smul, sourceL_zero_jet hn 0 (by decide)]
    norm_num
  · change (K 0 (K (-1) u)).val = ((2 : ℂ) • K (-1) u).val
    rw [coeL, Submodule.coe_smul, jet₁, map_smul, sourceL_zero_jet hn 1 (by decide)]
    norm_num [smul_comm a (2 : ℂ)]
  · change (K 0 (K (-1) (K (-1) u))).val = ((3 : ℂ) • K (-1) (K (-1) u)).val
    rw [coeL, Submodule.coe_smul, jet₂, map_smul, sourceL_zero_jet hn 2 (by decide)]
    norm_num [smul_comm (2*a) (3 : ℂ)]

private theorem combine_abe_descendants {U X : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup X] [Module ℂ X]
    (T : U →ₗ[ℂ] X) (K : ℤ → Module.End ℂ U) (u : U) (h : ℂ)
    (h₁ : T (K (-1) u) = (-1 : ℂ) • T u)
    (h₂ : T (K (-1) (K (-1) u)) = (-2 : ℂ) • T (K (-1) u))
    (h₃ : T (K (-3) u) = (-2*h-1) • T u)
    (h₄ : T (K (-2) (K (-1) u)) = (h+2) • T (K (-1) u))
    (h₅ : T (K (-4) u) = (3*h+1) • T u)
    (h₆ : T (K (-3) (K (-1) u)) = (-2*h-2) • T (K (-1) u))
    (h₇ : T (K (-2) (K (-1) (K (-1) u))) = (h+3) • T (K (-1) (K (-1) u))) :
    T ((3 : ℂ) • u + (12 : ℂ) • K (-1) u + (12 : ℂ) • K (-1) (K (-1) u) -
      (8 : ℂ) • K (-3) u + (16 : ℂ) • K (-2) (K (-1) u) -
      (1 / 2 : ℂ) • K (-4) u + (1 / 4 : ℂ) • K (-3) (K (-1) u) +
      (3 / 2 : ℂ) • K (-2) (K (-1) (K (-1) u))) = (2*h) • T u := by
  simp only [map_add, map_sub, map_smul, h₁, h₂, h₃, h₄, h₅, h₆, h₇, smul_smul]
  simp only [← sub_smul, ← add_smul]
  congr 1
  ring

private theorem abe_6_3_descendants_top_val (jacobi : Borcherds (oddModes D i) B B I)
    (hI : Shifts I (oddGrade D i) G G) (w : G 0) :
    let T := fun b => (topMode I (oddGrade D i) G G b w).val.val
    T (abeDescendants i a) = (2 * localWeight e) • T (current i a) := by
  let embed : G 0 →ₗ[ℂ] ActualTensor D hu :=
    { toFun := fun v => v.val.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F := topMode I (oddGrade D i) G G
  let T : oddCoordinate D i →ₗ[ℂ] ActualTensor D hu :=
    { toFun := fun v => embed (F v w)
      map_add' := fun b c => by rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun c b => by
        rw [map_smul, LinearMap.smul_apply, map_smul]
        rfl }
  let u := current i a
  let K := sourceL i a
  let h := localWeight e
  have hd₀ : u ∈ oddGrade D i 0 := current_grade
  have hd₁ : K (-1) u ∈ oddGrade D i 1 := by
    simpa only [show (0 : ℤ) - (-1) = 1 by decide] using sourceL_grade (-1) 0 hd₀
  have hd₂ : K (-1) (K (-1) u) ∈ oddGrade D i 2 := by
    simpa only [show (1 : ℤ) - (-1) = 2 by decide] using sourceL_grade (-1) 1 hd₁
  have wts := sourceL_jet_weights (i := i) (a := a) hn
  dsimp only at wts
  have hw₀ : K 0 u = (1 + (0 : ℤ) : ℂ) • u := by
    rw [show (1 + (0 : ℤ) : ℂ) = 1 by norm_num]
    exact wts.1
  have hw₁ : K 0 (K (-1) u) = (1 + (1 : ℤ) : ℂ) • K (-1) u := by
    rw [show (1 + (1 : ℤ) : ℂ) = 2 by norm_num]
    exact wts.2.1
  have hw₂ : K 0 (K (-1) (K (-1) u)) = (1 + (2 : ℤ) : ℂ) • K (-1) (K (-1) u) := by
    rw [show (1 + (2 : ℤ) : ℂ) = 3 by norm_num]
    exact wts.2.2
  have eval (d : ℤ) {b : oddCoordinate D i} (hd : b ∈ oddGrade D i d)
      (hw : K 0 b = (1 + (d : ℂ)) • b) (m : ℕ) (hm : 0 < m) (c : ℂ)
      (hc : (-1 : ℂ)^(m-1) * (h - (m : ℂ) * h - (1 + (d : ℂ))) = c) :
      T (K (-(m : ℤ)) b) = c • T b := by
    have heval := descendant_top hn he jacobi hI w d hd hw m hm
    change topMode I (oddGrade D i) G G (K (-(m : ℤ)) b) w =
      ((-1 : ℂ)^(m-1) * (h - (m : ℂ) * h - (1 + (d : ℂ)))) •
        topMode I (oddGrade D i) G G b w at heval
    rw [hc] at heval
    have hc' := congrArg embed heval
    rw [map_smul] at hc'
    exact hc'
  have h₁ := eval 0 hd₀ hw₀ 1 (by decide) (-1) (by norm_num)
  have h₂ := eval 1 hd₁ hw₁ 1 (by decide) (-2) (by norm_num)
  have h₃ := eval 0 hd₀ hw₀ 3 (by decide) (-2*h-1) (by norm_num; ring)
  have h₄ := eval 1 hd₁ hw₁ 2 (by decide) (h+2) (by norm_num; ring)
  have h₅ := eval 0 hd₀ hw₀ 4 (by decide) (3*h+1) (by norm_num; ring)
  have h₆ := eval 1 hd₁ hw₁ 3 (by decide) (-2*h-2) (by norm_num; ring)
  have h₇ := eval 2 hd₂ hw₂ 2 (by decide) (h+3) (by norm_num; ring)
  change T (abeDescendants i a) = (2*h) • T u
  exact combine_abe_descendants (U := ↥(oddCoordinate D i)) (X := ActualTensor D hu) T K u h
    h₁ h₂ h₃ h₄ h₅ h₆ h₇

/-- The obstruction scalar on the degree-zero twisted summand, for either parity. -/
theorem diagonal_top_current (jacobi : Borcherds (oddModes D i) B B I)
    (hI : Shifts I (oddGrade D i) G G) (w : G 0) :
    let y := topMode I (oddGrade D i) G G (current i a) w
    (jEigenvalue e - 4 * localWeight e ^ 2 + localWeight e) • y = 0 ∧ y = 0 := by
  dsimp only
  let y := topMode I (oddGrade D i) G G (current i a) w
  have hM := sectorModes_shift (hu := hu) (g := g) (normalized hn) he
  have hN : IntertwinerZhuTop.Nonnegative (M := Sector D hu i a g e) G := sectorGrade_nonnegative he
  have h := DFunLike.congr_fun
    (eval_leftStar jacobi oddModes_shift hM hM hI hN hN (k := 4)
      (quadratic_grade (a := a)) (current_grade (a := a))) w
  rw [abe_6_3_coordinate hn, LinearMap.comp_apply] at h
  have heval := congrArg (fun t : G 0 => t.val.val) h
  have hq := topMode_homogeneous hM (d := 4) (quadratic_grade (a := a)) y
  change (topMode B (sourceGrade D i) G G (quadratic i a) y).val = B 3 (quadratic i a) y.val at hq
  have hward := abe_6_3_descendants_top_val hn he jacobi hI w
  change (topMode I (oddGrade D i) G G (abeDescendants i a) w).val.val =
    (2 * localWeight e) • y.val.val at hward
  have hh : (2 * localWeight e) • y.val.val = (B 3 (quadratic i a) y.val).val :=
    hward.symm.trans (heval.trans (congrArg Subtype.val hq))
  have h₆ := congrArg (fun t : Sector D hu i a g e => t.val) (abe_6_0_top hn he y)
  simp only [Submodule.coe_smul] at h₆
  rw [← hh, smul_smul] at h₆
  have hobs : (jEigenvalue e - 4 * localWeight e ^ 2 + localWeight e) • y = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    change (jEigenvalue e - 4 * localWeight e ^ 2 + localWeight e) • y.val.val = 0
    rw [show jEigenvalue e - 4 * localWeight e ^ 2 + localWeight e =
      9 * (2 * localWeight e) - (4 * localWeight e ^ 2 + 17 * localWeight e - jEigenvalue e) by ring]
    let z : ActualTensor D hu := y.val.val
    change (_ : ℂ) • z = 0
    refine (sub_smul _ _ z).trans ?_
    exact sub_eq_zero.mpr h₆
  have hne : jEigenvalue e - 4 * localWeight e ^ 2 + localWeight e ≠ 0 := by
    interval_cases e <;> norm_num [jEigenvalue, localWeight]
  exact ⟨hobs, (smul_eq_zero.mp hobs).resolve_left hne⟩

/-- The physical mode of index zero is the coefficient of `z⁻¹`.
The mixed Jacobi law uses the physical coset `1 + ℤ` through
`borcherds_iff_physical`. -/
theorem diagonal_current_coefficient
    {F : PhysicalCoefficients (oddCoordinate D i) (Sector D hu i a g e) (Sector D hu i a g e)}
    (jacobi : Borcherds (oddModes D i) B B (shiftedModes F 1))
    (covariance : PhysicalCovariance 1 (oddGrade D i) F) (w : G 0) :
    F 0 (current i a) w.val = 0 := by
  have hI : Shifts (V := ↥(oddCoordinate D i)) (X := Sector D hu i a g e) (Y := Sector D hu i a g e)
      (shiftedModes F 1) (oddGrade D i) G G := by
    simpa only [add_sub_cancel_right] using
      (physical_shifts (D := D) (hu := hu) (i := i) (a := a) (g := g) (e := e) (f := e)
        1 covariance)
  have h := congrArg Subtype.val (diagonal_top_current hn he jacobi hI w).2
  simpa [topMode_homogeneous hI current_grade, shiftedModes] using h

end Ward

private theorem current_ne_zero (hn : a^2 * (D.G i i : ℂ) = 1) :
    current i a ≠ 0 := by
  intro h
  have hv : v i a = 0 := congrArg Subtype.val h
  rw [v_eq, smul_eq_zero] at hv
  exact (Finsupp.single_ne_zero.mpr (X_ne_zero (i, (0 : ℕ)))) (hv.resolve_left (normalized_ne_zero hn))

/-- Any coordinate with nonzero Gram entry admits a normalization and a nonzero
twisted ground. Both literal highest lines are then nonzero. -/
theorem exists_normalized_realization (i : Fin D.rank) (hi : D.G i i ≠ 0)
    (hu : IsUnit D.G.det) :
    ∃ (a : ℂ) (g : ActualGround D hu), a^2 * (D.G i i : ℂ) = 1 ∧ g ≠ 0 ∧ current i a ≠ 0 ∧
      ∀ e < 2, sectorGrade D hu i a g e 0 ≠ ⊥ := by
  have hi' : (D.G i i : ℂ) ≠ 0 := by exact_mod_cast hi
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((D.G i i : ℂ)⁻¹) (n := 2) (by decide)
  have hn : a^2 * (D.G i i : ℂ) = 1 := by rw [ha, inv_mul_cancel₀ hi']
  let g : ActualGround D hu := fun _ => 1
  have hg : g ≠ 0 := by
    intro h
    have h' := congrFun h 0
    exact one_ne_zero h'
  exact ⟨a, g, hn, hg, current_ne_zero hn,
    fun _ he => sectorGrade_zero_ne_bot (normalized_ne_zero hn) hg he⟩

/-- The established rank-24 Leech Gram supplies a realization for every coordinate. -/
theorem exists_leech_realization (i : Fin ActualLeechHyperbolic.leechData.rank) :
    let D := ActualLeechHyperbolic.leechData
    let hu := ActualLeechHyperbolic.leech_spec.2.1
    ∃ (a : ℂ) (g : ActualGround D hu), a^2 * (D.G i i : ℂ) = 1 ∧ g ≠ 0 ∧ current i a ≠ 0 ∧
      ∀ e < 2, sectorGrade D hu i a g e 0 ≠ ⊥ := by
  dsimp only
  apply exists_normalized_realization
  have h : (0 : ℝ) < (ActualLeechHyperbolic.leechData.G i i : ℝ) :=
    ActualLeechHyperbolic.leech_spec.2.2.1.diag_pos (i := i)
  exact ne_of_gt (by exact_mod_cast h)

#print axioms oddCoordinate_closed
#print axioms oddGrade_internal
#print axioms abe_6_0_top
#print axioms descendant_top
#print axioms abe_6_3_descendants_top_val
#print axioms diagonal_top_current
#print axioms diagonal_current_coefficient
#print axioms exists_normalized_realization
#print axioms exists_leech_realization

end

end D5.S3.VertexAlgebra.ActualCoordinateDiagonalCurrent
