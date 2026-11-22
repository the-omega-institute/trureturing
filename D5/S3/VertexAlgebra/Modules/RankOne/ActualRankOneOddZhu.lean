/- GID: D5/S3/VertexAlgebra/Modules/RankOne/ActualRankOneOddZhu
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/RankOne/ActualRankOneOddZhu
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Zhu residue relations for the actual rank-one odd source. -/

import D5.S3.VertexAlgebra.Lattice.ActualZhuProduct
import D5.S3.VertexAlgebra.LatticeActualConformalState
import D5.S3.VertexAlgebra.Energy.LatticeCoefficientEnergy
import Batteries.Tactic.OpenPrivate

/-! Abe, *Fusion Rules for the Free Bosonic Orbifold Vertex Operator Algebra*,
arXiv:math/9907120, proof of the main theorem, Step 2, equation (6.3).
The calculation takes place on the original charge-zero lattice Fock sector. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.Lattice.ActualRankOneOddZhu

open LatticeGeneratingFieldLocality LatticeFiniteNegativeGeneration
open LatticeAllStateField LatticeAllStateReconstruction LatticeActualStateFieldCalculus
open LatticeActualConformalState LatticeSugawaraCurrents LatticePositiveEnergy
open FieldNormalProduct MvPolynomial
open scoped BigOperators VertexOperator
open private derivative_modes derivative_creation normal_right_identity from
  D5.S3.VertexAlgebra.LatticeAllStateField

noncomputable section

variable {D : LatticeData}

private abbrev x (i : Fin D.rank) (r : ℕ) : Oscillator D := X (i, r)
private abbrev e (p : Oscillator D) : Carrier D := Finsupp.single 0 p
private abbrev g (i : Fin D.rank) : ℂ := (D.G i i : ℂ)

/-- Integer modes of the normalized current in the original carrier. -/
def h (i : Fin D.rank) (s : ℂ) (m : ℤ) : Module.End ℂ (Carrier D) :=
  s • neutralMode D i m

/-- The embedded state (h(-1)1). -/
def v (i : Fin D.rank) (s : ℂ) : Carrier D := h i s (-1) (vacuum D)

/-- The embedded state (h(-3)h(-1)1). -/
def a31 (i : Fin D.rank) (s : ℂ) : Carrier D := h i s (-3) (v i s)

/-- The rank-one conformal state in the chosen normalized coordinate. -/
def omega1 (i : Fin D.rank) (s : ℂ) : Carrier D := (2 : ℂ)⁻¹ • h i s (-1) (v i s)

/-- The actual rank-one conformal mode (L(m)=ω_{m+1}). -/
def L (i : Fin D.rank) (s : ℂ) (m : ℤ) : Module.End ℂ (Carrier D) :=
  (Y D (omega1 i s))[[m + 1]]

private theorem current_negative (i : Fin D.rank) (m : ℤ) (hm : m < 0)
    (p : Oscillator D) :
    neutralMode D i m (e p) = e (x i (-m - 1).toNat * p) := by
  simp [neutralPolynomialMode, hm]

private theorem current_zero (i : Fin D.rank) (p : Oscillator D) :
    neutralMode D i 0 (e p) = 0 := by
  simp [neutralPolynomialMode, bilinear]

private theorem current_positive_X (i : Fin D.rank) (m : ℤ) (hm : 0 < m) (r : ℕ) :
    neutralMode D i m (e (x i r)) =
      if m = (r : ℤ) + 1 then ((m : ℂ) * g i) • e 1 else 0 := by
  classical
  have he : (m - 1).toNat = r ↔ m = (r : ℤ) + 1 := by omega
  rw [neutralMode_single, neutralPolynomialMode, ite_eq_right (not_lt.mpr hm.le),
    ite_eq_right (ne_of_gt hm)]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Derivation.coeFn_coe]
  by_cases hr : m = (r : ℤ) + 1
  · rw [ite_eq_left hr, he.mpr hr, ← Finsupp.smul_single]
    have hd (j : Fin D.rank) : pderiv (j, r) (x i r) = if i = j then 1 else 0 := by
      simp [pderiv_X, Pi.single_apply]
    simp only [hd, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finsupp.smul_single, smul_smul]
  · rw [ite_eq_right hr]
    have ht : (m - 1).toNat ≠ r := fun h => hr (he.mp h)
    have hd (j : Fin D.rank) : pderiv (j, (m - 1).toNat) (x i r) = 0 := by
      rw [pderiv_X, Pi.single_apply, ite_eq_right]
      exact fun h => ht (congrArg Prod.snd h).symm
    simp only [hd, smul_zero, Finset.sum_const_zero, Finsupp.single_zero]

private theorem current_positive_one (i : Fin D.rank) (m : ℤ) (hm : 0 < m) :
    neutralMode D i m (e 1) = 0 := by
  simp [neutralPolynomialMode, not_lt.mpr hm.le, hm.ne']

private theorem v_eq (i : Fin D.rank) (s : ℂ) : v i s = s • e (x i 0) := by
  rw [v, h, LinearMap.smul_apply, vacuum, current_negative i (-1) (by decide)]
  simp

private theorem two_currents_eq (i : Fin D.rank) (s : ℂ) (r : ℕ) :
    h i s (-(r : ℤ) - 1) (v i s) = s^2 • e (x i r * x i 0) := by
  rw [v_eq, h, LinearMap.smul_apply, map_smul, current_negative _ _ (by omega), smul_smul, pow_two]
  have he : -(-(r : ℤ) - 1) - 1 = (r : ℤ) := by omega
  rw [he, Int.toNat_natCast]

private abbrev jet (i : Fin D.rank) (b : ℕ) :=
  dividedDerivative b (neutralField D i)

private abbrev quadratic (i : Fin D.rank) (b : ℕ) :=
  (normalMinusOne (jet i b) (neutralField D i)).1

private theorem X_field (i : Fin D.rank) (b : ℕ) : Y D (e (x i b)) = jet i b := by
  change Y D (Finsupp.single 0 (monomial (Finsupp.single (i,b) 1) 1)) = _
  rw [stateField_monomial]
  simp only [occurrences, Finsupp.toMultiset_single, one_nsmul, Multiset.toList_singleton, wordField]
  rw [LatticeAllStateField.actual_zero, normal_right_identity]

private theorem quadratic_field (i : Fin D.rank) (b : ℕ) :
    Y D (e (x i b * x i 0)) = quadratic i b := by
  have hj := X_field i b
  have hm : mu D (e (x i b)) (-1) (e (x i 0)) = e (x i b * x i 0) := by
    rw [mu, hj]
    exact derivative_creation D (i,b) 0 (x i 0)
  rw [← hm, minus_one_product_field, hj]
  rw [show Y D (e (x i 0)) = neutralField D i from current_state_field D i]

private theorem a31_field (i : Fin D.rank) (s : ℂ) :
    Y D (a31 i s) = s^2 • quadratic i 2 := by
  rw [show a31 i s = s^2 • e (x i 2 * x i 0) from two_currents_eq i s 2,
    map_smul, quadratic_field]

private theorem omega1_field (i : Fin D.rank) (s : ℂ) :
    Y D (omega1 i s) = ((2 : ℂ)⁻¹ * s^2) • quadratic i 0 := by
  rw [omega1, show h i s (-1) (v i s) = s^2 • e (x i 0 * x i 0) from
    two_currents_eq i s 0, map_smul, map_smul, quadratic_field, smul_smul]

private theorem x_grade (i : Fin D.rank) (r : ℕ) : e (x i r) ∈ grade D ((r : ℤ) + 1) := by
  have he : energy D (0, Finsupp.single (i,r) 1) = (r : ℤ) + 1 := by
    simp [energy, chargeEnergy_zero, oscillatorEnergy, Finsupp.weight_single]
  rw [← he, grade_eq_span]
  exact Submodule.subset_span ⟨_, rfl, carrierBasis_apply D _⟩

private theorem a31_grade (i : Fin D.rank) (s : ℂ) : a31 i s ∈ grade D 4 := by
  have hy := X_field i 2
  have hm := LatticeCoefficientEnergy.actual_mode_grade D 3 1 (-1)
    (e (x i 2)) (e (x i 0)) (x_grade i 2) (x_grade i 0)
  rw [hy, derivative_creation D (i,2)] at hm
  rw [show a31 i s = s^2 • e (x i 2 * x i 0) from two_currents_eq i s 2]
  exact (grade D 4).smul_mem _ hm

private theorem current_X_vanish (i : Fin D.rank) (r : ℕ) (m : ℤ)
    (hm : (r : ℤ) + 1 < m) : neutralMode D i m (e (x i r)) = 0 := by
  rw [current_positive_X i m (by omega), ite_eq_right (by omega)]

/- An upper bound of 3 on the input's positive mode support cuts off
the two normal-product sums at offsets 8 and 6. -/
private theorem quadratic_coeff_finite (i : Fin D.rank) (b : ℕ) (p : Oscillator D) (k : ℤ)
    (hb : b ≤ 2) (hp : ∀ m : ℤ, 3 < m → neutralMode D i m (e p) = 0)
    (hk : -4 ≤ k) :
    ((quadratic i b)[[k]]) (e p) =
      (∑ t ∈ Finset.range 8,
        ((jet i b)[[-(t : ℤ) - 1]]) (neutralMode D i (k + t) (e p))) +
      (∑ t ∈ Finset.range 6,
        neutralMode D i (k - t - 1) (((jet i b)[[(t : ℤ)]]) (e p))) := by
  rw [(normalMinusOne (jet i b) (neutralField D i)).2]
  simp_rw [neutralField_ncoeff]
  congr 1
  · apply finsum_eq_sum_of_support_subset
    intro t ht
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! hn
    exact ht (by dsimp only; rw [hp (k + t) (by omega), map_zero])
  · apply finsum_eq_sum_of_support_subset
    intro t ht
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! hn
    exact ht (by dsimp only; rw [derivative_modes D (i,b), LinearMap.smul_apply,
      hp ((t : ℤ) - b) (by omega), smul_zero, map_zero])

/- These are the normal-product evaluations used by the two sides.
The arithmetic reduces the signed integer binomials of the actual jets. -/
private theorem jet_coeff (i : Fin D.rank) (b : ℕ) (m : ℤ) :
    (jet i b)[[m]] =
      ((Ring.choose (-m - 1 + b) b : ℤ) : ℂ) • neutralMode D i (m - b) :=
  derivative_modes D (i,b) m

private theorem choose_two_int (n : ℤ) : Ring.choose n 2 = n * (n - 1) / 2 := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose n 2
  have he : n * (n - 1) = 2 * Ring.choose n 2 := by
    simpa [descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one,
      nsmul_eq_mul, mul_comm] using h
  omega

private theorem a31_coefficients (i : Fin D.rank) :
    ((quadratic i 2)[[-1]]) (e (x i 0)) =
        e (x i 2 * x i 0 ^ 2) + (9 * g i) • e (x i 4) ∧
    ((quadratic i 2)[[0]]) (e (x i 0)) = (6 * g i) • e (x i 3) ∧
    ((quadratic i 2)[[1]]) (e (x i 0)) = (4 * g i) • e (x i 2) ∧
    ((quadratic i 2)[[2]]) (e (x i 0)) = (3 * g i) • e (x i 1) ∧
    ((quadratic i 2)[[3]]) (e (x i 0)) = (3 * g i) • e (x i 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [quadratic_coeff_finite i 2 _ _ (by decide)
      (fun m hm => current_X_vanish i 0 m (by omega)) (by decide)] <;>
    norm_num [-neutralMode_single, -Finsupp.smul_single, Finset.sum_range_succ, jet_coeff, choose_two_int,
      current_positive_X, current_negative, current_zero, current_positive_one, smul_smul] <;>
    (try simp only [pow_two, mul_assoc, mul_comm]) <;> try module

private theorem omega1_coefficients (i : Fin D.rank) :
    ((quadratic i 0)[[0]]) (e (x i 0)) = (2 * g i) • e (x i 1) ∧
    ((quadratic i 0)[[0]]) (e (x i 1)) = (4 * g i) • e (x i 2) ∧
    ((quadratic i 0)[[-2]]) (e (x i 0)) =
        (2 : ℂ) • e (x i 1 * x i 0 ^ 2) + (2 * g i) • e (x i 3) ∧
    ((quadratic i 0)[[-1]]) (e (x i 1)) =
        e (x i 0 ^ 2 * x i 1) + (4 * g i) • e (x i 3) ∧
    ((quadratic i 0)[[-3]]) (e (x i 0)) =
        (2 : ℂ) • e (x i 2 * x i 0 ^ 2) + e (x i 1 ^ 2 * x i 0) +
          (2 * g i) • e (x i 4) ∧
    ((quadratic i 0)[[-2]]) (e (x i 1)) =
        (2 : ℂ) • e (x i 1 ^ 2 * x i 0) + (4 * g i) • e (x i 4) ∧
    ((quadratic i 0)[[-1]]) (e (x i 2)) =
        e (x i 2 * x i 0 ^ 2) + (6 * g i) • e (x i 4) := by
  have bound (r : ℕ) (hr : r ≤ 2) (m : ℤ) (hm : 3 < m) :
      neutralMode D i m (e (x i r)) = 0 := current_X_vanish i r m (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [quadratic_coeff_finite i 0 _ _ (by decide) (bound _ (by decide)) (by decide)] <;>
    norm_num [-neutralMode_single, -Finsupp.smul_single, Finset.sum_range_succ, jet_coeff, Ring.choose_zero_right,
      current_positive_X, current_negative, current_zero, current_positive_one, smul_smul] <;>
    (try simp only [pow_two, mul_assoc, mul_left_comm, mul_comm]) <;> try module

private theorem actual_mode_a31 (i : Fin D.rank) (s : ℂ) (k : ℤ) :
    mu D (a31 i s) k (v i s) = (s^2 * s) • ((quadratic i 2)[[k]]) (e (x i 0)) := by
  rw [mu, a31_field, v_eq]
  simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, smul_smul, mul_comm s (s^2)]

private theorem L_on_X (i : Fin D.rank) (s : ℂ) (m : ℤ) (r : ℕ) :
    L i s m (e (x i r)) =
      ((2 : ℂ)⁻¹ * s^2) • ((quadratic i 0)[[m + 1]]) (e (x i r)) := by
  rw [L, omega1_field]
  simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply]

private theorem scale_a31 (i : Fin D.rank) (s : ℂ) (hs : s^2 * g i = 1) (c : ℂ) :
    (s^2 * s) * (c * g i) = c * s := by
  linear_combination (c * s) * hs

private theorem scale_L (i : Fin D.rank) (s : ℂ) (hs : s^2 * g i = 1) (c : ℂ) :
    ((2 : ℂ)⁻¹ * s^2) * (c * g i) = c / 2 := by
  linear_combination (c / 2) * hs

/-- The actual Zhu product in the oscillator basis. -/
theorem star_oscillators (i : Fin D.rank) (s : ℂ) (hs : s^2 * (D.G i i : ℂ) = 1) :
    ActualZhuProduct.star D (a31 i s) (v i s) =
      (s^2 * s) • e (x i 2 * x i 0 ^ 2) + (9 * s) • e (x i 4) +
        (24 * s) • e (x i 3) + (24 * s) • e (x i 2) +
        (12 * s) • e (x i 1) + (3 * s) • e (x i 0) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := a31_coefficients i
  rw [ActualZhuProduct.star_homogeneous D 4 _ _ (a31_grade i s)]
  norm_num [Finset.sum_range_succ, Nat.choose]
  simp [-Finsupp.smul_single, actual_mode_a31, h₁, h₂, h₃, h₄, h₅,
    smul_add, smul_smul, scale_a31 i s hs]
  rw [show (4 : ℂ) * (6 * s) = 24 * s by ring,
    show (6 : ℂ) * (4 * s) = 24 * s by ring,
    show (4 : ℂ) * (3 * s) = 12 * s by ring]
  simp only [Finsupp.smul_single]

/-- Abe's equation (6.3), an equality in the original lattice state carrier. -/
theorem abe_6_3 (i : Fin D.rank) (s : ℂ) (hs : s^2 * (D.G i i : ℂ) = 1) :
    ActualZhuProduct.star D (a31 i s) (v i s) =
      (3 : ℂ) • v i s + (12 : ℂ) • L i s (-1) (v i s) +
      (12 : ℂ) • L i s (-1) (L i s (-1) (v i s)) -
      (8 : ℂ) • L i s (-3) (v i s) + (16 : ℂ) • L i s (-2) (L i s (-1) (v i s)) -
      (1 / 2 : ℂ) • L i s (-4) (v i s) +
      (1 / 4 : ℂ) • L i s (-3) (L i s (-1) (v i s)) +
      (3 / 2 : ℂ) • L i s (-2) (L i s (-1) (L i s (-1) (v i s))) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := omega1_coefficients i
  rw [star_oscillators i s hs, v_eq]
  simp only [map_smul, L_on_X, show (-1 : ℤ) + 1 = 0 by decide,
    show (-2 : ℤ) + 1 = -1 by decide, show (-3 : ℤ) + 1 = -2 by decide,
    show (-4 : ℤ) + 1 = -3 by decide, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    smul_add, smul_smul, scale_L i s hs]
  simp only [pow_two, mul_assoc, mul_comm, mul_left_comm]
  module

#print axioms star_oscillators
#print axioms abe_6_3

open LatticeSugawaraConformal

private theorem omega1_eq (i : Fin D.rank) (s : ℂ) :
    omega1 i s = ((2 : ℂ)⁻¹ * s^2) • e (x i 0 * x i 0) := by
  rw [omega1, show h i s (-1) (v i s) = s^2 • e (x i 0 * x i 0) from
    two_currents_eq i s 0, smul_smul]

/-- Abe's weight-four state for the chosen unit current. -/
def J (i : Fin D.rank) (s : ℂ) : Carrier D :=
  s^4 • e (x i 0 ^ 4) - (2 * s^2) • e (x i 2 * x i 0) +
    (3 / 2 * s^2) • e (x i 1 * x i 1)

private theorem current_positive_square (i : Fin D.rank) (m : ℤ) (hm : 0 < m) :
    neutralMode D i m (e (x i 0 * x i 0)) =
      if m = 1 then (2 * g i) • e (x i 0) else 0 := by
  have hc := congrArg (fun f : Module.End ℂ (Carrier D) => f (e (x i 0)))
    (neutralMode_heisenberg D i i m (-1))
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply] at hc
  rw [current_negative i (-1) (by decide), current_positive_X i m hm 0] at hc
  norm_num only [Nat.cast_zero, zero_add, Int.reduceNeg, Int.reduceSub, Int.toNat_zero] at hc
  by_cases h : m = 1
  · subst m
    simp only [ite_true, map_smul, Int.cast_one, one_mul] at hc ⊢
    have hneg : neutralMode D i (-1) (e (1 : Oscillator D)) = e (x i 0) := by
      rw [current_negative i (-1) (by decide)]
      simp
    rw [hneg] at hc
    simp only [show (1 : ℤ) + (-1) = 0 by decide, ite_true] at hc
    rw [sub_eq_iff_eq_add.mp hc, ← add_smul, ← two_mul]
  · have hneq : m + (-1) ≠ 0 := by omega
    simpa only [ite_eq_right h, ite_eq_right hneq, map_zero, zero_smul, sub_zero] using hc

private theorem omega_square_coefficients (i : Fin D.rank) :
    ((quadratic i 0)[[-1]]) (e (x i 0 * x i 0)) =
      e (x i 0 ^ 4) + (4 * g i) • e (x i 2 * x i 0) ∧
    ((quadratic i 0)[[0]]) (e (x i 0 * x i 0)) =
      (4 * g i) • e (x i 1 * x i 0) ∧
    ((quadratic i 0)[[1]]) (e (x i 0 * x i 0)) =
      (4 * g i) • e (x i 0 * x i 0) := by
  have hb (m : ℤ) (hm : 3 < m) :
      neutralMode D i m (e (x i 0 * x i 0)) = 0 := by
    rw [current_positive_square i m (by omega), ite_eq_right (by omega)]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [quadratic_coeff_finite i 0 _ _ (by decide) hb (by decide)] <;>
    norm_num [-neutralMode_single, -Finsupp.smul_single, Finset.sum_range_succ, jet_coeff,
      Ring.choose_zero_right, current_positive_square, current_negative, current_zero, smul_smul] <;>
    (try simp only [pow_succ, pow_zero, one_mul, mul_comm]) <;>
    try module

private theorem deriv_x (i : Fin D.rank) (r : ℕ) :
    oscillatorDerivation D (x i r) = (r + 1 : ℂ) • x i (r+1) := by
  simp [oscillatorDerivation, MvPolynomial.mkDerivation_X]

private theorem translation_e (p : Oscillator D) :
    translation D (e p) = e (oscillatorDerivation D p) := by
  simp [chargePolynomial]

private theorem translation_omega1 (i : Fin D.rank) (s : ℂ) :
    translation D (omega1 i s) = s^2 • e (x i 1 * x i 0) := by
  rw [omega1_eq, map_smul, translation_e, Derivation.leibniz, deriv_x]
  norm_num [-Finsupp.smul_single, add_smul, ← Finsupp.single_add, mul_comm (x i 0) (x i 1)]
  rw [← two_smul ℂ]
  have he : e ((2 : ℂ) • (x i 1 * x i 0)) = (2 : ℂ) • e (x i 1 * x i 0) :=
    (Finsupp.smul_single _ _ _).symm
  rw [he, smul_smul]
  congr 1
  ring

private theorem translation_translation_omega1 (i : Fin D.rank) (s : ℂ) :
    translation D (translation D (omega1 i s)) =
      (2 * s^2) • e (x i 2 * x i 0) + s^2 • e (x i 1 * x i 1) := by
  rw [translation_omega1, map_smul, translation_e, Derivation.leibniz]
  norm_num [-Finsupp.smul_single, deriv_x, smul_mul_assoc, mul_comm (x i 0) (x i 2)]
  simp only [← Finsupp.smul_single, smul_smul]
  module

private theorem omega1_grade (i : Fin D.rank) (s : ℂ) : omega1 i s ∈ grade D 2 := by
  have he : e (x i 0) ∈ grade D 1 := x_grade i 0
  have hm := LatticeCoefficientEnergy.actual_mode_grade D 1 1 (-1)
    (e (x i 0)) (e (x i 0)) he he
  change mu D (currentState D i) (-1) (currentState D i) ∈ grade D 2 at hm
  rw [current_minus_one_current] at hm
  rw [omega1_eq]
  exact (grade D 2).smul_mem _ hm

private theorem circle_vacuum_two (w : Carrier D) :
    NormFourZhuFinite.circle D 2 w (vacuum D) = translation D w + (2 : ℂ) • w := by
  unfold NormFourZhuFinite.circle
  norm_num [Finset.sum_range_succ, Nat.choose, mu, stateField_creation,
    stateField_creativity D w 0 (by decide), ← LatticeActualVertexAlgebra.translation_as_mode]

private theorem circle_vacuum_three (w : Carrier D) :
    NormFourZhuFinite.circle D 3 w (vacuum D) = translation D w + (3 : ℂ) • w := by
  unfold NormFourZhuFinite.circle
  norm_num [Finset.sum_range_succ, Nat.choose, mu, stateField_creation,
    stateField_creativity D w 0 (by decide), stateField_creativity D w 1 (by decide),
    ← LatticeActualVertexAlgebra.translation_as_mode]

private theorem omega1_star_omega1 (i : Fin D.rank) (s : ℂ) (hs : s^2 * g i = 1) :
    ActualZhuProduct.star D (omega1 i s) (omega1 i s) =
      (((2 : ℂ)⁻¹ * s^2)^2) • e (x i 0 ^ 4) + s^2 • e (x i 2 * x i 0) +
        (2 * s^2) • e (x i 1 * x i 0) + (2 : ℂ) • omega1 i s := by
  obtain ⟨ha, hb, hc⟩ := omega_square_coefficients i
  have hmode (k : ℤ) : mu D (omega1 i s) k (omega1 i s) =
      (((2 : ℂ)⁻¹ * s^2)^2) • ((quadratic i 0)[[k]]) (e (x i 0 * x i 0)) := by
    rw [mu, omega1_field]
    conv_lhs => arg 2; rw [omega1_eq]
    simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, smul_smul, pow_two]
  have hz : (((2 : ℂ)⁻¹ * s^2)^2) * (4 * g i) = s^2 := by
    linear_combination s^2 * hs
  rw [ActualZhuProduct.star_homogeneous D 2 _ _ (omega1_grade i s)]
  norm_num [Finset.sum_range_succ, Nat.choose]
  simp only [hmode, ha, hb, hc, smul_add, smul_smul, hz]
  rw [omega1_eq, smul_smul, show (2 : ℂ) * (2⁻¹ * s^2) = s^2 by ring]
  simp only [Finsupp.smul_single, one_div, mul_comm (2 : ℂ) (s^2)]

/-- A state-level circle certificate for Abe's equation (6.0). Both circles
have left inputs in the even rank-one Heisenberg sector and right input the vacuum. -/
theorem abe_6_0_circles (i : Fin D.rank) (s : ℂ) (hs : s^2 * (D.G i i : ℂ) = 1) :
    J i s - (4 : ℂ) • ActualZhuProduct.star D (omega1 i s) (omega1 i s) -
      (17 : ℂ) • omega1 i s + (9 : ℂ) • a31 i s =
      (3 / 2 : ℂ) • NormFourZhuFinite.circle D 3 (translation D (omega1 i s)) (vacuum D) -
        (25 / 2 : ℂ) • NormFourZhuFinite.circle D 2 (omega1 i s) (vacuum D) := by
  rw [circle_vacuum_three, circle_vacuum_two, omega1_star_omega1 i s hs,
    translation_translation_omega1, translation_omega1, omega1_eq]
  rw [show a31 i s = s^2 • e (x i 2 * x i 0) from two_currents_eq i s 2]
  unfold J
  module

/-- The same representative belongs to the original carrier's Zhu O-space. -/
theorem abe_6_0_mem_zhuO (i : Fin D.rank) (s : ℂ) (hs : s^2 * (D.G i i : ℂ) = 1) :
    J i s - (4 : ℂ) • ActualZhuProduct.star D (omega1 i s) (omega1 i s) -
      (17 : ℂ) • omega1 i s + (9 : ℂ) • a31 i s ∈ ActualZhuFinite.zhuO D := by
  have hw := omega1_grade i s
  have hv : vacuum D ∈ grade D 0 := by
    have he : energy D ((0 : Charge D), (0 : Exponent D)) = 0 := by
      simp [energy, chargeEnergy_zero, oscillatorEnergy]
    rw [← he, grade_eq_span]
    exact Submodule.subset_span ⟨_, rfl, by simp [vacuum]⟩
  have htw : translation D (omega1 i s) ∈ grade D 3 := by
    rw [LatticeActualVertexAlgebra.translation_as_mode]
    exact LatticeCoefficientEnergy.actual_mode_grade D 2 0 (-2) _ _ hw hv
  rw [abe_6_0_circles i s hs]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨3, translation D (omega1 i s), vacuum D, htw, rfl⟩)) (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨2, omega1 i s, vacuum D, hw, rfl⟩))

#print axioms abe_6_0_circles
#print axioms abe_6_0_mem_zhuO

end
end D5.S3.VertexAlgebra.Lattice.ActualRankOneOddZhu
