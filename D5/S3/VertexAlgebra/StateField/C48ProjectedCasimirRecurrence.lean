/- GID: D5/S3/VertexAlgebra/StateField/C48ProjectedCasimirRecurrence
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48ProjectedCasimirRecurrence
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Projected Borcherds recurrence for the physical weight-twelve Casimir. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirTrace

/-! The finite Casimir calculation for a weight-three insertion and a
weight-nine readout. The lower vacuum contributions enter through two
projected vanishing hypotheses. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48ProjectedCasimirRecurrence

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V P W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
  [AddCommGroup W] [Module ℂ W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : BilinForm ℂ P}
variable (F : StateFieldVertexAlgebra V)

local notation "μ" => modesOfStateField F.stateField

/-- The physical weight-`n` Casimir of weight-`h` states has mode `2*h-1-n`. -/
def physicalCasimir (h n : ℤ) (iP : P →ₗ[ℂ] V) (b : Module.Basis ι ℂ P)
    (hs : s.Nondegenerate) : V :=
  C48CasimirTrace.casimir F (n + 6 - 2 * h) iP b hs

/-- The projected finite mode-product contraction for a weight-three insertion. -/
def contraction (h : ℤ) (iP : P →ₗ[ℂ] V) (b : Module.Basis ι ℂ P)
    (hs : s.Nondegenerate) (π₉ : V →ₗ[ℂ] W) (a : V) (j : ℕ) : W :=
  π₉ (∑ i, μ (2 * h - 8 - j) (μ j a (iP (b i))) (iP (s.dualBasis hs b i)))

private theorem mode_commutator (m : ℕ) (n : ℤ) (a u v : V) :
    μ m a (μ n u v) - μ n u (μ m a v) =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) • μ (m + n - j) (μ j a u) v := by
  have raw := (F.borcherds a u v m n 0).2.2.2
  change (∑ᶠ j : ℕ, integerBinomial m j • μ (m + n - j) (μ (0 + j) a u) v) =
    ∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * integerBinomial 0 j) •
      (μ (m + 0 - j) a (μ (n + j) u v) -
        epsilon 0 • μ (n + 0 - j) u (μ (m + j) a v)) at raw
  rw [GradeThreeTraceReduction.Grading.finsum_range (n := m + 1) (fun j hj => ?_)] at raw
  swap
  · have hj' : m < j := by omega
    simp [integerBinomial, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hj']
  rw [finsum_eq_single _ 0] at raw
  swap
  · intro j hj
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj)]
  simpa [integerBinomial, Ring.choose_natCast, epsilon] using raw.symm

private theorem projected_skew (π₉ : V →ₗ[ℂ] W) (killTranslation : ∀ x, π₉ (F.translation x) = 0)
    (n : ℤ) (u v : V) :
    π₉ (μ n u v) = (-1 : ℂ) ^ (n + 1) • π₉ (μ n v u) := by
  let term (j : ℕ) : V :=
    (((-1 : ℂ) ^ (n + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
      (F.translation ^ j) (μ (n + j) v u)
  obtain ⟨finite, skew⟩ := (SkewSymmetry.skew_symmetry F u v).1 n
  change Function.HasFiniteSupport term at finite
  change μ n u v = ∑ᶠ j, term j at skew
  rw [skew, map_finsum π₉ finite, finsum_eq_single _ 0]
  · simp [term, Module.End.one_apply]
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp only [term, pow_succ', Module.End.mul_apply, map_smul, killTranslation, smul_zero]

-- Expand the dual vectors in the original basis and transpose the two finite sums.
private theorem sum_dual_swap (L : P →ₗ[ℂ] P →ₗ[ℂ] V)
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (symm : s.IsSymm) :
    (∑ i, L (s.dualBasis hs b i) (b i)) = ∑ i, L (b i) (s.dualBasis hs b i) := by
  let d := s.dualBasis hs b
  change (∑ i, L (d i) (b i)) = ∑ i, L (b i) (d i)
  have repr (i j : ι) : b.repr (d i) j = s (d i) (d j) := by
    rw [← BilinForm.dualBasis_dualBasis hs symm b, BilinForm.dualBasis_repr_apply]
  have left (i : ι) : L (d i) (b i) = ∑ j, b.repr (d i) j • L (b j) (b i) := by
    conv_lhs => rw [← b.sum_repr (d i)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have right (i : ι) : L (b i) (d i) = ∑ j, b.repr (d i) j • L (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr (d i)]
    simp only [map_sum, map_smul]
  simp_rw [left, right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [repr, repr, symm.eq (d j)]

private theorem projected_casimir_odd (h : ℤ) (iP : P →ₗ[ℂ] V) (b : Module.Basis ι ℂ P)
    (hs : s.Nondegenerate) (symm : s.IsSymm) (π₉ : V →ₗ[ℂ] W)
    (killTranslation : ∀ x, π₉ (F.translation x) = 0) (a : V) (m : ℕ) (hm : Odd m) :
    π₉ (μ m a (physicalCasimir F h (m + 7) iP b hs)) =
      (∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) • contraction F h iP b hs π₉ a j) +
        contraction F h iP b hs π₉ a m := by
  let d := s.dualBasis hs b
  let n : ℤ := 2 * h - 8 - m
  have index : 5 - ((m : ℤ) + 7 + 6 - 2 * h) = n := by dsimp [n]; omega
  have sign : Even (n + 1) := by
    obtain ⟨k, hk⟩ := hm
    refine ⟨h - 4 - k, ?_⟩
    dsimp [n]
    omega
  have swap :
      (∑ i, μ n (iP (b i)) (μ m a (iP (d i)))) =
        ∑ i, μ n (iP (d i)) (μ m a (iP (b i))) := by
    let L := ((μ n).compl₂ ((μ m a).comp iP)).comp iP
    exact (sum_dual_swap L b hs symm).symm
  simp only [physicalCasimir, C48CasimirTrace.casimir, index, map_sum]
  change (∑ i, π₉ (μ m a (μ n (iP (b i)) (iP (d i))))) = _
  calc
    _ = (∑ i, ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) • π₉ (μ (2 * h - 8 - j) (μ j a (iP (b i))) (iP (d i)))) +
        π₉ (∑ i, μ n (iP (b i)) (μ m a (iP (d i)))) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have comm := sub_eq_iff_eq_add.mp (mode_commutator F m n a (iP (b i)) (iP (d i)))
      rw [comm, map_add, map_sum]
      simp only [map_smul, show (m : ℤ) + n = 2 * h - 8 by dsimp [n]; omega]
    _ = _ := by
      rw [swap, map_sum, Finset.sum_comm]
      simp only [contraction, map_sum, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [sign.neg_one_zpow, one_smul] using
        projected_skew F π₉ killTranslation n (iP (d i)) (μ m a (iP (b i)))

/-- The weight-eight and weight-ten projections give two lower relations.
Eliminating them leaves exactly four mode products for the weight-twelve
Casimir. With a weight-three insertion and weight-`h` inputs, all readouts
are in weight nine before projection. -/
theorem projected_casimir_recurrence (h : ℤ) (iP : P →ₗ[ℂ] V) (b : Module.Basis ι ℂ P)
    (hs : s.Nondegenerate) (symm : s.IsSymm) (π₉ : V →ₗ[ℂ] W)
    (killTranslation : ∀ x, π₉ (F.translation x) = 0) (a : V)
    (lowerEight : π₉ (μ 1 a (physicalCasimir F h 8 iP b hs)) = 0)
    (lowerTen : π₉ (μ 3 a (physicalCasimir F h 10 iP b hs)) = 0) :
    let J := contraction F h iP b hs π₉ a
    J 0 + (2 : ℂ) • J 1 = 0 ∧
      J 1 + (3 : ℂ) • J 2 + (2 : ℂ) • J 3 = 0 ∧
        π₉ (μ 5 a (physicalCasimir F h 12 iP b hs)) =
          J 2 + (4 : ℂ) • J 3 + (5 : ℂ) • J 4 + (2 : ℂ) • J 5 := by
  dsimp only
  have recurrence := projected_casimir_odd F h iP b hs symm π₉ killTranslation a
  have one := recurrence 1 (by decide)
  have three := recurrence 3 (by decide)
  have five := recurrence 5 (by decide)
  norm_num [Finset.sum_range_succ, Nat.choose] at one three five
  rw [lowerEight] at one
  rw [lowerTen] at three
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (norm := module) -one
  · linear_combination (norm := module) one - three
  · linear_combination (norm := module) five - (3 : ℂ) • three + (2 : ℂ) • one

/- The physical weight-five readouts are kept as hypotheses.  The two odd
   recurrences then determine the second and third projected contractions,
   after the higher contractions vanish. -/
theorem projected_weight_five_contraction
    (iP : P →ₗ[ℂ] V) (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (symm : s.IsSymm) (π₉ : V →ₗ[ℂ] W)
    (killTranslation : ∀ x, π₉ (F.translation x) = 0) (a : V) (f : W)
    (lowerEight : π₉ (μ 1 a (physicalCasimir F 5 8 iP b hs)) = 0)
    (lowerTen : π₉ (μ 3 a (physicalCasimir F 5 10 iP b hs)) = 0)
    (weightFiveReadout :
      π₉ (μ 5 a (physicalCasimir F 5 12 iP b hs)) =
        - (123563 / 150 : ℂ) • f)
    (weightSevenReadout :
      π₉ (μ 7 a (physicalCasimir F 5 14 iP b hs)) =
        - (255013 / 50 : ℂ) • f)
    (jFourReadout : contraction F 5 iP b hs π₉ a 4 =
      - (489 / 50 : ℂ) • f)
    (jFiveVanishing : contraction F 5 iP b hs π₉ a 5 = 0)
    (jSixVanishing : contraction F 5 iP b hs π₉ a 6 = 0)
    (jSevenVanishing : contraction F 5 iP b hs π₉ a 7 = 0) :
    contraction F 5 iP b hs π₉ a 2 = - (25462 / 75 : ℂ) • f ∧
      contraction F 5 iP b hs π₉ a 3 = - (2721 / 25 : ℂ) • f ∧
        - contraction F 5 iP b hs π₉ a 2 +
            (4 / 9 : ℂ) • contraction F 5 iP b hs π₉ a 4 =
          (25136 / 75 : ℂ) • f := by
  let J := contraction F 5 iP b hs π₉ a
  change J 2 = - (25462 / 75 : ℂ) • f ∧
    J 3 = - (2721 / 25 : ℂ) • f ∧
      -J 2 + (4 / 9 : ℂ) • J 4 = (25136 / 75 : ℂ) • f
  have lower := projected_casimir_recurrence F 5 iP b hs symm π₉ killTranslation a
    lowerEight lowerTen
  dsimp only at lower
  rcases lower with ⟨h01, h123, h5⟩
  change J 0 + (2 : ℂ) • J 1 = 0 at h01
  change J 1 + (3 : ℂ) • J 2 + (2 : ℂ) • J 3 = 0 at h123
  change π₉ (μ 5 a (physicalCasimir F 5 12 iP b hs)) =
    J 2 + (4 : ℂ) • J 3 + (5 : ℂ) • J 4 + (2 : ℂ) • J 5 at h5
  change J 4 = - (489 / 50 : ℂ) • f at jFourReadout
  change J 5 = 0 at jFiveVanishing
  change J 6 = 0 at jSixVanishing
  change J 7 = 0 at jSevenVanishing
  simp only [weightFiveReadout, jFiveVanishing, smul_zero, add_zero] at h5
  have h7 := projected_casimir_odd F 5 iP b hs symm π₉ killTranslation a 7 (by decide)
  norm_num [Finset.sum_range_succ, Nat.choose] at h7
  change π₉ (μ 7 a (physicalCasimir F 5 14 iP b hs)) =
    J 0 + (7 : ℂ) • J 1 + (21 : ℂ) • J 2 + (35 : ℂ) • J 3 +
      (35 : ℂ) • J 4 + (21 : ℂ) • J 5 + (7 : ℂ) • J 6 +
        J 7 + J 7 at h7
  simp only [weightSevenReadout, jFiveVanishing, jSixVanishing, jSevenVanishing,
    smul_zero, add_zero] at h7
  have h7' :
      (-(255013 / 50 : ℂ) : ℂ) • f =
        (6 : ℂ) • J 2 + (25 : ℂ) • J 3 + (35 : ℂ) • J 4 := by
    linear_combination (norm := module) h7 + h01 + (5 : ℂ) • h123
  have h3 : J 3 = - (2721 / 25 : ℂ) • f := by
    linear_combination (norm := module) -h7' + (6 : ℂ) • h5 -
      (5 : ℂ) • jFourReadout
  have h2 : J 2 = - (25462 / 75 : ℂ) • f := by
    linear_combination (norm := module) -h5 - (4 : ℂ) • h3 -
      (5 : ℂ) • jFourReadout
  refine ⟨h2, h3, ?_⟩
  linear_combination (norm := module) -h2 + (4 / 9 : ℂ) • jFourReadout

#print axioms projected_casimir_recurrence
#print axioms projected_weight_five_contraction

end

end D5.S3.VertexAlgebra.StateField.C48ProjectedCasimirRecurrence
