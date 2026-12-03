/- GID: D5/S3/VertexAlgebra/StateField/C48MixedWeightTwelveTrace
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48MixedWeightTwelveTrace
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: The ordinary mixed weight-twelve zero-mode trace vanishes under lower-grade and Ward hypotheses. -/

import D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48MixedWeightTwelveTrace

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open scoped BigOperators

open private finite_borcherds_commutator modeBlock_apply from
  D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {F : StateFieldVertexAlgebra V}
  {G : Grading F} {a x : V}

local notation "μ" => modesOfStateField F.stateField
local notation "tr[" n "]" => LinearMap.trace ℂ (G.grade n)

private theorem negative_choose (m i : ℕ) :
    (-1 : ℂ) ^ i * integerBinomial (-(m : ℤ) - 1) i = ((i + m).choose m : ℂ) := by
  have h := Ring.choose_neg ((m : ℂ) + 1) i
  rw [show (m : ℂ) + 1 + (i : ℂ) - 1 = ((i + m : ℕ) : ℂ) by push_cast; ring,
    Ring.choose_natCast] at h
  change (-1 : ℂ) ^ i * (Int.castRingHom ℂ) (Ring.choose (-(m : ℤ) - 1) i) = _
  rw [Ring.map_choose]
  change (-1 : ℂ) ^ i * Ring.choose ((↑(-(m : ℤ) - 1) : ℂ)) i = _
  push_cast
  rw [show -(m : ℂ) - 1 = -((m : ℂ) + 1) by ring, h]
  simp only [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  rw [← mul_assoc, ← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_mul,
    Nat.choose_symm_add]

private theorem mixed_insertion_mem {k : ℕ} (ha : a ∈ G.grade 3) (hx : x ∈ G.grade k)
    (j : ℤ) : μ j a x ∈ G.grade (3 + k - j - 1) :=
  G.mode_mem ha hx j

/-- The ordinary weight-twelve mode is the finite normal-product sum.
The order with the weight-`k` mode acting first vanishes by negative grading. -/
private theorem mixed_weightTwelve_trace_eq {k : ℕ} (hk : k ≤ 8)
    (ha : a ∈ G.grade 3) (hx : x ∈ G.grade k) :
    G.zeroModeTrace 12 (μ ((k : ℤ) - 10) a x) =
      (-1 : ℂ) ^ (9 - k) * ∑ i ∈ Finset.range 6,
        ((i + (9 - k)).choose (9 - k) : ℂ) *
          tr[3] (G.modeProduct hx ha 3 (5 - (i : ℤ))) := by
  have hv : μ ((k : ℤ) - 10) a x ∈ G.grade 12 := by
    simpa only [show (3 : ℤ) + k - ((k : ℤ) - 10) - 1 = 12 by omega] using
      mixed_insertion_mem ha hx ((k : ℤ) - 10)
  have blocks : G.modeBlock hv 3 3 =
      ∑ i ∈ Finset.range 6, (((i + (9 - k)).choose (9 - k) : ℂ) * (-1 : ℂ) ^ (9 - k)) •
        G.modeProduct hx ha 3 (5 - (i : ℤ)) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have raw := (F.borcherds a x (v : V) 0 11 ((k : ℤ) - 10)).2.2.2
    change (∑ᶠ i : ℕ, integerBinomial 0 i •
        μ (0 + 11 - i) (μ ((k : ℤ) - 10 + i) a x) v) =
      ∑ᶠ i : ℕ, ((-1 : ℂ) ^ i * integerBinomial ((k : ℤ) - 10) i) •
        (μ (0 + ((k : ℤ) - 10) - i) a (μ (11 + i) x v) -
          epsilon ((k : ℤ) - 10) • μ (11 + ((k : ℤ) - 10) - i) x (μ (0 + i) a v)) at raw
    simp only [zero_add, show (11 : ℤ) + ((k : ℤ) - 10) = (k : ℤ) + 1 by omega] at raw
    rw [finsum_eq_single _ 0] at raw
    swap
    · intro i hi
      simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)]
    have forward (i : ℕ) : μ (11 + (i : ℤ)) x v = 0 := by
      have mem := G.mode_mem hx v.property (11 + (i : ℤ))
      rw [G.negative _ (by omega), Submodule.mem_bot] at mem
      exact mem
    have sign : -epsilon ((k : ℤ) - 10) = (-1 : ℂ) ^ (9 - k : ℕ) := by
      rw [epsilon, show (k : ℤ) - 10 = -((9 - k : ℕ) : ℤ) + -1 by omega,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg, zpow_natCast,
        ← inv_pow]
      norm_num
    have coeff (i : ℕ) :
        (-1 : ℂ) ^ i * integerBinomial ((k : ℤ) - 10) i =
          ((i + (9 - k)).choose (9 - k) : ℂ) := by
      rw [show (k : ℤ) - 10 = -((9 - k : ℕ) : ℤ) - 1 by omega, negative_choose]
    simp only [forward, map_zero, zero_sub, ← neg_smul, sign, coeff, smul_smul,
      show integerBinomial 0 0 = 1 by simp [integerBinomial], one_smul, Nat.cast_zero,
      sub_zero, add_zero] at raw
    rw [Grading.finsum_range (n := 6) (fun i hi => ?_)] at raw
    swap
    · have mem := G.mode_mem ha v.property (i : ℤ)
      rw [G.negative _ (by omega), Submodule.mem_bot] at mem
      rw [mem, map_zero, smul_zero]
    simp only [modeBlock_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      Submodule.coe_sum, Submodule.coe_smul, Grading.modeProduct, LinearMap.comp_apply]
    simp only [show (12 : ℤ) + 3 - 3 - 1 = 11 by decide,
      show ∀ i : ℕ, (3 : ℤ) + 3 - (5 - i) - 1 = i by intro i; omega,
      show ∀ i : ℕ, (k : ℤ) + (5 - i) - 3 - 1 = (k : ℤ) + 1 - i by intro i; omega]
    exact raw
  rw [G.zeroModeTrace_eq hv, blocks, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm _ ((-1 : ℂ) ^ (9 - k)), mul_assoc]

#print axioms mixed_weightTwelve_trace_eq

/-- Lower-grade mode products and the grade-three Ward traces force the
ordinary mixed weight-twelve zero-mode trace to vanish. -/
theorem mixed_trace_zero_of_lower [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    {k : ℕ} (hk : k ≤ 8) (ha : a ∈ G.grade 3) (hx : x ∈ G.grade k)
    (gradeOne : G.grade 1 = ⊥)
    (ward : ∀ i : ℕ, tr[3] (G.iterateBlock ha hx i 3) = 0)
    (lower : ∀ d : ℕ, d < 3 →
      G.modeProduct ha hx d 3 = 0 ∧ G.modeProduct hx ha d 3 = 0) :
    G.zeroModeTrace 12 (μ ((k : ℤ) - 10) a x) = 0 := by
  have small (d : ℕ) (hd : d < 3) :
      tr[3] (G.modeProduct hx ha 3 d) = 0 := by
    rw [show tr[3] (G.modeProduct hx ha 3 d) = tr[(d : ℤ)] (G.modeProduct ha hx d 3) from
        LinearMap.trace_comp_comm' _ _, (lower d hd).1, map_zero]
  have shifted (d : ℕ) (hd : d < 3) :
      tr[3] (G.modeProduct hx ha 3 (6 - (d : ℤ))) = 0 := by
    have eqn := congrArg (LinearMap.trace ℂ (G.grade 3))
      (finite_borcherds_commutator G (h := 3) ha hx 3 ((d : ℤ) - 3))
    rw [show (3 : ℤ) + ((d : ℤ) - 3) = d by omega,
      show (3 : ℤ) - ((d : ℤ) - 3) = 6 - (d : ℤ) by omega] at eqn
    simp only [map_sub, map_sum, map_smul, ward, smul_zero, Finset.sum_const_zero] at eqn
    rw [show tr[3] (G.modeProduct ha hx 3 d) = tr[(d : ℤ)] (G.modeProduct hx ha d 3) from
        LinearMap.trace_comp_comm' _ _, (lower d hd).2, map_zero, zero_sub, neg_eq_zero] at eqn
    exact eqn
  have diagonal : tr[3] (G.modeProduct hx ha 3 3) = 0 := by
    rw [show tr[3] (G.modeProduct hx ha 3 3) = tr[3] (G.modeProduct ha hx 3 3) from
      LinearMap.trace_comp_comm' _ _]
    rw [G.two_zero_mode_trace_grade_three (h := 3) (by decide) ha hx gradeOne]
    have ⟨h₂, h₂'⟩ := lower 2 (by decide)
    have ⟨h₀, h₀'⟩ := lower 0 (by decide)
    change G.modeProduct ha hx 2 3 = 0 at h₂
    change G.modeProduct hx ha 2 3 = 0 at h₂'
    change G.modeProduct ha hx 0 3 = 0 at h₀
    change G.modeProduct hx ha 0 3 = 0 at h₀'
    simp only [ward, mul_zero, Finset.sum_const_zero, h₂, h₂', h₀, h₀',
      add_zero, map_zero, sub_zero]
  rw [mixed_weightTwelve_trace_eq hk ha hx]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have term : tr[3] (G.modeProduct hx ha 3 (5 - (i : ℤ))) = 0 := by
    interval_cases i
    · simpa using shifted 1 (by decide)
    · simpa using shifted 2 (by decide)
    · simpa using diagonal
    · simpa using small 2 (by decide)
    · simpa using small 1 (by decide)
    · simpa using small 0 (by decide)
  rw [term, mul_zero]

#print axioms mixed_trace_zero_of_lower

end D5.S3.VertexAlgebra.StateField.C48MixedWeightTwelveTrace
