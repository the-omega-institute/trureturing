/- GID: D5/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48WeightNinePrimaryTrace
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: The conditional ordinary cubic trace in the weight-nine channel. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirSixthGram
import Batteries.Tactic.OpenPrivate

/-! The ordinary cubic trace on grade three for inputs of weights three, five
and five isolates the weight-twelve iterate of the weight-nine channel. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48WeightNinePrimaryTrace

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48CasimirTrace (GradeThreeConformalTraceDesign)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open scoped BigOperators

open private finite_borcherds_commutator modeBlock_apply from
  D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
open private skew_pair from D5.S3.VertexAlgebra.StateField.C48CasimirTrace
open private positiveWord_projection from D5.S3.VertexAlgebra.StateField.C48VacuumWard

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {F : StateFieldVertexAlgebra V}
  {G : Grading F} {a s r : V}
  (ha : a ∈ G.grade 3) (hs : s ∈ G.grade 5) (hr : r ∈ G.grade 5)

local notation "μ" => modesOfStateField F.stateField
local notation "tr[" n "]" => LinearMap.trace ℂ (G.grade n)

/-- The grade-three trace of the ordered cubic expression `a₂ [s₄, r₄]`. -/
def cubicTrace : ℂ :=
  tr[3] ((G.modeBlock ha 3 3).comp (G.modeProduct hs hr 3 3 - G.modeProduct hr hs 3 3))

include hs hr in
private theorem product_mem (j : Fin 5) :
    μ (j.val : ℤ) s r ∈ G.grade (↑(9 - j.val : ℕ) : ℤ) := by
  have hj := j.isLt
  have idx : (5 : ℤ) + 5 - j.val - 1 = ↑(9 - j.val : ℕ) := by omega
  rw [← idx]
  exact G.mode_mem hs hr j.val

include ha hs hr in
private theorem insertion_mem (j : Fin 5) (i : ℕ) :
    μ ((i : ℤ) - 1) a (μ (j.val : ℤ) s r) ∈ G.grade (12 - j.val - i) := by
  have hj := j.isLt
  have idx : (3 : ℤ) + ↑(9 - j.val : ℕ) - ((i : ℤ) - 1) - 1 = 12 - j.val - i := by
    omega
  rw [← idx]
  exact G.mode_mem ha (product_mem hs hr j) _

private theorem commutator :
    G.modeProduct hs hr 3 3 - G.modeProduct hr hs 3 3 =
      ∑ j : Fin 5, (Nat.choose 4 j.val : ℂ) • G.modeBlock (product_mem hs hr j) 3 3 := by
  have expansion := finite_borcherds_commutator G (h := 5) (k := 5) hs hr 3 0
  rw [show ((5 : ℕ) : ℤ) - 1 + 0 = ((4 : ℕ) : ℤ) by decide] at expansion
  simp only [add_zero, sub_zero, integerBinomial, Ring.choose_natCast, Int.cast_natCast]
    at expansion
  rw [← Finset.sum_subset (Finset.range_mono (show 5 ≤ 5 + 5 by decide))
    (fun j _ hj => by
      have hj' : ¬ j < 5 := fun h => hj (Finset.mem_range.mpr h)
      rw [Nat.choose_eq_zero_of_lt (by omega : 4 < j), Nat.cast_zero, zero_smul]),
    ← Fin.sum_univ_eq_sum_range] at expansion
  rw [expansion]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hj := j.isLt
  simp only [Grading.iterateBlock, modeBlock_apply, Nat.cast_add, Nat.cast_one]
  rw [show ((5 : ℕ) : ℤ) + ((5 : ℕ) : ℤ) - ((j.val : ℤ) + 1) + 3 - 3 - 1 =
    ↑(9 - j.val : ℕ) + 3 - 3 - 1 by omega,
    show (j.val : ℤ) + 1 - 1 = j.val by omega]

/-- The unshifted grade-three insertions other than the pair of indices `(0, 0)`.
The readout takes the insertion's weight and state. -/
def lowerUnshifted (a s r : V) (T : ℤ → V → ℂ) : ℂ :=
  ∑ ji ∈ (Finset.univ : Finset (Fin 5 × Fin 3)).erase (0, 0),
    (Nat.choose 4 ji.1.val : ℂ) * (Nat.choose 2 ji.2.val : ℂ) *
      T (12 - ji.1.val - ji.2.val) (μ ((ji.2.val : ℤ) - 1) a (μ (ji.1.val : ℤ) s r))

/-- The shifted torus corrections, with insertion weights `11 - j - k`. -/
def loweringCorrection : ℂ :=
  ∑ j : Fin 5, (Nat.choose 4 j.val : ℂ) *
    (∑ m ∈ Finset.range 3, ∑ d ∈ Finset.range (3 / (m + 1)),
      ∑ k ∈ Finset.range (3 + (9 - j.val)),
        (integerBinomial (3 - 1 + (m + 1 : ℕ)) k -
          integerBinomial (3 - 1 - (m + 1 : ℕ)) k) *
          tr[(↑(3 - (d + 1) * (m + 1) : ℕ) : ℤ)]
            (G.iterateBlock ha (product_mem hs hr j) (k + 1) (↑(3 - (d + 1) * (m + 1) : ℕ))))

/-- Ordinary Borcherds and the torus trace identity isolate `a₋₁(s₀ r)`
with coefficient one. The erased index pair is the only weight-twelve insertion. -/
theorem cubicTrace_eq [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] :
    cubicTrace ha hs hr =
      G.zeroModeTrace 12 (μ (-1) a (μ 0 s r)) +
        lowerUnshifted (F := F) a s r (fun h v => G.zeroModeTrace h v) -
        loweringCorrection ha hs hr := by
  have iterate (j : Fin 5) (i : ℕ) :
      tr[3] (G.iterateBlock ha (product_mem hs hr j) i 3) =
        G.zeroModeTrace (12 - j.val - i) (μ ((i : ℤ) - 1) a (μ (j.val : ℤ) s r)) := by
    rw [G.zeroModeTrace_eq (insertion_mem ha hs hr j i)]
    congr 1
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hj := j.isLt
    simp only [Grading.iterateBlock, modeBlock_apply]
    rw [show (3 : ℤ) + ↑(9 - j.val : ℕ) - i = 12 - j.val - i by omega]
  unfold cubicTrace
  rw [commutator hs hr, ← LinearMap.compRight_apply (S := ℂ),
    map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, LinearMap.compRight_apply]
  have torus (j : Fin 5) :
      tr[3] ((G.modeBlock ha 3 3).comp (G.modeBlock (product_mem hs hr j) 3 3)) = _ :=
    G.two_zero_mode_trace_torus (h := 3) (k := 9 - j.val) (by decide)
      ha (product_mem hs hr j) 3
  simp only [torus, mul_sub, Finset.sum_sub_distrib]
  unfold loweringCorrection
  congr 1
  simp_rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type']
  unfold lowerUnshifted
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : Fin 5 × Fin 3))]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.choose_zero_right, Nat.cast_one,
    Nat.add_one_sub_one, mul_one, Nat.cast_ofNat, tsub_zero, CharP.cast_eq_zero, one_mul,
    Finset.mem_univ, Finset.sum_erase_eq_sub, add_sub_cancel, Int.reduceNeg, zero_sub]
  apply Finset.sum_congr rfl
  intro ji _
  rw [iterate ji.1 ji.2.val]

#print axioms cubicTrace_eq

/-- A grade-three conformal 11-design reduces the unshifted traces to
the vacuum projection and a single weight-twelve trace defect. -/
theorem cubicTrace_eq_of_trace_design [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    {ω : V} (design : GradeThreeConformalTraceDesign G ω 11) :
    let u := μ (-1) a (μ 0 s r)
    cubicTrace ha hs hr =
      G.zeroModeTrace 12 (design.projection u) +
        lowerUnshifted (F := F) a s r (fun h v => G.zeroModeTrace h (design.projection v)) -
        loweringCorrection ha hs hr + G.zeroModeTrace 12 (u - design.projection u) := by
  dsimp only
  have projected :
      lowerUnshifted (F := F) a s r (fun h v => G.zeroModeTrace h v) =
        lowerUnshifted (F := F) a s r (fun h v => G.zeroModeTrace h (design.projection v)) := by
    unfold lowerUnshifted
    apply Finset.sum_congr rfl
    intro ji hji
    have hj := ji.1.isLt
    have hi := ji.2.isLt
    have hne := (Finset.mem_erase.mp hji).1
    have hpos : 0 < ji.1.val + ji.2.val := by
      by_contra! h
      apply hne
      apply Prod.ext <;> apply Fin.ext
      · change ji.1.val = 0
        omega
      · change ji.2.val = 0
        omega
    have hv := insertion_mem ha hs hr ji.1 ji.2.val
    dsimp only
    rw [G.zeroModeTrace_eq hv, G.zeroModeTrace_eq (design.map_grade hv),
      design.trace_eq hv (by omega) (by omega)]
  rw [cubicTrace_eq, projected, map_sub]
  ring

#print axioms cubicTrace_eq_of_trace_design

end

section MixedTrace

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

private theorem mixed_trace_zero_of_lower [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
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

end MixedTrace

section CasimirReduction

open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary)
open C48CasimirTrace (casimir_mem_vacuum_of_trace_design primary_highest primary_mem_grade_three)
open C48CasimirVacuumProjection (casimirResidualTwelve
  casimirResidualTwelve_primary_of_trace_design primary_commutator translation_mode_of_conformal
  vacuumLevel_nondegenerate_below_twelve vacuumLevel_twelve_nondegenerate
  weightTwelve_trace_sub_vacuum)
open C48CasimirSixthGram (casimirResidualTwelve_pair_on_primaries)
open C48VacuumWard (descendant descendantLevel positiveWord positiveWord_on_primary_iterate
  wardFactor central)
open LinearMap (BilinForm)

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
  {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
  {form : BilinForm ℂ V} {B : BilinForm ℂ P} {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "μ" => modesOfStateField F.stateField

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
  (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V)
  (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)
  (b : Module.Basis ι ℂ P) (hB : B.Nondegenerate) (dim : Fintype.card ι = 42987519)
  (hi : Function.Injective iP)
  (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ p : P, modesOfStateField F.stateField 1 ω (iP p) = (3 : ℂ) • iP p)
  (pairing : ∀ x y : P, form (iP x) (iP y) = B x y)
  (virAdj : ∀ (m : ℤ) (x y : V),
    form (modesOfStateField F.stateField (1 - m) ω x) y =
      form x (modesOfStateField F.stateField (m + 1) ω y))
  (adjP : ∀ (p : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP p) x) y =
      -form x (modesOfStateField F.stateField (4 - j) (iP p) y))
  (nondegenerate : ∀ n, 4 ≤ n → n < 12 → (form.restrict (G.grade n)).Nondegenerate)
  (design : GradeThreeConformalTraceDesign G ω 11)

local notation "K" => casimirResidualTwelve F ω b hB iP

include virAdj in
private theorem descendant_adjoint (rs : List ℤ) (x y : V) :
    form (descendant F ω x rs) y = form x (positiveWord F ω rs y) := by
  induction rs generalizing y with
  | nil => rfl
  | cons m rs ih => rw [descendant, virAdj, ih, positiveWord, LinearMap.comp_apply]

include grades virAdj in
private theorem design_projection_orthogonal {n : ℤ} {v : V} (hv : v ∈ G.grade n) :
    ∀ w ∈ descendantLevel F ω F.vacuum n, form w (v - design.projection v) = 0 := by
  have homega : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have word_grade (rs : List ℤ) (h : ℤ) (x : V) (hx : x ∈ G.grade h) :
      positiveWord F ω rs x ∈ G.grade (h - rs.sum) := by
    induction rs generalizing h x with
    | nil => simpa only [positiveWord, LinearMap.id_apply, List.sum_nil, sub_zero] using hx
    | cons m rs ih =>
      simpa only [positiveWord, LinearMap.comp_apply, List.sum_cons,
        show 2 + h - (m + 1) - 1 - rs.sum = h - (m + rs.sum) by omega] using
        ih _ _ (G.mode_mem homega hx (m + 1))
  change descendantLevel F ω F.vacuum n ≤ LinearMap.ker (form.flip _)
  apply Submodule.span_le.mpr
  rintro _ ⟨rs, positive, level, rfl⟩
  have vacuum := word_grade rs n v hv
  rw [level, sub_self, grades.vacuum_span, Submodule.mem_span_singleton] at vacuum
  obtain ⟨c, hc⟩ := vacuum
  apply LinearMap.mem_ker.mpr
  change form (descendant F ω F.vacuum rs) (v - design.projection v) = 0
  rw [descendant_adjoint virAdj, map_sub,
    positiveWord_projection design.projection design.commute_positive rs positive,
    ← hc, map_smul, design.fix_vacuum, sub_self, map_zero]

include gradeOne in
private theorem mixed_top_zero {k : ℕ} (hk : 4 ≤ k) {a x : V}
    (ha : a ∈ G.grade 3) (hx : x ∈ G.grade k)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (comm : ∀ m j : ℤ, μ (m + 1) ω (μ j a x) - μ j a (μ (m + 1) ω x) =
      (((m + 1) * (3 - 1) - j : ℤ) : ℂ) • μ (m + j) a x) :
    μ (3 + k - 1) a x = 0 := by
  have one := mixed_insertion_mem ha hx ((k : ℤ) + 1)
  rw [show (3 : ℤ) + k - ((k : ℤ) + 1) - 1 = 1 by omega,
    gradeOne, Submodule.mem_bot] at one
  have step := comm 1 ((k : ℤ) + 1)
  rw [one, highest 1 (by decide), map_zero, map_zero, sub_self,
    show 1 + ((k : ℤ) + 1) = 3 + k - 1 by omega] at step
  exact (smul_eq_zero.mp step.symm).resolve_left (by exact_mod_cast (show
    ((1 : ℤ) + 1) * (3 - 1) - ((k : ℤ) + 1) ≠ 0 by omega))

include vir grades gradeOne primaryRange translate weightThree virAdj in
private theorem mixed_projection_zero {k : ℕ} (hk : 4 ≤ k)
    (a : P) {x : V} (hx : x ∈ G.grade k)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (j : ℤ) (h0 : 0 ≤ 3 + (k : ℤ) - j - 1) (ht : 3 + (k : ℤ) - j - 1 ≤ 12) :
    design.projection (μ j (iP a) x) = 0 := by
  have ha := primary_mem_grade_three iP primaryRange a
  have comm (m j : ℤ) := primary_commutator (h := 3)
    (translation_mode_of_conformal translate) (DFunLike.congr_fun translate.symm (iP a))
    (weightThree a) (primary_highest vir grades gradeOne iP primaryRange a) m j x
  have top := mixed_top_zero gradeOne hk ha hx highest comm
  have hv := mixed_insertion_mem ha hx j
  let W := descendantLevel F ω F.vacuum (3 + (k : ℤ) - j - 1)
  have nondeg (n : ℤ) (hn : 0 ≤ n) (ht' : n ≤ 12) :
      (form.restrict (descendantLevel F ω F.vacuum n)).Nondegenerate := by
    rcases lt_or_eq_of_le ht' with hl | rfl
    · exact vacuumLevel_nondegenerate_below_twelve vir grades virAdj n hn hl
    · exact vacuumLevel_twelve_nondegenerate vir grades virAdj
  have orthogonal : W ≤ LinearMap.ker (form.flip (design.projection (μ j (iP a) x))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨rs, positive, level, rfl⟩
    apply LinearMap.mem_ker.mpr
    change form (descendant F ω F.vacuum rs) (design.projection (μ j (iP a) x)) = 0
    rw [descendant_adjoint virAdj,
      positiveWord_projection design.projection design.commute_positive rs positive,
      positiveWord_on_primary_iterate (fun m _ n => comm m n) highest rs positive j,
      show rs.sum + j = 3 + (k : ℤ) - 1 by omega, top, smul_zero, map_zero, map_zero]
  let y : W := ⟨_, design.vacuum_image hv⟩
  have hW : (form.restrict W).Nondegenerate := nondeg _ h0 ht
  have hy : y = 0 := hW.2 y (fun w => LinearMap.mem_ker.mp (orthogonal w.property))
  exact congrArg Subtype.val hy

include grades in
private theorem mixed_lower_blocks {k : ℕ} (hk : 4 ≤ k)
    {x : V} (hx : x ∈ G.grade k)
    (comm : ∀ m j : ℤ, μ (m + 1) ω (μ j x F.vacuum) -
      μ j x (μ (m + 1) ω F.vacuum) =
      (((m + 1) * ((k : ℤ) - 1) - j : ℤ) : ℂ) • μ (m + j) x F.vacuum)
    (adj : ∀ (j : ℤ) (u v : V), form (μ j x u) v =
      (-1 : ℂ) ^ k * form u (μ (2 * (k : ℤ) - 2 - j) x v))
    (d : ℤ) (hd : d = 0 ∨ d = 2) :
    G.modeBlock hx d 3 = 0 ∧ G.modeBlock hx 3 d = 0 := by
  have hVac : μ ((k : ℤ) - 4) x F.vacuum = 0 := F.creativity _ _ (by omega)
  have hOmega : μ ((k : ℤ) - 2) x ω = 0 := by
    have step := comm (-2) ((k : ℤ) - 2)
    have create : μ (-1) ω F.vacuum = ω := F.creation ω
    have kill : μ ((k : ℤ) - 2) x F.vacuum = 0 := F.creativity x _ (by omega)
    rw [show (-2 : ℤ) + 1 = -1 by decide, create, kill, map_zero, zero_sub,
      show (-2 : ℤ) + ((k : ℤ) - 2) = (k : ℤ) - 4 by omega, hVac, smul_zero,
      neg_eq_zero] at step
    exact step
  obtain ⟨u, span, norm, up⟩ :
      ∃ u : V, G.grade d = Submodule.span ℂ {u} ∧
        form u u ≠ 0 ∧ μ ((k : ℤ) + d - 3 - 1) x u = 0 := by
    rcases hd with rfl | rfl
    · exact ⟨F.vacuum, grades.vacuum_span, by rw [grades.vacuum_norm]; norm_num,
        by simpa only [show (k : ℤ) + 0 - 3 - 1 = (k : ℤ) - 4 by omega] using hVac⟩
    · exact ⟨ω, grades.conformal_span, by rw [grades.conformal_norm]; norm_num,
        by simpa only [show (k : ℤ) + 2 - 3 - 1 = (k : ℤ) - 2 by omega] using hOmega⟩
  constructor
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((le_of_eq span) v.property)
    change (G.modeBlock hx d 3 v : V) = 0
    rw [modeBlock_apply, ← hc, map_smul, up, smul_zero]
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    let w := G.modeBlock hx 3 d v
    change (w : V) = 0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((le_of_eq span) w.property)
    have hp : form (w : V) u = 0 := by
      change form (μ ((k : ℤ) + 3 - d - 1) x v) u = 0
      rw [adj, show 2 * (k : ℤ) - 2 - ((k : ℤ) + 3 - d - 1) =
        (k : ℤ) + d - 3 - 1 by omega, up, map_zero, mul_zero]
    rw [← hc, form.map_smul₂, smul_eq_mul] at hp
    rw [← hc, (mul_eq_zero.mp hp).resolve_right norm, zero_smul]

include vir grades gradeOne primaryRange translate weightThree virAdj in
omit [Fintype ι] [DecidableEq ι] in
/-- Both the ordinary trace and the vacuum projection vanish for the
weight-twelve insertion from a weight-three and a weight-four through eight
primary. -/
theorem mixed_weightTwelve_trace_and_projection_zero
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] {k : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 8)
    (a : P) {x : V} (hx : x ∈ G.grade k)
    (xWeight : μ 1 ω x = (k : ℂ) • x)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (adj : ∀ (j : ℤ) (u v : V), form (μ j x u) v =
      (-1 : ℂ) ^ k * form u (μ (2 * (k : ℤ) - 2 - j) x v)) :
    G.zeroModeTrace 12 (μ ((k : ℤ) - 10) (iP a) x) = 0 ∧
      design.projection (μ ((k : ℤ) - 10) (iP a) x) = 0 := by
  have ha := primary_mem_grade_three iP primaryRange a
  have proj := mixed_projection_zero vir grades gradeOne iP primaryRange translate
    weightThree virAdj design hk a hx highest
  refine ⟨mixed_trace_zero_of_lower hk' ha hx gradeOne ?_ ?_,
    proj ((k : ℤ) - 10) (by omega) (by omega)⟩
  · intro i
    let h : ℤ := 3 + k - i
    let v := μ ((i : ℤ) - 1) (iP a) x
    have hv : v ∈ G.grade h := by
      simpa only [v, h, show (3 : ℤ) + k - ((i : ℤ) - 1) - 1 = 3 + k - i by omega]
        using mixed_insertion_mem ha hx ((i : ℤ) - 1)
    change LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) = 0
    rw [← G.zeroModeTrace_eq hv]
    by_cases hh : 0 ≤ h
    · rw [G.zeroModeTrace_eq hv, design.trace_eq hv hh (by dsimp [h]; omega),
        ← G.zeroModeTrace_eq (design.map_grade hv)]
      have hp : design.projection v = 0 :=
        proj ((i : ℤ) - 1) (by dsimp [h] at hh; omega) (by omega)
      rw [hp, map_zero]
    · rw [G.negative _ (by omega), Submodule.mem_bot] at hv
      rw [hv, map_zero]
  · intro d hd
    have comm (m j : ℤ) := primary_commutator (h := (k : ℤ))
      (translation_mode_of_conformal translate) (DFunLike.congr_fun translate.symm x)
      (by simpa only [Int.cast_natCast] using xWeight) highest m j F.vacuum
    have blocks : G.modeBlock hx d 3 = 0 ∧ G.modeBlock hx 3 d = 0 := by
      by_cases h₁ : (d : ℤ) = 1
      · have bot : G.grade (d : ℤ) = ⊥ := h₁ ▸ gradeOne
        have elem (v : G.grade (d : ℤ)) : v = 0 := by
          apply Subtype.ext
          change (v : V) = 0
          have mem : (v : V) ∈ (⊥ : Submodule ℂ V) := (le_of_eq bot) v.property
          simpa only [Submodule.mem_bot] using mem
        exact ⟨LinearMap.ext fun v => by rw [elem v, map_zero, LinearMap.zero_apply],
          LinearMap.ext fun v => elem _⟩
      · exact mixed_lower_blocks grades hk hx comm adj d (by omega)
    simp only [Grading.modeProduct, blocks.1, blocks.2, LinearMap.comp_zero, LinearMap.zero_comp,
      and_self]

#print axioms mixed_weightTwelve_trace_and_projection_zero

private theorem finite_grade_of_nonneg [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (n : ℤ) (hn : 0 ≤ n) :
    FiniteDimensional ℂ (G.grade n) := by
  rw [← Int.toNat_of_nonneg hn]
  infer_instance

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  design in
private theorem casimir_mode_eleven_pair [FiniteDimensional ℂ (G.grade 11)]
    (nondegenerateEleven : (form.restrict (G.grade 11)).Nondegenerate) (a p : P) :
    form (μ 11 (iP a) K) (iP p) =
      (-392718750 / 83156711 : ℂ) * form (iP a) (iP p) := by
  have eleven := casimir_mem_vacuum_of_trace_design vir grades gradeOne iP hi primaryRange
    (h := 11) (by decide) (by decide) b hB pairing translate virAdj adjP
    nondegenerateEleven design
  have skew := skew_pair (F := F) 12 grades.symmetric (a := iP a) (v := K) (z := iP p)
    (fun x => by
      rw [translate, show (0 : ℤ) = 1 - 1 by decide, virAdj 1,
        primary_highest vir grades gradeOne iP primaryRange p 1 (by decide), map_zero])
  calc
    _ = form (iP p) (μ 11 (iP a) K) := grades.symmetric.eq _ _
    _ = form (μ 11 K (iP a)) (iP p) := by
      simpa only [show (12 : ℤ) - 1 = 11 by decide,
        (show Even (12 : ℤ) by decide).neg_one_zpow, one_mul] using skew
    _ = _ := casimirResidualTwelve_pair_on_primaries grades iP primaryRange b hB
      pairing adjP vir gradeOne dim translate weightThree virAdj eleven a p

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  b hB in
omit [DecidableEq ι] in
/-- The trace defect of the sixth derivative insertion on grade-three primaries. -/
theorem weightTwelve_derivative_defect [FiniteDimensional ℂ (G.grade 11)]
    (nondegenerateEleven : (form.restrict (G.grade 11)).Nondegenerate) (a p : P) :
    let v := μ (-7) (iP a) (iP p)
    G.zeroModeTrace 12 v - G.zeroModeTrace 12 (design.projection v) =
      (-392718750 / 83156711 : ℂ) * form (iP a) (iP p) := by
  classical
  dsimp only
  have hv : μ (-7) (iP a) (iP p) ∈ G.grade 12 := by
    simpa only [show (3 : ℤ) + 3 - (-7) - 1 = 12 by decide] using
      G.mode_mem (primary_mem_grade_three iP primaryRange a)
        (primary_mem_grade_three iP primaryRange p) (-7)
  have adj := adjP a 11 K (iP p)
  rw [show (4 : ℤ) - 11 = -7 by decide] at adj
  rw [weightTwelve_trace_sub_vacuum vir grades gradeOne iP primaryRange
    b hB dim hi translate weightThree pairing virAdj adjP hv (design.vacuum_image hv)
    (design_projection_orthogonal grades virAdj design hv), ← adj]
  exact casimir_mode_eleven_pair vir grades gradeOne iP primaryRange b hB dim hi
    translate weightThree pairing virAdj adjP design nondegenerateEleven a p

include vir grades gradeOne primaryRange translate weightThree virAdj in
private theorem pair_primary_mode_descendant {k : V}
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω k = 0)
    (a : P) (j : ℤ) (x : V) (rs : List ℤ) (positive : ∀ m ∈ rs, 0 < m) :
    form (μ j (iP a) k) (descendant F ω x rs) =
      (wardFactor 3 j rs : ℂ) * form (μ (rs.sum + j) (iP a) k) x := by
  have comm (m : ℤ) (_ : 0 < m) (n : ℤ) :=
    primary_commutator (F := F) (h := 3) (translation_mode_of_conformal translate)
      (congrArg (fun t : V →ₗ[ℂ] V => t (iP a)) translate.symm) (weightThree a)
      (primary_highest vir grades gradeOne iP primaryRange a) m n k
  rw [grades.symmetric.eq (μ j (iP a) k), descendant_adjoint virAdj,
    positiveWord_on_primary_iterate comm highest rs positive j, map_smul, smul_eq_mul,
    grades.symmetric.eq x]

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  nondegenerate design in
private theorem casimir_mode_five_eq_zero_on_level
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (a : P) {d : ℤ} {x : V} (base : form (μ (d + 5) (iP a) K) x = 0) :
    ∀ w ∈ descendantLevel F ω x d, form (μ 5 (iP a) K) w = 0 := by
  have highest := (casimirResidualTwelve_primary_of_trace_design vir grades gradeOne iP
    primaryRange b hB dim hi translate weightThree pairing virAdj adjP
    (fun n hn _ => finite_grade_of_nonneg (G := G) n (by omega)) nondegenerate design).2.2
  change descendantLevel F ω x d ≤ LinearMap.ker (form (μ 5 (iP a) K))
  apply Submodule.span_le.mpr
  rintro _ ⟨rs, positive, level, rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [pair_primary_mode_descendant vir grades gradeOne iP primaryRange translate
    weightThree virAdj highest a 5 x rs positive, level, base, mul_zero]

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  nondegenerate design in
/-- The weight-nine descendants of a weight-four through eight primary have
zero pairing with the fifth weight-three mode on the residual Casimir. -/
theorem casimir_mode_five_eq_zero_on_mixed_level
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] {k : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 8)
    (a : P) {x : V} (hx : x ∈ G.grade k)
    (xWeight : μ 1 ω x = (k : ℂ) • x)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (adj : ∀ (j : ℤ) (u v : V), form (μ j x u) v =
      (-1 : ℂ) ^ k * form u (μ (2 * (k : ℤ) - 2 - j) x v)) :
    ∀ w ∈ descendantLevel F ω x (9 - (k : ℤ)), form (μ 5 (iP a) K) w = 0 := by
  have ⟨trace_zero, projection_zero⟩ :=
    mixed_weightTwelve_trace_and_projection_zero vir grades gradeOne iP primaryRange
      translate weightThree virAdj design hk hk' a hx xWeight highest adj
  have hv : μ ((k : ℤ) - 10) (iP a) x ∈ G.grade 12 := by
    simpa only [show (3 : ℤ) + k - ((k : ℤ) - 10) - 1 = 12 by omega] using
      mixed_insertion_mem (primary_mem_grade_three iP primaryRange a) hx ((k : ℤ) - 10)
  have defect := weightTwelve_trace_sub_vacuum vir grades gradeOne iP primaryRange
    b hB dim hi translate weightThree pairing virAdj adjP hv (design.vacuum_image hv)
    (design_projection_orthogonal grades virAdj design hv)
  rw [trace_zero, projection_zero, map_zero, sub_zero] at defect
  apply casimir_mode_five_eq_zero_on_level vir grades gradeOne iP primaryRange
    b hB dim hi translate weightThree pairing virAdj adjP nondegenerate design a
  rw [adjP, show 4 - (9 - (k : ℤ) + 5) = (k : ℤ) - 10 by omega]
  exact defect.symm

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  nondegenerate design in
/-- The vacuum descendants at weight nine contribute zero to the residual
Casimir pairing because the remaining creation mode is a total derivative. -/
theorem casimir_mode_five_eq_zero_on_vacuum_level
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] (a : P) :
    ∀ w ∈ descendantLevel F ω F.vacuum 9, form (μ 5 (iP a) K) w = 0 := by
  have highest := (casimirResidualTwelve_primary_of_trace_design vir grades gradeOne iP
    primaryRange b hB dim hi translate weightThree pairing virAdj adjP
    (fun n hn _ => finite_grade_of_nonneg (G := G) n (by omega)) nondegenerate design).2.2
  have translation_pair (y : V) : form K (F.translation y) = 0 := by
    rw [grades.symmetric.eq K, translate, show (0 : ℤ) = 1 - 1 by decide, virAdj,
      highest 1 (by decide), map_zero]
  have creation : μ (-10) (iP a) F.vacuum =
      ((9 : ℕ).factorial : ℂ)⁻¹ • (F.translation ^ (9 : ℕ)) (iP a) :=
    SkewSymmetry.creation_coeff F (iP a) 9
  apply casimir_mode_five_eq_zero_on_level vir grades gradeOne iP primaryRange
    b hB dim hi translate weightThree pairing virAdj adjP nondegenerate design a
  rw [adjP, show (4 : ℤ) - (9 + 5) = -10 by decide, creation, map_smul,
    show (9 : ℕ) = 8 + 1 by decide, pow_succ', Module.End.mul_apply, translation_pair,
    smul_zero, neg_zero]

#print axioms casimir_mode_five_eq_zero_on_mixed_level
#print axioms casimir_mode_five_eq_zero_on_vacuum_level

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  nondegenerate in
/-- The cubic trace pairs the supplied component with the fifth mode on the
genuine Casimir residual. Each supplied level-six word in the weight-three
family has an explicit Ward coefficient. The remainder retains its pairing. -/
private theorem cubicTrace_eq_of_levelSix_decomposition
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    {J : Type*} [Fintype J]
    (a : P) {s r q z : V} (hs : s ∈ G.grade 5) (hr : r ∈ G.grade 5)
    (p : J → P) (c : J → ℂ) (word : J → List ℤ)
    (positive : ∀ j m, m ∈ word j → 0 < m) (level : ∀ j, (word j).sum = 6)
    (split : μ 0 s r = q + (∑ j, c j • descendant F ω (iP (p j)) (word j)) + z) :
    cubicTrace (primary_mem_grade_three iP primaryRange a) hs hr =
      G.zeroModeTrace 12 (design.projection (μ (-1) (iP a) (μ 0 s r))) +
      lowerUnshifted (F := F) (iP a) s r (fun h v => G.zeroModeTrace h (design.projection v)) -
      loweringCorrection (primary_mem_grade_three iP primaryRange a) hs hr +
      form (μ 5 (iP a) K) q +
      (-392718750 / 83156711 : ℂ) *
        (∑ j, c j * (wardFactor 3 5 (word j) : ℂ) * form (iP a) (iP (p j))) +
      form (μ 5 (iP a) K) z := by
  have ha := primary_mem_grade_three iP primaryRange a
  have hv : μ (-1) (iP a) (μ 0 s r) ∈ G.grade 12 := insertion_mem ha hs hr 0 0
  have highest := (casimirResidualTwelve_primary_of_trace_design vir grades gradeOne iP
    primaryRange b hB dim hi translate weightThree pairing virAdj adjP
    (fun n hn _ => finite_grade_of_nonneg (G := G) n (by omega)) nondegenerate design).2.2
  let _ : FiniteDimensional ℂ (G.grade 11) := finite_grade_of_nonneg (G := G) 11 (by decide)
  have scalar := casimir_mode_eleven_pair vir grades gradeOne iP primaryRange b hB dim hi
    translate weightThree pairing virAdj adjP design (nondegenerate 11 (by decide) (by decide)) a
  have words :
      form (μ 5 (iP a) K) (∑ j, c j • descendant F ω (iP (p j)) (word j)) =
        (-392718750 / 83156711 : ℂ) *
          (∑ j, c j * (wardFactor 3 5 (word j) : ℂ) * form (iP a) (iP (p j))) := by
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul,
      pair_primary_mode_descendant vir grades gradeOne iP primaryRange translate
        weightThree virAdj highest a 5 _ (word j) (positive j),
      level j, show (6 + 5 : ℤ) = 11 by decide, scalar]
    ring
  have defect := weightTwelve_trace_sub_vacuum vir grades gradeOne iP primaryRange
    b hB dim hi translate weightThree pairing virAdj adjP hv (design.vacuum_image hv)
    (design_projection_orthogonal grades virAdj design hv)
  have residual :
      -form K (μ (-1) (iP a) (μ 0 s r)) =
        form (μ 5 (iP a) K) q +
        (-392718750 / 83156711 : ℂ) *
          (∑ j, c j * (wardFactor 3 5 (word j) : ℂ) * form (iP a) (iP (p j))) +
        form (μ 5 (iP a) K) z := by
    have adj := adjP a 5 K (μ 0 s r)
    rw [show (4 : ℤ) - 5 = -1 by decide] at adj
    rw [← adj, split, map_add, map_add, words]
  rw [cubicTrace_eq_of_trace_design ha hs hr design, map_sub, defect, residual]
  abel

/- A creation mode stays on the left. Otherwise commute the mode to the
highest-weight vector, where only the zero mode survives with eigenvalue 3. -/
private def primaryThreeAct (m : ℤ) (rs : List ℤ) : List (ℤ × List ℤ) :=
  if m < 0 then [(1, -m :: rs)] else
    match rs with
    | [] => if m = 0 then [(3, [])] else []
    | r :: tail =>
      (primaryThreeAct m tail).map (fun (c, word) => (c, r :: word)) ++
      (primaryThreeAct (m - r) tail).map (fun (c, word) => ((m + r) * c, word)) ++
      (if m = r then [(central m (-r), tail)] else [])

private theorem primaryThreeAct_indices (m : ℤ) (rs : List ℤ)
    (positive : ∀ r ∈ rs, 0 < r) (term : ℤ × List ℤ)
    (ht : term ∈ primaryThreeAct m rs) : ∀ r ∈ term.2, 0 < r := by
  induction rs generalizing m term with
  | nil =>
    rw [primaryThreeAct] at ht
    split at ht
    · simp only [List.mem_singleton] at ht
      subst term
      simp only [List.mem_singleton, forall_eq]
      omega
    · split at ht
      · simp only [List.mem_singleton] at ht
        subst term
        simp
      · simp at ht
  | cons r rs ih =>
    have tail (s : ℤ) (hs : s ∈ rs) := positive s (List.mem_cons_of_mem _ hs)
    rw [primaryThreeAct] at ht
    split at ht
    · simp only [List.mem_singleton] at ht
      subst term
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · omega
      · exact positive s hs
    · simp only [List.mem_append, List.mem_map] at ht
      rcases ht with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ht
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact positive _ (by simp)
        · exact ih _ tail _ ht s hs
      · exact ih (m - r) tail t ht
      · split at ht
        · simp only [List.mem_singleton] at ht
          subst term
          exact tail
        · simp at ht

include vir in
private theorem primaryThreeAct_sound (x : V) (wt : μ 1 ω x = (3 : ℂ) • x)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0) (m : ℤ) (rs : List ℤ) :
    μ (m + 1) ω (descendant F ω x rs) =
      ((primaryThreeAct m rs).map (fun (c, word) => (c : ℂ) • descendant F ω x word)).sum := by
  induction rs generalizing m with
  | nil =>
    rw [primaryThreeAct]
    split
    · simp [descendant, show 1 - -m = m + 1 by omega]
    · split
      · subst m
        simpa [descendant] using wt
      · simpa [descendant] using highest m (by omega)
  | cons r rs ih =>
    rw [primaryThreeAct]
    split
    · simp [descendant, show 1 - -m = m + 1 by omega]
    · have h := vir m (-r) (descendant F ω x rs)
      rw [show -r + 1 = 1 - r by omega, ← descendant.eq_2,
        show m + -r + 1 = m - r + 1 by omega, sub_neg_eq_add] at h
      rw [h, ih m, ih (m - r)]
      simp only [List.map_append, List.map_map, List.sum_append, map_list_sum]
      congr 2
      · congr 1
        apply List.map_congr_left
        rintro ⟨c, word⟩ -
        exact map_smul (μ (1 - r) ω) (c : ℂ) (descendant F ω x word)
      · rw [List.smul_sum]
        congr 1
        simp only [List.map_map]
        apply List.map_congr_left
        rintro ⟨c, word⟩ -
        change ((m + r : ℤ) : ℂ) • ((c : ℂ) • descendant F ω x word) =
          (((m + r) * c : ℤ) : ℂ) • descendant F ω x word
        rw [smul_smul, Int.cast_mul]
      · by_cases hr : m = r
        · simp [hr]
        · simp [hr, central, show m + -r ≠ 0 by omega]

private def primaryThreeGram (left right : List ℤ) : ℤ :=
  match left with
  | [] => if right.isEmpty then 1 else 0
  | m :: ms => ((primaryThreeAct m right).map
      (fun (c, word) => c * primaryThreeGram ms word)).sum

include vir virAdj grades in
private theorem primaryThreeGram_pair (a x : V)
    (ha : ∀ m > (0 : ℤ), μ (m + 1) ω a = 0)
    (hx : ∀ m > (0 : ℤ), μ (m + 1) ω x = 0)
    (wt : μ 1 ω x = (3 : ℂ) • x) (left right : List ℤ)
    (positive : ∀ r ∈ right, 0 < r) :
    form a (positiveWord F ω left (descendant F ω x right)) =
      (primaryThreeGram left right : ℂ) * form a x := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => simp [positiveWord, descendant, primaryThreeGram]
    | cons r rs =>
      rw [positiveWord, LinearMap.id_apply, descendant, grades.symmetric.eq a, virAdj,
        ha r (positive r (by simp))]
      simp [primaryThreeGram]
  | cons m ms ih =>
    rw [positiveWord, LinearMap.comp_apply, primaryThreeAct_sound vir x wt hx,
      map_list_sum, map_list_sum, primaryThreeGram, Int.cast_list_sum]
    simp only [List.map_map, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro term ht
    obtain ⟨c, word⟩ := term
    change form a (positiveWord F ω ms ((c : ℂ) • descendant F ω x word)) =
      ((c * primaryThreeGram ms word : ℤ) : ℂ) * form a x
    rw [map_smul, map_smul, smul_eq_mul, ih _ (primaryThreeAct_indices m right positive _ ht),
      Int.cast_mul, mul_assoc]

/-- The partitions of six in Virasoro creation order, including parts equal to one. -/
def levelSixWord (j : Fin 11) : List ℤ :=
  ![[1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1], [2, 2, 1, 1], [2, 2, 2],
    [3, 1, 1, 1], [3, 2, 1], [3, 3], [4, 1, 1], [4, 2], [5, 1], [6]] j

private theorem levelSixWord_spec (j : Fin 11) :
    (levelSixWord j).sum = 6 ∧ ∀ m ∈ levelSixWord j, 0 < m := by
  fin_cases j <;> norm_num [levelSixWord]

/- The dual coefficients satisfy the Gram equations for the Ward functional
at mode five. Each equation is checked against the recurrence. -/
private def levelSixDual (j : Fin 11) : ℚ :=
  ![-107708234497 / 4866921620640000, 109203326621 / 162230720688000,
    -78589980593 / 33798066810000, 191835434 / 253485501075,
    -2449115696627 / 811153603440000, 429798200287 / 67596133620000,
    -2931743591 / 67596133620000, 686559271331 / 67596133620000,
    -255668471521 / 33798066810000, -115658288039 / 6759613362000,
    766185931 / 64500127500] j

set_option maxRecDepth 4096 in
private theorem levelSixDual_gram (j : Fin 11) :
    (∑ i, levelSixDual i * (primaryThreeGram (levelSixWord i) (levelSixWord j) : ℚ)) =
      (wardFactor 3 5 (levelSixWord j) : ℚ) := by
  simp only [← List.sum_ofFn]
  revert j
  decide +kernel

private theorem levelSixDual_ward :
    (∑ i, levelSixDual i * (wardFactor 5 0 (levelSixWord i) : ℚ)) =
      200616744 / 28165055675 := by
  rw [← List.sum_ofFn]
  decide +kernel

include vir grades gradeOne primaryRange translate weightThree virAdj in
private theorem levelSix_descendant_readout (a : P) {s r q z : V}
    (sWeight : μ 1 ω s = (5 : ℂ) • s)
    (sHighest : ∀ m > (0 : ℤ), μ (m + 1) ω s = 0)
    (rHighest : ∀ m > (0 : ℤ), μ (m + 1) ω r = 0)
    (p : Fin 11 → P)
    (split : μ 0 s r = q + (∑ j, descendant F ω (iP (p j)) (levelSixWord j)) + z)
    (orthogonal : ∀ i, form (descendant F ω (iP a) (levelSixWord i)) (q + z) = 0) :
    (∑ j, (wardFactor 3 5 (levelSixWord j) : ℂ) * form (iP a) (iP (p j))) =
      (200616744 / 28165055675 : ℂ) * form (iP a) (μ 6 s r) := by
  have comm (m : ℤ) (_ : 0 < m) (j : ℤ) :=
    primary_commutator (F := F) (h := 5) (translation_mode_of_conformal translate)
      (congrArg (fun t : V →ₗ[ℂ] V => t s) translate.symm) sWeight sHighest m j r
  have ward (i : Fin 11) :
      form (descendant F ω (iP a) (levelSixWord i)) (μ 0 s r) =
        (wardFactor 5 0 (levelSixWord i) : ℂ) * form (iP a) (μ 6 s r) := by
    rw [descendant_adjoint virAdj,
      positiveWord_on_primary_iterate comm rHighest _ (levelSixWord_spec i).2,
      (levelSixWord_spec i).1, add_zero, map_smul, smul_eq_mul]
  have dual (j : Fin 11) :
      (∑ i, (levelSixDual i : ℂ) *
        (primaryThreeGram (levelSixWord i) (levelSixWord j) : ℂ)) =
        (wardFactor 3 5 (levelSixWord j) : ℂ) := by
    exact_mod_cast levelSixDual_gram j
  have scalar :
      (∑ i, (levelSixDual i : ℂ) * (wardFactor 5 0 (levelSixWord i) : ℂ)) =
        (200616744 / 28165055675 : ℂ) := by
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div, Rat.cast_ofNat]
      using congrArg (fun x : ℚ => (x : ℂ)) levelSixDual_ward
  let test := ∑ i, (levelSixDual i : ℂ) • descendant F ω (iP a) (levelSixWord i)
  have test_apply (v : V) :
      form test v = ∑ i, (levelSixDual i : ℂ) * form (descendant F ω (iP a) (levelSixWord i)) v := by
    change form.flip v (∑ i, (levelSixDual i : ℂ) • descendant F ω (iP a) (levelSixWord i)) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  have highest := primary_highest vir grades gradeOne iP primaryRange
  have gram (i j : Fin 11) :
      form (descendant F ω (iP a) (levelSixWord i))
          (descendant F ω (iP (p j)) (levelSixWord j)) =
        (primaryThreeGram (levelSixWord i) (levelSixWord j) : ℂ) * form (iP a) (iP (p j)) := by
    rw [descendant_adjoint virAdj]
    exact primaryThreeGram_pair vir grades virAdj _ _ (highest a) (highest (p j))
      (weightThree (p j)) _ _ (levelSixWord_spec j).2
  have readout (j : Fin 11) :
      form test (descendant F ω (iP (p j)) (levelSixWord j)) =
        (wardFactor 3 5 (levelSixWord j) : ℂ) * form (iP a) (iP (p j)) := by
    rw [test_apply]
    simp_rw [gram, ← mul_assoc, ← Finset.sum_mul, dual]
  have test_orthogonal : form test (q + z) = 0 := by
    rw [test_apply]
    simp only [orthogonal, mul_zero, Finset.sum_const_zero]
  have readout_sum :
      form test (∑ j, descendant F ω (iP (p j)) (levelSixWord j)) =
        ∑ j, (wardFactor 3 5 (levelSixWord j) : ℂ) * form (iP a) (iP (p j)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => readout j)
  calc
    _ = form test (μ 0 s r) := by
      rw [split, map_add, map_add, readout_sum]
      rw [map_add] at test_orthogonal
      linear_combination -test_orthogonal
    _ = (200616744 / 28165055675 : ℂ) * form (iP a) (μ 6 s r) := by
      rw [test_apply]
      simp_rw [ward, ← mul_assoc, ← Finset.sum_mul, scalar]

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  nondegenerate in
/-- For the weight-three family in the weight-nine iterate, the explicit
level-six coefficient multiplies the sphere pairing before the derivative
trace defect. The two other components retain their own Casimir pairings. -/
private theorem cubicTrace_eq_of_weightThree_levelSix
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (a : P) {s r q z : V} (hs : s ∈ G.grade 5) (hr : r ∈ G.grade 5)
    (sWeight : μ 1 ω s = (5 : ℂ) • s)
    (sHighest : ∀ m > (0 : ℤ), μ (m + 1) ω s = 0)
    (rHighest : ∀ m > (0 : ℤ), μ (m + 1) ω r = 0)
    (p : Fin 11 → P)
    (split : μ 0 s r = q + (∑ j, descendant F ω (iP (p j)) (levelSixWord j)) + z)
    (orthogonal : ∀ i, form (descendant F ω (iP a) (levelSixWord i)) (q + z) = 0) :
    cubicTrace (primary_mem_grade_three iP primaryRange a) hs hr =
      G.zeroModeTrace 12 (design.projection (μ (-1) (iP a) (μ 0 s r))) +
      lowerUnshifted (F := F) (iP a) s r (fun h v => G.zeroModeTrace h (design.projection v)) -
      loweringCorrection (primary_mem_grade_three iP primaryRange a) hs hr +
      form (μ 5 (iP a) K) q +
      (-392718750 / 83156711 : ℂ) *
        ((200616744 / 28165055675 : ℂ) * form (iP a) (μ 6 s r)) +
      form (μ 5 (iP a) K) z := by
  have trace := cubicTrace_eq_of_levelSix_decomposition vir grades gradeOne iP
    primaryRange b hB dim hi translate weightThree pairing virAdj adjP nondegenerate
    design a hs hr p (fun _ => 1) levelSixWord
    (fun i => (levelSixWord_spec i).2) (fun i => (levelSixWord_spec i).1)
    (by simpa only [one_smul] using split)
  simp only [one_mul] at trace
  rw [levelSix_descendant_readout vir grades gradeOne iP primaryRange translate weightThree
    virAdj a sWeight sHighest rHighest p split orthogonal] at trace
  exact trace

#print axioms weightTwelve_derivative_defect

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  nondegenerate in
/-- The grade-three cubic trace from a full weight-nine decomposition of `s₀ r`.
The vacuum readout is supplied for the projected top insertion, the lower
unshifted insertions, and the signed torus correction together. The residual
term uses the convention in which the Casimir is the negative of the
repository residual. -/
theorem cubicTrace_eq_of_weightNine_decomposition
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] {J : Type*} [Fintype J]
    (a : P) {s r q vacuum : V} (hs : s ∈ G.grade 5) (hr : r ∈ G.grade 5)
    (sWeight : μ 1 ω s = (5 : ℂ) • s)
    (sHighest : ∀ m > (0 : ℤ), μ (m + 1) ω s = 0)
    (rHighest : ∀ m > (0 : ℤ), μ (m + 1) ω r = 0)
    (qPrimary : q ∈ G.grade 9 ∧ μ 1 ω q = (9 : ℂ) • q ∧
      ∀ m > (0 : ℤ), μ (m + 1) ω q = 0)
    (p : Fin 11 → P) (k : J → ℕ) (x lower : J → V)
    (vacuumLevel : vacuum ∈ descendantLevel F ω F.vacuum 9)
    (lowerWeights : ∀ j, 4 ≤ k j ∧ k j ≤ 8)
    (lowerGrade : ∀ j, x j ∈ G.grade (k j))
    (lowerWeight : ∀ j, μ 1 ω (x j) = (k j : ℂ) • x j)
    (lowerHighest : ∀ j m, 0 < m → μ (m + 1) ω (x j) = 0)
    (lowerAdj : ∀ j (n : ℤ) (u v : V), form (μ n (x j) u) v =
      (-1 : ℂ) ^ k j * form u (μ (2 * (k j : ℤ) - 2 - n) (x j) v))
    (lowerLevel : ∀ j, lower j ∈ descendantLevel F ω (x j) (9 - (k j : ℤ)))
    (split : μ 0 s r =
      q + (∑ j, descendant F ω (iP (p j)) (levelSixWord j)) + (vacuum + ∑ j, lower j))
    (orthogonal : ∀ i, form (descendant F ω (iP a) (levelSixWord i))
      (vacuum + ∑ j, lower j) = 0)
    (vacuumReadout :
      G.zeroModeTrace 12 (design.projection (μ (-1) (iP a) (μ 0 s r))) +
      lowerUnshifted (F := F) (iP a) s r (fun h v => G.zeroModeTrace h (design.projection v)) -
      loweringCorrection (primary_mem_grade_three iP primaryRange a) hs hr =
        (-22836816 / 4376669 : ℂ) * form (iP a) (μ 6 s r)) :
    cubicTrace (primary_mem_grade_three iP primaryRange a) hs hr =
      (-1412352 / 268943 : ℂ) * form (iP a) (μ 6 s r) +
      form (-K) (μ (-1) (iP a) q) := by
  have q_orthogonal (i : Fin 11) : form (descendant F ω (iP a) (levelSixWord i)) q = 0 := by
    rw [descendant_adjoint virAdj]
    have spec := levelSixWord_spec i
    generalize levelSixWord i = word at spec ⊢
    cases word with
    | nil => simp at spec
    | cons m tail =>
      rw [positiveWord, LinearMap.comp_apply, qPrimary.2.2 m (spec.2 m (by simp)),
        map_zero, map_zero]
  have trace := cubicTrace_eq_of_weightThree_levelSix vir grades gradeOne iP primaryRange
    b hB dim hi translate weightThree pairing virAdj adjP nondegenerate design
    a hs hr sWeight sHighest rHighest p split
    (fun i => by rw [map_add, q_orthogonal i, orthogonal i, add_zero])
  have vacuum_zero := casimir_mode_five_eq_zero_on_vacuum_level vir grades gradeOne iP
    primaryRange b hB dim hi translate weightThree pairing virAdj adjP nondegenerate design
    a vacuum vacuumLevel
  have remainder_zero : form (μ 5 (iP a) K) (vacuum + ∑ j, lower j) = 0 := by
    rw [map_add, map_sum, vacuum_zero, zero_add]
    apply Finset.sum_eq_zero
    intro j _
    exact casimir_mode_five_eq_zero_on_mixed_level vir grades gradeOne iP primaryRange
      b hB dim hi translate weightThree pairing virAdj adjP nondegenerate design
      (lowerWeights j).1 (lowerWeights j).2 a (lowerGrade j) (lowerWeight j)
      (lowerHighest j) (lowerAdj j) (lower j) (lowerLevel j)
  have q_pair : form (μ 5 (iP a) K) q = form (-K) (μ (-1) (iP a) q) := by
    simp only [adjP, show (4 : ℤ) - 5 = -1 by decide, map_neg, LinearMap.neg_apply]
  rw [trace, vacuumReadout, remainder_zero, add_zero, q_pair]
  ring

#print axioms cubicTrace_eq_of_weightNine_decomposition

end CasimirReduction

end D5.S3.VertexAlgebra.StateField.C48WeightNinePrimaryTrace
