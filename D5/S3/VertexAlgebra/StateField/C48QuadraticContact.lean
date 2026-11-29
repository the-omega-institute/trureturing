/- GID: D5/S3/VertexAlgebra/StateField/C48QuadraticContact
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The first three ordinary trace coefficients of the diagonal quadratic contact. -/

import D5.S3.VertexAlgebra.StateField.C48Character
import D5.S3.VertexAlgebra.StateField.C48PrimaryTripleTrace
import D5.S3.VertexAlgebra.StateField.C48MixedPrimaryCovariance
import Mathlib.RingTheory.PowerSeries.Log

/-! The diagonal Zhu contact uses the ordinary modes weighted by the coefficients
of `(1 + X)^3 log(1 + X)`. Its first three coefficients follow from skew symmetry
on the conformal line and positive Virasoro Ward recursion. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48QuadraticContact

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades trace_of_span_singleton)
open C48PrimaryGradeThree (VirasoroRelations mode_two_conformal)
open C48MixedPrimaryCovariance.WardData (grade_two_zero_mode_coordinate)
open C48PrimaryTripleTrace (rightNested_vacuum_ward tripleWardFactor)
open C48VacuumWard (positiveWord central)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)
open scoped BigOperators

private def logCoeff (n : ℕ) : ℚ :=
  if n = 0 then 0 else (-1 : ℚ) ^ (n + 1) / n

/-- The ordinary mode coefficient in the weight-four bracket mode of index one. -/
def bracketOneCoeff (n : ℕ) : ℚ :=
  ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, ((3 : ℕ).choose a.1 : ℚ) * logCoeff a.2

theorem bracketOneCoeff_eq (n : ℕ) :
    bracketOneCoeff n =
      PowerSeries.coeff n (((1 + PowerSeries.X : PowerSeries ℚ) ^ 3) * PowerSeries.log ℚ) := by
  rw [bracketOneCoeff, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  have binomial : PowerSeries.coeff i ((1 + PowerSeries.X : PowerSeries ℚ) ^ 3) =
      ((3 : ℕ).choose i : ℚ) := by
    have hp : (1 + PowerSeries.X : PowerSeries ℚ) ^ 3 =
        (((1 : Polynomial ℚ) + Polynomial.X) ^ 3).toPowerSeries := by simp
    rw [hp, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  rw [binomial]
  simp [logCoeff]

private def contactPairs : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 9).product (Finset.Icc 1 9)).filter fun a => a.1 + a.2 ≤ 10

private def insertionWeight (a : ℕ × ℕ) : ℤ := 10 - (a.1 : ℤ) - (a.2 : ℤ)

private theorem pair_bounds {a : ℕ × ℕ} (ha : a ∈ contactPairs) :
    1 ≤ a.1 ∧ 1 ≤ a.2 ∧ 0 ≤ insertionWeight a := by
  have ⟨hab, ht⟩ := Finset.mem_filter.mp ha
  have ⟨hp, hq⟩ := Finset.mem_product.mp hab
  exact ⟨(Finset.mem_Icc.mp hp).1, (Finset.mem_Icc.mp hq).1, by unfold insertionWeight; omega⟩

private def vacuumScalar (a : ℕ × ℕ) : ℚ :=
  if insertionWeight a = 0 then tripleWardFactor a.2 a.1 [] else 0

private def conformalScalar (a : ℕ × ℕ) : ℚ :=
  let h := insertionWeight a
  if h = 0 then tripleWardFactor a.2 a.1 []
  else if h = 1 then 0
  else if h = 2 then (tripleWardFactor a.2 a.1 [2] : ℚ) / 12
  else (-1 : ℚ) ^ h * (tripleWardFactor a.2 a.1 [h - 2, 2] : ℚ) / 24

private def weightedScalar (readout : ℕ × ℕ → ℚ) : ℚ :=
  (3 / 2 : ℚ) * ∑ a ∈ contactPairs,
    bracketOneCoeff a.1 * bracketOneCoeff a.2 * readout a

set_option maxRecDepth 4096 in
private theorem vacuum_certificate : weightedScalar vacuumScalar = 1 / 240 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem conformal_certificate : weightedScalar conformalScalar = -7 / 120 := by
  decide +kernel

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {F : StateFieldVertexAlgebra V} (G : Grading F) {ω : V}
variable {form : BilinForm ℂ V}

local notation "μ" => modesOfStateField F.stateField

variable (F) in
private def insertion (x : V) (a : ℕ × ℕ) : V := μ a.2 x (μ a.1 x x)

/-- The coefficient at grade `n` of the diagonal quadratic contact, with the
factor `3/2` included and the Laurent shift removed. -/
def quadraticContactTrace (x : V) (n : ℤ) : ℂ :=
  (3 / 2 : ℂ) * ∑ a ∈ contactPairs,
    (bracketOneCoeff a.1 : ℂ) * (bracketOneCoeff a.2 : ℂ) *
      G.zeroModeTraceAt n (insertionWeight a) (insertion F x a)

/-- The contact series indexed by nonnegative grade, representing `q² C₂`. -/
def quadraticContactSeries (x : V) : PowerSeries ℂ :=
  PowerSeries.mk fun n : ℕ => quadraticContactTrace G x n

variable {G}

private theorem insertion_mem {x : V} (hx : x ∈ G.grade 4) (a : ℕ × ℕ) :
    insertion F x a ∈ G.grade (insertionWeight a) := by
  have mem := G.mode_mem hx (G.mode_mem hx hx (a.1 : ℤ)) (a.2 : ℤ)
  simpa only [insertion, show (4 : ℤ) + (4 + 4 - (a.1 : ℤ) - 1) - (a.2 : ℤ) - 1 =
    insertionWeight a by unfold insertionWeight; omega] using mem

/-- The vacuum trace is the normalized vacuum coordinate at weight zero. -/
theorem trace_vacuum (grades : LowerGrades G ω form) {h : ℤ} {v : V}
    (hv : v ∈ G.grade h) (hh : 0 ≤ h) :
    G.zeroModeTraceAt 0 h v = if h = 0 then form F.vacuum v else 0 := by
  rw [G.zeroModeTraceAt_eq _ hv,
    trace_of_span_singleton grades.vacuum_span form (by rw [grades.vacuum_norm]; norm_num)]
  change form (μ (h + 0 - 0 - 1) v F.vacuum) F.vacuum / form F.vacuum F.vacuum = _
  rw [add_sub_cancel_right, grades.vacuum_norm, div_one]
  split_ifs with hzero
  · subst h
    rw [show (0 : ℤ) - 1 = -1 by decide, show μ (-1) v F.vacuum = v from F.creation v,
      grades.symmetric.eq v]
  · simp only [show μ (h - 1) v F.vacuum = 0 from F.creativity v _ (by omega),
      map_zero, LinearMap.zero_apply]

/-- The trace on the zero grade-one space vanishes. -/
theorem trace_grade_one (gradeOne : G.grade 1 = ⊥) {h : ℤ} {v : V}
    (hv : v ∈ G.grade h) : G.zeroModeTraceAt 1 h v = 0 := by
  have : Subsingleton (G.grade 1) := gradeOne ▸ inferInstanceAs (Subsingleton (⊥ : Submodule ℂ V))
  rw [G.zeroModeTraceAt_eq _ hv,
    Subsingleton.elim (G.modeBlock hv 1 1) 0, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- At weight zero the trace on the conformal line is the vacuum coordinate. -/
theorem trace_conformal_vacuum (grades : LowerGrades G ω form) {v : V}
    (hv : v ∈ G.grade 0) :
    G.zeroModeTraceAt 2 0 v = form F.vacuum v := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((le_of_eq grades.vacuum_span) hv)
  simp only [← hc, map_smul, grades.vacuum_norm, smul_eq_mul, mul_one]
  have vacMem : F.vacuum ∈ G.grade 0 := grades.vacuum_span ▸ Submodule.mem_span_singleton_self _
  have vacBlock : G.modeBlock vacMem 2 2 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (VertexOperator.ncoeff (F.stateField F.vacuum) (-1)) (x : V) = x
    rw [F.vacuum_field, FieldNormalProduct.identityField, VertexOperator.ncoeff_of_coeff]
    simp
  rw [G.zeroModeTraceAt_eq _ vacMem, vacBlock]
  have hω : ω ≠ 0 := by
    intro hz
    have hn := grades.conformal_norm
    simp [hz] at hn
  have : FiniteDimensional ℂ (G.grade 2) :=
    grades.conformal_span ▸ FiniteDimensional.span_singleton ℂ ω
  have dim : Module.finrank ℂ (G.grade 2) = 1 := by
    rw [grades.conformal_span, finrank_span_singleton hω]
  rw [LinearMap.trace_id, dim, Nat.cast_one, mul_one]

/-- At weight two the trace on the conformal line is the normalized Ward readout. -/
theorem trace_conformal_weight_two (grades : LowerGrades G ω form)
    (vir : VirasoroRelations F ω) {v : V} (hv : v ∈ G.grade 2) :
    G.zeroModeTraceAt 2 2 v = form F.vacuum (μ 3 ω v) / 12 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((le_of_eq grades.conformal_span) hv)
  have conformalMem : ω ∈ G.grade 2 :=
    grades.conformal_span ▸ Submodule.mem_span_singleton_self _
  have L0 : μ 1 ω ω = (2 : ℂ) • ω := by
    have create : μ (-1) ω F.vacuum = ω := F.creation ω
    have kill : μ 1 ω F.vacuum = 0 := F.creativity ω 1 (by decide)
    simpa [central, create, kill] using vir 0 (-2) F.vacuum
  rw [← hc, map_smul, G.zeroModeTraceAt_eq _ conformalMem,
    trace_of_span_singleton grades.conformal_span form (by rw [grades.conformal_norm]; norm_num)]
  change c • (form (μ 1 ω ω) ω / form ω ω) = _
  rw [L0, form.map_smul₂, grades.conformal_norm]
  simp only [map_smul, mode_two_conformal vir, grades.vacuum_norm, smul_eq_mul]
  ring

variable (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
variable (vir : VirasoroRelations F ω)
variable (translate : F.translation = modesOfStateField F.stateField 0 ω)
variable (virAdj : ∀ (r : ℤ) (u v : V),
  form (modesOfStateField F.stateField (1 - r) ω u) v =
    form u (modesOfStateField F.stateField (r + 1) ω v))
variable {x : V} (hx : x ∈ G.grade 4)
variable (weightX : modesOfStateField F.stateField 1 ω x = (4 : ℂ) • x)
variable (highestX : ∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω x = 0)
variable (adjX : ∀ (j : ℤ) (u v : V),
  form (modesOfStateField F.stateField j x u) v =
    form u (modesOfStateField F.stateField (6 - j) x v))

set_option maxHeartbeats 1000000 in
-- Elaborating the four homogeneous readouts requires extra heartbeats.
include grades gradeOne vir translate virAdj hx weightX highestX adjX in
/-- The actual ordinary restricted traces in the diagonal quadratic contact
have initial coefficients `C/240`, `0` and `-7*C/120`, where `C = (x₃ x,x)`. -/
theorem quadraticContact_initial_coefficients :
    (quadraticContactSeries G x).coeff 0 = form (μ 3 x x) x / 240 ∧
    (quadraticContactSeries G x).coeff 1 = 0 ∧
    (quadraticContactSeries G x).coeff 2 = -7 * form (μ 3 x x) x / 120 := by
  let C := form (μ 3 x x) x
  have ward (a : ℕ × ℕ) (rs : List ℤ)
      (positive : ∀ r ∈ rs, 0 < r) (hs : rs.sum = insertionWeight a) :
      form F.vacuum (positiveWord F ω rs (insertion F x a)) =
        (tripleWardFactor a.2 a.1 rs : ℂ) * C := by
    have total : rs.sum + (a.2 : ℤ) + (a.1 : ℤ) = 10 := by
      unfold insertionWeight at hs
      omega
    have hq : -1 ≤ (a.1 : ℤ) := by omega
    exact rightNested_vacuum_ward (F := F) (ω := ω) (form := form)
      (e := x) (f := x) (g := x) translate virAdj
      weightX highestX weightX highestX highestX adjX adjX
      grades.symmetric rs positive a.2 a.1 hq total
  have rowZero (a : ℕ × ℕ) (ha : a ∈ contactPairs) :
      G.zeroModeTraceAt 0 (insertionWeight a) (insertion F x a) = (vacuumScalar a : ℂ) * C := by
    rw [trace_vacuum grades (insertion_mem hx a) (pair_bounds ha).2.2, vacuumScalar]
    split_ifs with hz
    · simpa [positiveWord] using ward a [] (by simp) (by simp [hz])
    · simp
  have rowTwo (a : ℕ × ℕ) (ha : a ∈ contactPairs) :
      G.zeroModeTraceAt 2 (insertionWeight a) (insertion F x a) = (conformalScalar a : ℂ) * C := by
    have mem := insertion_mem hx a
    dsimp only [conformalScalar]
    split_ifs with h0 h1 h2
    · rw [h0] at mem ⊢
      rw [trace_conformal_vacuum grades mem]
      simpa [positiveWord] using ward a [] (by simp) (by simp [h0])
    · have hz : insertion F x a = 0 := by rwa [h1, gradeOne, Submodule.mem_bot] at mem
      simp [hz]
    · rw [h2] at mem ⊢
      rw [trace_conformal_weight_two grades vir mem]
      have eq := ward a [2] (by simp) (by simp [h2])
      simp only [positiveWord, LinearMap.comp_apply, LinearMap.id_apply,
        show (2 : ℤ) + 1 = 3 by decide] at eq
      rw [eq]
      push_cast
      ring
    · have hlarge : 3 ≤ insertionWeight a := by have := (pair_bounds ha).2.2; omega
      have skewRead := grade_two_zero_mode_coordinate (F := F) (G := G) (ω := ω)
        (form := form) mem grades gradeOne virAdj
      rw [G.zeroModeTraceAt_eq _ mem, skewRead]
      have eq := ward a [insertionWeight a - 2, 2]
        (by
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> omega)
        (by simp)
      simp only [positiveWord, LinearMap.comp_apply, LinearMap.id_apply,
        show (2 : ℤ) + 1 = 3 by decide,
        show insertionWeight a - 2 + 1 = insertionWeight a - 1 by omega] at eq
      rw [eq]
      push_cast
      ring
  have combine (n : ℤ) (readout : ℕ × ℕ → ℚ)
      (rows : ∀ a ∈ contactPairs, G.zeroModeTraceAt n (insertionWeight a) (insertion F x a) =
        (readout a : ℂ) * C) :
      quadraticContactTrace G x n = (weightedScalar readout : ℂ) * C := by
    unfold quadraticContactTrace weightedScalar
    push_cast
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [rows a ha]
    ring
  simp only [quadraticContactSeries, PowerSeries.coeff_mk, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [combine 0 vacuumScalar rowZero, vacuum_certificate]
    push_cast
    dsimp [C]
    ring
  · unfold quadraticContactTrace
    rw [Finset.sum_eq_zero (fun a _ => by
      rw [trace_grade_one gradeOne (insertion_mem hx a), mul_zero]), mul_zero]
  · rw [combine 2 conformalScalar rowTwo, conformal_certificate]
    push_cast
    dsimp [C]
    ring

open C48Character (quadraticContactNumerator quadraticContactNumerator_prefix
  normalizedDelta_sq_prefix)
open UpperHalfPlane ModularForm
open scoped MatrixGroups

include grades gradeOne vir translate virAdj hx weightX highestX adjX in
/-- Given the period-one expansion of the regularized quadratic contact, Sturm
identifies its weight-32 form with the explicit Eisenstein-discriminant numerator. -/
theorem quadraticContact_modular_identification (f : ModularForm 𝒮ℒ 32)
    (regularized : qExpansion 1 f =
      (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 * quadraticContactSeries G x) :
    f = (form (μ 3 x x) x / 240) • quadraticContactNumerator := by
  let C := form (μ 3 x x) x
  change f = (C / 240) • quadraticContactNumerator
  obtain ⟨h0, h1, h2⟩ :=
    quadraticContact_initial_coefficients grades gradeOne vir translate virAdj hx weightX highestX adjX
  have scaledExpansion :
      qExpansion 1 ((C / 240) • quadraticContactNumerator : ModularForm 𝒮ℒ 32) =
        (C / 240) • qExpansion 1 quadraticContactNumerator :=
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (C / 240)
      quadraticContactNumerator
  apply sub_eq_zero.mp
  apply ModularForm.sturm_bound_levelOne
  have order : (↑(3 : ℕ) : ℕ∞) ≤
      (qExpansion 1 (f - (C / 240) • quadraticContactNumerator)).order := by
    apply PowerSeries.nat_le_order_iff.mpr
    intro n hn
    let expansion := ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL 32
    change (expansion (f - (C / 240) • quadraticContactNumerator)).coeff n = 0
    rw [map_sub, map_sub, ModularForm.qExpansionAddHom_apply, regularized,
      ModularForm.qExpansionAddHom_apply, scaledExpansion, PowerSeries.coeff_smul,
      quadraticContactNumerator_prefix n hn, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have deltaCoeff (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :=
      normalizedDelta_sq_prefix i (by have := Finset.mem_range.mp hi; omega)
    rw [Finset.sum_congr rfl fun i hi => by rw [deltaCoeff i hi]]
    interval_cases n <;>
      norm_num [Finset.sum_range_succ, h0, h1, h2, C, smul_eq_mul] <;> ring
  exact lt_of_lt_of_le (by decide) order

run_cmd do
  for name in [``bracketOneCoeff_eq, ``quadraticContact_initial_coefficients,
      ``quadraticContact_modular_identification] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun axiomName =>
        [``propext, ``Classical.choice, ``Quot.sound].contains axiomName) do
      throwError "Unexpected axiom closure for {name}: {axioms}"
    Lean.logInfo m!"{name} depends on axioms: {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48QuadraticContact
