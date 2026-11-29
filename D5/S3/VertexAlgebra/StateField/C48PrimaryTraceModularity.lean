/- GID: D5/S3/VertexAlgebra/StateField/C48PrimaryTraceModularity
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Discriminant division for the c=48 primary trace at weights twelve and fourteen. -/

import D5.S3.VertexAlgebra.StateField.C48Character
import D5.S3.VertexAlgebra.StateField.C48StrongGeneration
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.RingTheory.PowerSeries.Trunc

/-! At central charge 48 the torus trace is the shifted series `S`, whose
coefficient at `i` is the ordinary trace in grade `i + 2`. When grades zero
and one have zero trace, the ordinary series is `T = X² * S`. The
regularized expansion is `Δ² * S = (Δ/q)² * T`. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48PrimaryTraceModularity

open UpperHalfPlane ModularForm PowerSeries
open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open BorcherdsPermutations (modesOfStateField)
open C48PrimaryGradeThree (VirasoroRelations primary splitOfRange)
open C48LowerPairTrace (LowerGrades)
open C48CasimirTrace (casimir projectedZeroModeAt trace_eq_primary_of_highest)
open C48StrongGeneration (virasoroSpan lowWeightWordSpan)
open C48VacuumWard (descendantLevel)
open LinearMap (BilinForm)
open scoped MatrixGroups

local notation "Δq" => qExpansion 1 ModularForm.discriminant
local notation "Δ₀" => PowerSeries.divXPowOrder Δq

private theorem divide_discriminant {k : ℤ} (f : ModularForm 𝒮ℒ k) (n : ℕ)
    (horder : (↑(n + 1) : ℕ∞) ≤ (qExpansion 1 f).order) :
    ∃ g : ModularForm 𝒮ℒ (k - 12), qExpansion 1 f = Δq * qExpansion 1 g ∧
      (n : ℕ∞) ≤ (qExpansion 1 g).order := by
  have hcusp : (qExpansion 1 f).coeff 0 = 0 :=
    coeff_of_lt_order 0 (lt_of_lt_of_le (by exact_mod_cast Nat.zero_lt_succ n) horder)
  let g := CuspForm.discriminantEquiv (ModularForm.toCuspForm f hcusp)
  have hfactor : qExpansion 1 f = Δq * qExpansion 1 g :=
    ModularForm.qExpansion_eq_qExpansion_discriminant_mul f hcusp
  refine ⟨g, hfactor, (ENat.add_le_add_iff_left (ENat.natCast_ne_top 1)).mp ?_⟩
  rw [hfactor, PowerSeries.order_mul, ModularForm.discriminant_qExpansion_order] at horder
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using horder

private theorem shifted_trace_after_two_divisions {k : ℤ} {S : PowerSeries ℂ}
    (f : ModularForm 𝒮ℒ k) (regularized : qExpansion 1 f = Δq ^ 2 * S)
    (h₀ : S.coeff 0 = 0) :
    ∃ g : ModularForm 𝒮ℒ (k - 12 - 12), S = qExpansion 1 g ∧
      (1 : ℕ∞) ≤ (qExpansion 1 g).order := by
  have hS : (↑(1 : ℕ) : ℕ∞) ≤ S.order := by
    apply PowerSeries.nat_le_order_iff.mpr
    intro n hn
    have hn₀ : n = 0 := by omega
    simpa only [hn₀] using h₀
  have hf : (↑(2 + 1 : ℕ) : ℕ∞) ≤ (qExpansion 1 f).order := by
    rw [regularized, pow_two, PowerSeries.order_mul, PowerSeries.order_mul,
      ModularForm.discriminant_qExpansion_order]
    calc
      (↑(2 + 1 : ℕ) : ℕ∞) = (1 + 1) + (↑(1 : ℕ) : ℕ∞) := by
        exact_mod_cast (show 2 + 1 = (1 + 1) + (1 : ℕ) from rfl)
      _ ≤ (1 + 1) + S.order := by gcongr
  obtain ⟨g₁, hg₁, h₁⟩ := divide_discriminant f 2 hf
  obtain ⟨g, hg, horder⟩ := divide_discriminant g₁ 1 h₁
  have hnz : Δq ≠ 0 := by
    intro hz
    have h := ModularForm.discriminant_qExpansion_coeff_one
    rw [hz, map_zero] at h
    exact zero_ne_one h
  refine ⟨g, ?_, horder⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hnz)
  calc
    Δq ^ 2 * S = qExpansion 1 f := regularized.symm
    _ = Δq * (Δq * qExpansion 1 g) := by rw [hg₁, hg]
    _ = Δq ^ 2 * qExpansion 1 g := by rw [pow_two, mul_assoc]

/-- For insertion weight twelve, the shifted trace is the discriminant times
the grade-three trace. The grade-four trace is minus twenty-four times it. -/
theorem trace_series_twelve_of_delta_sq {S : PowerSeries ℂ} (f : ModularForm 𝒮ℒ 36)
    (regularized : qExpansion 1 f = Δq ^ 2 * S) (h₀ : S.coeff 0 = 0) :
    S = S.coeff 1 • Δq ∧ S.coeff 2 = -24 * S.coeff 1 := by
  obtain ⟨g, hS, horder⟩ := shifted_trace_after_two_divisions f regularized h₀
  have hcusp : (qExpansion 1 g).coeff 0 = 0 :=
    coeff_of_lt_order 0 (lt_of_lt_of_le (by decide) horder)
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve
    (ModularForm.toCuspForm g hcusp)
  have hg : qExpansion 1 g = c • Δq := by
    have h := congrArg (fun u : CuspForm 𝒮ℒ 12 => qExpansion 1 (u : ℍ → ℂ)) hc
    change qExpansion 1 (c • (CuspForm.discriminant : ModularForm 𝒮ℒ 12)) = qExpansion 1 g at h
    exact h.symm.trans (ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c _)
  rw [hg] at hS
  have hc₁ : S.coeff 1 = c := by
    have h := congrArg (PowerSeries.coeff (R := ℂ) 1) hS
    simpa only [PowerSeries.coeff_smul, ModularForm.discriminant_qExpansion_coeff_one,
      smul_eq_mul, mul_one] using h
  refine ⟨hc₁ ▸ hS, ?_⟩
  have h := congrArg (PowerSeries.coeff (R := ℂ) 2) hS
  rw [PowerSeries.coeff_smul, D5.S3.Arith.ModularForms.discriminantCoefficient_correct,
    show D5.S3.Arith.ModularForms.discriminantCoefficient 2 = -24 by decide] at h
  push_cast at h
  rw [hc₁, h, smul_eq_mul, mul_comm]

/-- Three discriminant divisions take the regularized weight-38 form to
weight two, so the shifted trace of insertion weight fourteen vanishes. -/
theorem trace_series_fourteen_of_delta_sq {S : PowerSeries ℂ} (f : ModularForm 𝒮ℒ 38)
    (regularized : qExpansion 1 f = Δq ^ 2 * S) (h₀ : S.coeff 0 = 0) : S = 0 := by
  obtain ⟨g, hS, horder⟩ := shifted_trace_after_two_divisions f regularized h₀
  obtain ⟨u, hu, _⟩ := divide_discriminant g 0 horder
  have hzero : u = 0 := (rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero) u
  have hexp : qExpansion 1 u = 0 := by
    rw [hzero]
    exact qExpansion_zero 1
  rw [hS, hu, hexp, mul_zero]

/-- Recover the ordinary trace from the series starting in grade two. -/
theorem ordinary_trace_eq_X_sq_mul_shifted {T : PowerSeries ℂ}
    (lower : ∀ n < 2, T.coeff n = 0) :
    T = PowerSeries.X ^ 2 * PowerSeries.mk (fun i => T.coeff (i + 2)) := by
  have htrunc : T.trunc 2 = 0 := by
    ext n
    by_cases hn : n < 2
    · simp [PowerSeries.coeff_trunc, hn, lower n hn]
    · simp [PowerSeries.coeff_trunc, hn]
  simpa [htrunc] using PowerSeries.eq_X_pow_mul_shift_add_trunc 2 T

private theorem shifted_trace_regularization {T S : PowerSeries ℂ}
    (hT : T = PowerSeries.X ^ 2 * S) : Δ₀ ^ 2 * T = Δq ^ 2 * S := by
  have hΔ : (PowerSeries.X : PowerSeries ℂ) * Δ₀ = Δq := by
    simpa [ModularForm.discriminant_qExpansion_order] using
      (PowerSeries.X_pow_order_mul_divXPowOrder (f := Δq))
  calc
    Δ₀ ^ 2 * T = (PowerSeries.X * Δ₀) ^ 2 * S := by
      rw [hT, mul_pow]
      ring
    _ = Δq ^ 2 * S := by rw [hΔ]

/-- The ordinary weight-twelve trace is the grade-three trace times
`X² * Δ`, and the grade-four trace is minus twenty-four times it. -/
theorem ordinary_trace_series_twelve {T : PowerSeries ℂ} (f : ModularForm 𝒮ℒ 36)
    (regularized : qExpansion 1 f = Δ₀ ^ 2 * T) (lower : ∀ n < 3, T.coeff n = 0) :
    T = T.coeff 3 • (PowerSeries.X ^ 2 * Δq) ∧ T.coeff 4 = -24 * T.coeff 3 := by
  let S := PowerSeries.mk (fun i => T.coeff (i + 2))
  have hT : T = PowerSeries.X ^ 2 * S :=
    ordinary_trace_eq_X_sq_mul_shifted (fun n hn => lower n (by omega))
  obtain ⟨hS, h₂⟩ := trace_series_twelve_of_delta_sq f
    (regularized.trans (shifted_trace_regularization hT)) (by simpa [S] using lower 2 (by decide))
  constructor
  · calc
      T = PowerSeries.X ^ 2 * S := hT
      _ = T.coeff 3 • (PowerSeries.X ^ 2 * Δq) := by
        rw [hS, mul_smul_comm]
        simp only [S, PowerSeries.coeff_mk]
  · simpa [S] using h₂

/-- Every coefficient of the ordinary weight-fourteen trace vanishes. -/
theorem ordinary_trace_series_fourteen_zero {T : PowerSeries ℂ} (f : ModularForm 𝒮ℒ 38)
    (regularized : qExpansion 1 f = Δ₀ ^ 2 * T) (lower : ∀ n < 3, T.coeff n = 0) :
    T = 0 := by
  let S := PowerSeries.mk (fun i => T.coeff (i + 2))
  have hT : T = PowerSeries.X ^ 2 * S :=
    ordinary_trace_eq_X_sq_mul_shifted (fun n hn => lower n (by omega))
  have hS := trace_series_fourteen_of_delta_sq f
    (regularized.trans (shifted_trace_regularization hT)) (by simpa [S] using lower 2 (by decide))
  rw [hT, hS, mul_zero]

/-- A weight-fourteen primary has zero ordinary grade-three trace whenever
the actual graded trace series admits the indicated regularized modular form. -/
theorem primary_zeroModeTrace_fourteen_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {F : StateFieldVertexAlgebra V} {G : Grading F} {ω v : V} (hv : v ∈ G.grade 14)
    (vacuumSpan : G.grade 0 = Submodule.span ℂ {F.vacuum}) (gradeOne : G.grade 1 = ⊥)
    (conformalSpan : G.grade 2 = Submodule.span ℂ {ω})
    (highest : ∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω v = 0)
    (f : ModularForm 𝒮ℒ 38)
    (regularized : qExpansion 1 f = Δ₀ ^ 2 *
      PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) 14 v)) :
    G.zeroModeTrace 14 v = 0 := by
  have lower := C48Character.primary_ordinary_trace_zero_below_three hv (by decide)
    vacuumSpan gradeOne conformalSpan highest
  have hT := ordinary_trace_series_fourteen_zero f regularized
    (fun n hn => by simpa only [PowerSeries.coeff_mk] using lower n hn)
  simpa only [Grading.zeroModeTrace, PowerSeries.coeff_mk, map_zero,
    show ((3 : ℕ) : ℤ) = 3 by decide] using congrArg (PowerSeries.coeff (R := ℂ) 3) hT

section StrongGeneration

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
variable {form : BilinForm ℂ V} {s : BilinForm ℂ P}

local notation "μ" => modesOfStateField F.stateField
local notation "L" => fun (r : ℤ) => μ (r + 1) ω

/-- The weight-fourteen primary pairing separates primaries. By Virasoro
adjointness they are orthogonal to the negative Virasoro span, so the given
splitting extends vanishing against primaries to the whole grade. -/
theorem weightFourteen_primary_separates
    (formSymm : form.IsSymm)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (L r y))
    (nondegenerate : (form.restrict (G.grade 14)).Nondegenerate)
    (split : ∀ x ∈ G.grade 14, ∃ y ∈ G.grade 14,
      (∀ r > (0 : ℤ), L r y = 0) ∧ x - y ∈ virasoroSpan G ω 14)
    {z : V} (hz : z ∈ G.grade 14) (highest : ∀ r > (0 : ℤ), L r z = 0)
    (primaryPair : ∀ v ∈ G.grade 14, (∀ r > (0 : ℤ), L r v = 0) → form z v = 0) :
    z = 0 := by
  have desc : virasoroSpan G ω 14 ≤ LinearMap.ker (form z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, v, rfl⟩
    change form z (μ ((k : ℤ) - 14 + 1) ω (v : V)) = 0
    let r : ℤ := 14 - (k : ℤ)
    have hr : 0 < r := by dsimp [r]; omega
    have index : (k : ℤ) - 14 + 1 = 1 - r := by dsimp [r]; omega
    rw [index, formSymm.eq z _, virAdj r, highest r hr, map_zero]
  have hz' : (⟨z, hz⟩ : G.grade 14) = 0 := nondegenerate.1 _ (fun x => by
    obtain ⟨y, hy, hyHighest, hdesc⟩ := split x x.property
    change form z (x : V) = 0
    have hpair : form z ((x : V) - y) = 0 := LinearMap.mem_ker.mp (desc hdesc)
    calc
      form z (x : V) = form z (((x : V) - y) + y) := by rw [sub_add_cancel]
      _ = 0 := by rw [map_add, hpair, primaryPair y hy hyHighest, add_zero])
  exact congrArg Subtype.val hz'

/-- Regularized level-one modularity annihilates the compressed weight-fourteen
trace because projection preserves the actual grade-three trace of a primary. -/
theorem projected_zeroModeTrace_fourteen_zero [FiniteDimensional ℂ P]
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (iP : P →ₗ[ℂ] V) (hi : Function.Injective iP)
    (primaryRange : iP.range = (primary G ω form).map (G.grade 3).subtype)
    (translate : F.translation = μ 0 ω)
    {v : V} (hv : v ∈ G.grade 14) (highest : ∀ r > (0 : ℤ), L r v = 0)
    (f : ModularForm 𝒮ℒ 38)
    (regularized : qExpansion 1 f = Δ₀ ^ 2 *
      PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) 14 v)) :
    LinearMap.trace ℂ P (projectedZeroModeAt (splitOfRange vir grades iP hi primaryRange).val hv) =
      0 := by
  rw [← trace_eq_primary_of_highest vir grades gradeOne iP hi primaryRange translate hv
    (by decide) highest, ← G.zeroModeTrace_eq hv]
  exact primary_zeroModeTrace_fourteen_zero hv grades.vacuum_span gradeOne
    grades.conformal_span highest f regularized

/-- With regularized level-one modularity at weight fourteen, the structural
graded hypotheses and the weight-eleven vacuum Casimir give strong generation
by states of weight at most six. -/
theorem lowWeightWordSpan_eq_top_of_regularized_modularity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (iP : P →ₗ[ℂ] V) (hi : Function.Injective iP)
    (primaryRange : iP.range = (primary G ω form).map (G.grade 3).subtype)
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (dim : Fintype.card ι = 42987519)
    (translate : F.translation = μ 0 ω)
    (weightThree : ∀ a : P, μ 1 ω (iP a) = (3 : ℂ) • iP a)
    (pairing : ∀ a d : P, form (iP a) (iP d) = s a d)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (L r y))
    (adjP : ∀ (a : P) (j : ℤ) (x y : V),
      form (μ j (iP a) x) y = -form x (μ (4 - j) (iP a) y))
    (eleven : casimir F 11 iP b hs ∈ descendantLevel F ω F.vacuum 11)
    (energy : ∀ (n : ℕ) {x : V}, x ∈ G.grade n → μ 1 ω x = (n : ℂ) • x)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (nondegenerate : ∀ n : ℕ, (form.restrict (G.grade n)).Nondegenerate)
    (split : ∀ p : ℕ, 7 ≤ p → ∀ x ∈ G.grade p, ∃ y ∈ G.grade p,
      (∀ r > (0 : ℤ), L r y = 0) ∧ x - y ∈ virasoroSpan G ω p)
    (exhaustive : (⨆ k : ℤ, G.grade k) = ⊤)
    (regularized : ∀ v ∈ G.grade 14, (∀ r > (0 : ℤ), L r v = 0) →
      ∃ f : ModularForm 𝒮ℒ 38, qExpansion 1 f = Δ₀ ^ 2 *
        PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) 14 v)) :
    lowWeightWordSpan G = ⊤ := by
  let _ := b.finiteDimensional_of_finite
  refine C48StrongGeneration.lowWeightWordSpan_eq_top vir grades gradeOne iP hi primaryRange
    b hs dim translate weightThree pairing virAdj adjP eleven ?_ ?_ energy nondegenerate split
    exhaustive
  · intro z hz highest primaryPair
    exact weightFourteen_primary_separates grades.symmetric virAdj (nondegenerate 14)
      (split 14 (by decide)) hz highest primaryPair
  · intro v hv highest
    obtain ⟨f, hf⟩ := regularized v hv highest
    exact projected_zeroModeTrace_fourteen_zero vir grades gradeOne iP hi primaryRange
      translate hv highest f hf

end StrongGeneration

#print axioms ordinary_trace_series_twelve
#print axioms ordinary_trace_series_fourteen_zero
#print axioms trace_series_twelve_of_delta_sq
#print axioms trace_series_fourteen_of_delta_sq
#print axioms ordinary_trace_eq_X_sq_mul_shifted
#print axioms primary_zeroModeTrace_fourteen_zero
#print axioms weightFourteen_primary_separates
#print axioms projected_zeroModeTrace_fourteen_zero
#print axioms lowWeightWordSpan_eq_top_of_regularized_modularity

run_cmd do
  for name in [``weightFourteen_primary_separates, ``projected_zeroModeTrace_fourteen_zero,
      ``lowWeightWordSpan_eq_top_of_regularized_modularity] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end D5.S3.VertexAlgebra.StateField.C48PrimaryTraceModularity
