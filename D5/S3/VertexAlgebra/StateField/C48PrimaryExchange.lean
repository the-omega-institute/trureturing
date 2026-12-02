/- GID: D5/S3/VertexAlgebra/StateField/C48PrimaryExchange
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Weight-twelve primary exchange and weight-fourteen trace vanishing at c=48. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirSixthGram
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.RingTheory.PowerSeries.Trunc

/-! The two one-point traces are contracted using the invariant form on the
actual weight-twelve primary subspace. The modular input concerns the
regularized genus-one traces of those primaries. For weight-fourteen primaries
the regularized modularity hypothesis instead forces the entire trace series to vanish. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48PrimaryExchange

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary)
open C48CasimirTrace (GradeThreeConformalTraceDesign projectedZeroModeAt splitOfRange
  trace_eq_primary_of_highest)
open C48CasimirVacuumProjection (casimirResidualTwelve casimirResidualTwelve_primary_of_trace_design
  weightTwelve_trace_sub_vacuum)
open C48CasimirSixthGram (casimirResidualTwelve_square_of_trace_design)
open C48VacuumWard (descendant descendantLevel)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
variable {form : BilinForm ℂ V} {s : BilinForm ℂ P}
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The homogeneous grade-twelve states killed by all positive Virasoro modes. -/
def primaryTwelve (G : Grading F) (ω : V) : Submodule ℂ V where
  carrier := {v | v ∈ G.grade 12 ∧ ∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω v = 0}
  zero_mem' := ⟨(G.grade 12).zero_mem, fun _ _ => map_zero _⟩
  add_mem' := fun ⟨hx, hx'⟩ ⟨hy, hy'⟩ =>
    ⟨(G.grade 12).add_mem hx hy, fun r hr => by rw [map_add, hx' r hr, hy' r hr, add_zero]⟩
  smul_mem' := fun c _ ⟨hx, hx'⟩ =>
    ⟨(G.grade 12).smul_mem c hx, fun r hr => by rw [map_smul, hx' r hr, smul_zero]⟩

/-- The trace of the restricted ordinary mode `v_(11)` on grade `n`,
computed by the ordinary matrix trace when the grade is finite-dimensional. -/
def ordinaryTrace (n : ℕ) (v : primaryTwelve G ω) : ℂ :=
  LinearMap.trace ℂ (G.grade (n : ℤ)) (G.modeBlock v.property.1 (n : ℤ) (n : ℤ))

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
  (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V)
  (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)
  (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (dim : Fintype.card ι = 42987519)
  (hi : Function.Injective iP)
  (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ p : P, modesOfStateField F.stateField 1 ω (iP p) = (3 : ℂ) • iP p)
  (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
  (virAdj : ∀ (r : ℤ) (x y : V),
    form (modesOfStateField F.stateField (1 - r) ω x) y =
      form x (modesOfStateField F.stateField (r + 1) ω y))
  (adjP : ∀ (p : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP p) x) y =
      -form x (modesOfStateField F.stateField (4 - j) (iP p) y))
  (finite : ∀ n, 4 ≤ n → n < 12 → FiniteDimensional ℂ (G.grade n))
  (nondegenerate : ∀ n, 4 ≤ n → n < 12 → (form.restrict (G.grade n)).Nondegenerate)
  (design : GradeThreeConformalTraceDesign G ω 11)
  (u : Module.Basis κ ℂ (primaryTwelve G ω))
  (hform : (form.restrict (primaryTwelve G ω)).Nondegenerate)

local notation "K" => casimirResidualTwelve F ω b hs iP
local notation "B" => form.restrict (primaryTwelve G ω)

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP in
private theorem gradeThree_trace_eq_residual (v : primaryTwelve G ω) :
    ordinaryTrace 3 v = -form K (v : V) := by
  have word_pair (rs : List ℤ) (positive : ∀ r ∈ rs, (0 : ℤ) < r)
      (level : rs.sum = 12) : form (descendant F ω F.vacuum rs) (v : V) = 0 := by
    cases rs with
    | nil => simp at level
    | cons r rs =>
      have hr : 0 < r := positive r List.mem_cons_self
      have kill : modesOfStateField F.stateField (r + 1) ω (v : V) = 0 := v.property.2 r hr
      rw [descendant, virAdj r, kill, map_zero]
  have wall : descendantLevel F ω F.vacuum 12 ≤ LinearMap.ker (form.flip (v : V)) := by
    apply Submodule.span_le.mpr
    rintro w ⟨rs, positive, level, hw⟩
    exact LinearMap.mem_ker.mpr (hw ▸ word_pair rs positive level)
  have defect := weightTwelve_trace_sub_vacuum vir grades gradeOne iP primaryRange
    b hs dim hi translate weightThree pairing virAdj adjP v.property.1
    (Submodule.zero_mem (descendantLevel F ω F.vacuum 12))
    (fun w hw => by
      rw [sub_zero]
      exact LinearMap.mem_ker.mp (wall hw))
  calc
    ordinaryTrace 3 v = G.zeroModeTrace 12 v := (G.zeroModeTrace_eq v.property.1).symm
    _ = -form K (v : V) := by simpa only [map_zero, sub_zero] using defect

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  b hs finite nondegenerate design in
/-- The contraction of the actual grade-three traces over weight-twelve
Virasoro primaries equals the invariant square of the Casimir residual. -/
theorem gradeThree_primary_exchange :
    (∑ i, ordinaryTrace 3 (u i) * ordinaryTrace 3 (BilinForm.dualBasis B hform u i)) =
      (46764556031250 / 230351 : ℂ) := by
  obtain ⟨grade, _, highest⟩ := casimirResidualTwelve_primary_of_trace_design vir grades
    gradeOne iP primaryRange b hs dim hi translate weightThree pairing virAdj adjP
    finite nondegenerate design
  let k : primaryTwelve G ω := ⟨K, grade, highest⟩
  let dual := BilinForm.dualBasis B hform u
  simp_rw [gradeThree_trace_eq_residual vir grades gradeOne iP primaryRange b hs dim hi
    translate weightThree pairing virAdj adjP, neg_mul_neg]
  calc
    _ = ∑ i, dual.repr k i • B k (dual i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [BilinForm.dualBasis_repr_apply, smul_eq_mul]
      rfl
    _ = B k k := by
      simpa only [map_sum, map_smul] using congrArg (B k) (dual.sum_repr k)
    _ = form K K := rfl
    _ = _ := casimirResidualTwelve_square_of_trace_design grades iP primaryRange b hs pairing adjP
      vir gradeOne dim translate weightThree virAdj hi finite nondegenerate design

section Modularity

open UpperHalfPlane ModularForm PowerSeries
open scoped MatrixGroups

/- Discriminant division, the ordinary-series shift and weight-fourteen vanishing follow
`C48PrimaryTraceModularity.lean` at research commit
`9be1f20a2191e6dec80c018c81077d625a4941fa` (lexa-ms). -/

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

/-- At weight `12n + 2`, vanishing to order at least `n` forces the
whole expansion to vanish. Dividing by `Δ^n` leaves a weight-two form. -/
private theorem qExpansion_eq_zero_of_order_of_weight_twelve_mul_add_two (n : ℕ)
    (f : ModularForm 𝒮ℒ (12 * (n : ℤ) + 2)) (horder : (n : ℕ∞) ≤ (qExpansion 1 f).order) :
    qExpansion 1 f = 0 := by
  induction n with
  | zero =>
    have hf : f = 0 :=
      (rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero) f
    rw [hf]
    exact qExpansion_zero 1
  | succ n ih =>
    obtain ⟨g, hg, horder'⟩ := divide_discriminant f n horder
    have hweight : 12 * ((n + 1 : ℕ) : ℤ) + 2 - 12 = 12 * (n : ℤ) + 2 := by omega
    rw [hg, ← ModularForm.qExpansion_mcast hweight rfl g,
      ih (ModularForm.mcast hweight g) horder',
      mul_zero]

private theorem shifted_trace_after_two_divisions {k : ℤ} {S : PowerSeries ℂ}
    (f : ModularForm 𝒮ℒ k) (regularized : qExpansion 1 f = Δq ^ 2 * S)
    (h₀ : S.coeff 0 = 0) :
    ∃ g : ModularForm 𝒮ℒ (k - 12 - 12), S = qExpansion 1 g ∧
      (1 : ℕ∞) ≤ (qExpansion 1 g).order := by
  have hS : (1 : ℕ∞) ≤ S.order := PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h₀)
  have hf : (↑(2 + 1 : ℕ) : ℕ∞) ≤ (qExpansion 1 f).order := by
    rw [regularized, pow_two, PowerSeries.order_mul, PowerSeries.order_mul,
      ModularForm.discriminant_qExpansion_order]
    calc
      (↑(2 + 1 : ℕ) : ℕ∞) = (1 + 1) + (↑(1 : ℕ) : ℕ∞) := by
        exact_mod_cast (show 2 + 1 = (1 + 1) + (1 : ℕ) from rfl)
      _ ≤ (1 + 1) + S.order := by
        gcongr
        simpa only [Nat.cast_one] using hS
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

private theorem trace_series_twelve_of_delta_sq {S : PowerSeries ℂ} (f : ModularForm 𝒮ℒ 36)
    (regularized : qExpansion 1 f = Δq ^ 2 * S) (h₀ : S.coeff 0 = 0) :
    S = S.coeff 1 • Δq := by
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
  exact hc₁ ▸ hS

/-- Recover the ordinary trace from the series starting in grade two. -/
private theorem ordinary_trace_eq_X_sq_mul_shifted {T : PowerSeries ℂ}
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

private theorem ordinary_trace_series_twelve {T : PowerSeries ℂ} (f : ModularForm 𝒮ℒ 36)
    (regularized : qExpansion 1 f = Δ₀ ^ 2 * T) (lower : ∀ n < 3, T.coeff n = 0) :
    T = T.coeff 3 • (PowerSeries.X ^ 2 * Δq) := by
  let S := PowerSeries.mk (fun i => T.coeff (i + 2))
  have hT : T = PowerSeries.X ^ 2 * S :=
    ordinary_trace_eq_X_sq_mul_shifted (fun n hn => lower n (by omega))
  have hS := trace_series_twelve_of_delta_sq f
    (regularized.trans (shifted_trace_regularization hT)) (by simpa [S] using lower 2 (by decide))
  calc
    T = PowerSeries.X ^ 2 * S := hT
    _ = T.coeff 3 • (PowerSeries.X ^ 2 * Δq) := by
      rw [hS, mul_smul_comm]
      simp only [S, PowerSeries.coeff_mk]

-- The skew/creativity prefix calculation follows C48Character.lean at
-- ca0f3ae35325c884f10e242a415b3764325fd881 (lexa-ms), using the homogeneous block.
private theorem primary_ordinary_trace_zero_below_three {h : ℤ} {v : V}
    (hv : v ∈ G.grade h) (hh : 3 ≤ h)
    (vacuumSpan : G.grade 0 = Submodule.span ℂ {F.vacuum}) (gradeOne : G.grade 1 = ⊥)
    (conformalSpan : G.grade 2 = Submodule.span ℂ {ω})
    (highest : ∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω v = 0) :
    ∀ n : ℕ, n < 3 →
      LinearMap.trace ℂ (G.grade (n : ℤ)) (G.modeBlock hv (n : ℤ) (n : ℤ)) = 0 := by
  let μ := modesOfStateField F.stateField
  have killsConformal : μ (h - 1) v ω = 0 := by
    have skew := ((SkewSymmetry.skew_symmetry F v ω).1 (h - 1)).2
    change μ (h - 1) v ω =
      ∑ᶠ i : ℕ, (((-1 : ℂ) ^ (h - 1 + (i : ℤ) + 1)) / (i.factorial : ℂ)) •
        (F.translation ^ i) (μ (h - 1 + (i : ℤ)) ω v) at skew
    have modeZero (i : ℕ) : μ (h - 1 + (i : ℤ)) ω v = 0 := by
      have index : h - 2 + (i : ℤ) + 1 = h - 1 + (i : ℤ) := by omega
      rw [← index]
      exact highest _ (by omega)
    rw [skew]
    simp [modeZero]
  intro n hn
  have kills (x : V) (hx : x ∈ G.grade (n : ℤ)) : μ (h - 1) v x = 0 := by
    interval_cases n
    · rw [Nat.cast_zero, vacuumSpan, Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [map_smul, show μ (h - 1) v F.vacuum = 0 from F.creativity v _ (by omega),
        smul_zero]
    · rw [Nat.cast_one, gradeOne, Submodule.mem_bot] at hx
      rw [hx, map_zero]
    · change x ∈ G.grade 2 at hx
      rw [conformalSpan, Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [map_smul, killsConformal, smul_zero]
  have zeroBlock : G.modeBlock hv (n : ℤ) (n : ℤ) = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change μ (h + (n : ℤ) - (n : ℤ) - 1) v (x : V) = 0
    rw [add_sub_cancel_right]
    exact kills x x.property
  rw [zeroBlock, map_zero]

/-- The actual ordinary trace series of a weight-fourteen primary vanishes
when its `(Δ/q)^2` regularization is a weight-38 level-one form. -/
theorem primary_ordinary_trace_series_fourteen_zero {v : V} (hv : v ∈ G.grade 14)
    (vacuumSpan : G.grade 0 = Submodule.span ℂ {F.vacuum}) (gradeOne : G.grade 1 = ⊥)
    (conformalSpan : G.grade 2 = Submodule.span ℂ {ω})
    (highest : ∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω v = 0)
    (f : ModularForm 𝒮ℒ 38)
    (regularized : qExpansion 1 f = Δ₀ ^ 2 *
      PowerSeries.mk (fun n : ℕ =>
        LinearMap.trace ℂ (G.grade (n : ℤ)) (G.modeBlock hv (n : ℤ) (n : ℤ)))) :
    PowerSeries.mk (fun n : ℕ =>
      LinearMap.trace ℂ (G.grade (n : ℤ)) (G.modeBlock hv (n : ℤ) (n : ℤ))) = 0 := by
  let T := PowerSeries.mk (fun n : ℕ =>
    LinearMap.trace ℂ (G.grade (n : ℤ)) (G.modeBlock hv (n : ℤ) (n : ℤ)))
  let S := PowerSeries.mk (fun i => T.coeff (i + 2))
  have lower (n : ℕ) (hn : n < 3) : T.coeff n = 0 := by
    simpa only [T, PowerSeries.coeff_mk] using
      primary_ordinary_trace_zero_below_three hv (by decide) vacuumSpan gradeOne
        conformalSpan highest n hn
  have hT : T = PowerSeries.X ^ 2 * S :=
    ordinary_trace_eq_X_sq_mul_shifted (fun n hn => lower n (by omega))
  obtain ⟨g, hS, horder⟩ := shifted_trace_after_two_divisions f
    (regularized.trans (shifted_trace_regularization hT)) (by simpa [S] using lower 2 (by decide))
  change T = 0
  rw [hT, hS, qExpansion_eq_zero_of_order_of_weight_twelve_mul_add_two 1 g horder, mul_zero]

/-- The ordinary trace series also vanishes when the shifted trace is
directly given as the expansion of a holomorphic weight-fourteen level-one form. -/
theorem primary_ordinary_trace_series_fourteen_zero_of_shifted {v : V} (hv : v ∈ G.grade 14)
    (vacuumSpan : G.grade 0 = Submodule.span ℂ {F.vacuum}) (gradeOne : G.grade 1 = ⊥)
    (conformalSpan : G.grade 2 = Submodule.span ℂ {ω})
    (highest : ∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω v = 0)
    (g : ModularForm 𝒮ℒ 14)
    (expansion : qExpansion 1 g = PowerSeries.mk (fun n : ℕ =>
      LinearMap.trace ℂ (G.grade ((n + 2 : ℕ) : ℤ))
        (G.modeBlock hv ((n + 2 : ℕ) : ℤ) ((n + 2 : ℕ) : ℤ)))) :
    PowerSeries.mk (fun n : ℕ =>
      LinearMap.trace ℂ (G.grade (n : ℤ)) (G.modeBlock hv (n : ℤ) (n : ℤ))) = 0 := by
  have lower := primary_ordinary_trace_zero_below_three hv (by decide) vacuumSpan gradeOne
    conformalSpan highest
  have horder : (1 : ℕ∞) ≤ (qExpansion 1 g).order := by
    rw [PowerSeries.one_le_order_iff_constCoeff_eq_zero, expansion, PowerSeries.constantCoeff_mk]
    exact lower 2 (by decide)
  refine (ordinary_trace_eq_X_sq_mul_shifted (fun n hn => by
    rw [PowerSeries.coeff_mk]
    exact lower n (by omega))).trans ?_
  simp_rw [PowerSeries.coeff_mk]
  rw [← expansion, qExpansion_eq_zero_of_order_of_weight_twelve_mul_add_two 1 g horder, mul_zero]

/-- Under regularized level-one modularity, the weight-fourteen primary
zero-mode trace compressed to the grade-three primary space vanishes. -/
theorem projected_zeroModeTrace_fourteen_zero [FiniteDimensional ℂ P]
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (iP : P →ₗ[ℂ] V) (hi : Function.Injective iP)
    (primaryRange : iP.range = (primary G ω form).map (G.grade 3).subtype)
    (translate : F.translation = modesOfStateField F.stateField 0 ω)
    {v : V} (hv : v ∈ G.grade 14)
    (highest : ∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω v = 0)
    (f : ModularForm 𝒮ℒ 38)
    (regularized : qExpansion 1 f = Δ₀ ^ 2 *
      PowerSeries.mk (fun n : ℕ =>
        LinearMap.trace ℂ (G.grade (n : ℤ)) (G.modeBlock hv (n : ℤ) (n : ℤ)))) :
    LinearMap.trace ℂ P (projectedZeroModeAt (splitOfRange vir grades iP hi primaryRange).val hv) =
      0 := by
  rw [← trace_eq_primary_of_highest vir grades gradeOne iP hi primaryRange translate hv
    (by decide) highest]
  have hT := primary_ordinary_trace_series_fourteen_zero hv grades.vacuum_span gradeOne
    grades.conformal_span highest f regularized
  simpa only [PowerSeries.coeff_mk, map_zero, Nat.cast_ofNat] using
    congrArg (PowerSeries.coeff (R := ℂ) 3) hT

include vir grades gradeOne primaryRange dim hi translate weightThree pairing virAdj adjP
  b hs finite nondegenerate design in
/-- Under regularized level-one modularity for the actual primary traces, the
weight-twelve exchange coefficient at any pair of grades is the product
of the corresponding coefficients of `X² * Δ`, times the grade-three square. -/
theorem primary_exchange
    (modular : ∀ v : primaryTwelve G ω, ∃ f : ModularForm 𝒮ℒ 36,
      qExpansion 1 f = Δ₀ ^ 2 * PowerSeries.mk (fun n => ordinaryTrace n v))
    (m n : ℕ) :
    (∑ i, ordinaryTrace m (u i) * ordinaryTrace n (BilinForm.dualBasis B hform u i)) =
      (46764556031250 / 230351 : ℂ) *
        (PowerSeries.X ^ 2 * Δq).coeff m * (PowerSeries.X ^ 2 * Δq).coeff n := by
  have traceAt (j : ℕ) (v : primaryTwelve G ω) :
      ordinaryTrace j v = ordinaryTrace 3 v * (PowerSeries.X ^ 2 * Δq).coeff j := by
    obtain ⟨f, hf⟩ := modular v
    have series := ordinary_trace_series_twelve f hf
      (fun k hk => by
        simpa only [PowerSeries.coeff_mk, ordinaryTrace] using
          (primary_ordinary_trace_zero_below_three v.property.1 (by decide) grades.vacuum_span
            gradeOne grades.conformal_span v.property.2 k hk))
    simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul] using
      congrArg (PowerSeries.coeff (R := ℂ) j) series
  let dual := BilinForm.dualBasis B hform u
  calc
    _ = ∑ i, (ordinaryTrace 3 (u i) * ordinaryTrace 3 (dual i)) *
        ((PowerSeries.X ^ 2 * Δq).coeff m * (PowerSeries.X ^ 2 * Δq).coeff n) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [traceAt m (u i), traceAt n (dual i)]
      ring
    _ = _ := by
      rw [← Finset.sum_mul, gradeThree_primary_exchange vir grades gradeOne iP primaryRange
        b hs dim hi translate weightThree pairing virAdj adjP finite nondegenerate design u hform]
      ring

end Modularity

#print axioms gradeThree_primary_exchange
#print axioms primary_exchange
#print axioms primary_ordinary_trace_series_fourteen_zero
#print axioms primary_ordinary_trace_series_fourteen_zero_of_shifted
#print axioms projected_zeroModeTrace_fourteen_zero

run_cmd do
  for name in [``gradeThree_primary_exchange, ``primary_exchange,
      ``primary_ordinary_trace_series_fourteen_zero,
      ``primary_ordinary_trace_series_fourteen_zero_of_shifted,
      ``projected_zeroModeTrace_fourteen_zero] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48PrimaryExchange
