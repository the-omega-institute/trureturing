/- GID: D5/S3/Zeros/GRH/New/Columns/IntegralColumnCoordinates
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/New/Columns/IntegralColumnCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integral class evaluation for stage-zero columns in the compact Dirichlet GRH proof. -/

-- Adapted from the compact Dirichlet GRH proof (copyright 2026 Anthropic, PBC),
-- a rewriting of Levent Alpöge's Lean proof. Apache 2.0 license, notice and
-- attribution: docs/reports/third-party/grh-lean/
-- https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ColumnDefs.lean
-- https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/TwistedHeckeType.lean#L190
-- https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Exchange/CrudeModularData.lean
import D5.S3.Zeros.GRH.New.Data.ChosenPlaceLevels
import D5.S3.Zeros.GRH.New.Curve.LiveSum
import D5.S3.Zeros.GRH.Lib.Adelic.CuspForms.ClassReps
import D5.S3.Zeros.GRH.Lib.Adelic.CuspForms.DeltaForms
import D5.S3.Zeros.GRH.Lib.Adelic.Transference.MassBasic
import OmegaBuild.Commands

/-! Evaluation at integral double-coset representatives identifies the global gauge lattice of
stage-zero columns with a product of copies of the embedding valuation ring. -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open Subgroup Space PolyRep

namespace Data

variable {P : Parameters} (D : Data P)

/-- The stage level imposes the last-row congruence modulo π inside the chosen level. -/
def columnLevel (j : ℕ) : Subgroup (Gf D.E (D.X j)) :=
  D.chosenLevel ⊓ (congruenceGL (Ô _ ∙ algebraMap _ _ D.π) Sum.inr).subgroupOf _

instance isLevel_columnLevel {j : ℕ} : IsLevel (D.columnLevel j) := by
  have hπ : D.π ≠ 0 := by grind [Data.π, NeZero.natCast_ne]
  have hprincipal : principalLevel (D.X j) (D.piGBar * D.π) ≤ D.columnLevel j :=
    fun _ h ↦ ⟨D.principalLevel_le_chosenLevel (dvd_mul_right ..) h,
      (principalLevel_le_of_dvd (dvd_mul_left ..) h).imp id (by simp)⟩
  exact ⟨inf_le_of_left_le levelOf_le_Kf,
    isOpen_mono hprincipal (isOpen_principalLevel (mul_ne_zero D.piGBar_ne_zero hπ))⟩

private theorem classAut_columnLevel_eq_bot :
    ∀ g, classAut stdRatPoints (D.columnLevel 0) g = ⊥ := by
  apply D.classAut_eq_bot_of_le_chosenLevel inf_le_left
  have hmono := D.n_mono (Nat.zero_le D.m)
  have hpos : 0 < D.n 0 := by simp [Data.n]
  have hcard : Fintype.card (D.X 0) = D.n 0 := by
    simp [Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)]
  rw [hcard]
  omega

/-- The space of columns, with the upstream stage-zero level and weight. -/
abbrev Column := levelSpace (algFormRep D.κ (D.lastEntry 0)) (D.columnLevel 0)

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The global gauge lattice of stage-zero columns at the chosen p-adic embedding. -/
abbrev integralColumns :=
  (integralFormsAt D.Column 1).comap (D.Column.subtype.restrictScalars embValRing)

/-- An integral coordinate chart with its evaluation laws and the two finrank identities. -/
structure IntegralColumnChart
    (ρ : StdClasses (D.columnLevel 0) → Gf D.E (D.X 0)) where
  equiv : D.integralColumns ≃ₗ[embValRing]
    (StdClasses (D.columnLevel 0) → WeylIndex (D.X 0) D.κ → embValRing)
  eval (φ : D.integralColumns) (c : StdClasses (D.columnLevel 0)) (i : WeylIndex (D.X 0) D.κ) :
    (equiv φ c i : ℂ) = φ.1.1.1 (ρ c) i
  eval_symm (F : StdClasses (D.columnLevel 0) → WeylIndex (D.X 0) D.κ → embValRing)
      (c : StdClasses (D.columnLevel 0)) (i : WeylIndex (D.X 0) D.κ) :
    (equiv.symm F).1.1.1 (ρ c) i = (F c i : ℂ)
  finrank_integral :
    Module.finrank embValRing D.integralColumns =
      Fintype.card (StdClasses (D.columnLevel 0)) * Fintype.card (WeylIndex (D.X 0) D.κ)
  finrank_complex :
    Fintype.card (StdClasses (D.columnLevel 0)) * Fintype.card (WeylIndex (D.X 0) D.κ) =
      Module.finrank ℂ D.Column

variable {ρ : StdClasses (D.columnLevel 0) → Gf D.E (D.X 0)}
  (hρ : ∀ c, DoubleCoset.mk stdRatPoints (D.columnLevel 0) (ρ c) = c)
  (hρInt : ∀ c, ρ c ∈ integralAbove (D.X 0) p)

private def complexColumnCoordinates :
    D.Column ≃ₗ[ℂ] (StdClasses (D.columnLevel 0) → WeylIndex (D.X 0) D.κ → ℂ) :=
  freeLevelEquiv stdEmbFin (weightRep D.κ (D.lastEntry 0) _) 1
    D.classAut_columnLevel_eq_bot hρ

set_option maxHeartbeats 4000000 in
/-- At any system of p-integral representatives of the stage-zero classes, evaluation gives
all valuation-ring-valued Weyl coordinates, uniquely. -/
def integralColumnCoordinates : D.IntegralColumnChart (p := p) ρ := by
  let ε := D.complexColumnCoordinates hρ
  let forward : D.integralColumns →ₗ[embValRing]
      (StdClasses (D.columnLevel 0) → WeylIndex (D.X 0) D.κ → embValRing) :=
    { toFun := fun φ c i ↦ ⟨φ.1.1.1 (ρ c) i,
        (weylGauge_le_one_iff _ (hρInt c)).1 (by simpa using φ.2.2 (ρ c)) i⟩
      map_add' := fun _ _ ↦ by rfl
      map_smul' := fun _ _ ↦ by rfl }
  let extend (F : StdClasses (D.columnLevel 0) → WeylIndex (D.X 0) D.κ → embValRing) :
      D.Column := ε.symm (fun c i ↦ (F c i : ℂ))
  have eval_extend F c : (extend F).1.1 (ρ c) = fun i ↦ (F c i : ℂ) :=
    congrFun (ε.apply_symm_apply _) c
  have extend_mem F : extend F ∈ D.integralColumns := by
    refine ⟨(extend F).2, ?_⟩
    intro g
    change weylGauge D.κ (D.lastEntry 0) (g * 1) ((extend F).1.1 g) ≤ 1
    rw [mul_one]
    obtain ⟨c, γ, k, rfl⟩ := exists_eq_map_mul_rep_mul stdEmbFin (D.columnLevel 0) hρ g
    have hk : (k : Gf D.E (D.X 0)) ∈ integralAbove (D.X 0) p :=
      Kf_le_localLevel (IsLevel.le k.2)
    have heval : (extend F).1.1 (stdEmbFin γ * ρ c * k) =
        weightRep D.κ (D.lastEntry 0) _ γ ((extend F).1.1 (ρ c)) := by
      simpa only [MonoidHom.one_apply, one_smul] using
        levelSpace_smoothFormRep_apply (extend F).2 γ (ρ c) k
    rw [heval, weylGauge_mul _ hk, weylGauge_embFin, eval_extend]
    exact (weylGauge_le_one_iff _ (hρInt c)).2 fun i ↦ (F c i).2
  let chart : D.integralColumns ≃ₗ[embValRing]
      (StdClasses (D.columnLevel 0) → WeylIndex (D.X 0) D.κ → embValRing) :=
    { forward with
      invFun := fun F ↦ ⟨extend F, extend_mem F⟩
      left_inv := fun φ ↦ Subtype.ext (ε.symm_apply_apply φ.1)
      right_inv := fun F ↦ funext fun c ↦ funext fun i ↦
        Subtype.ext (congrFun (eval_extend F c) i) }
  refine ⟨chart, fun _ _ _ ↦ rfl, fun F c i ↦ congrFun (eval_extend F c) i, ?_, ?_⟩
  · simpa only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Nat.nsmul_eq_mul, mul_one] using chart.finrank_eq
  · simpa only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Nat.nsmul_eq_mul, mul_one] using ε.finrank_eq.symm

end Data
