import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyInputProjection
import Reg.Support.DependentFamily


/-! The rank observation for the common Cauchy input projection. -/
namespace Reg.D5.S3.Analytic.Fourier.CauchyInputProjection

open _root_.D5.S3.Analytic.Fourier.CauchyInputProjection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.QuarterPowerSqrtHilbertSchmidt (hsSq)
open NullConeGravity HilbertSchmidt
open scoped ENNReal

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := Input →ₗ[ℂ] Input
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Cardinal.{0}
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ T => LinearMap.rank T) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def rankLaw (V : Realization signature) : Prop :=
  ∀ {n : ℕ} (m : ℕ) {a : ℝ}, 0 < a →
    ∀ (lo hi : ℝ) (cell : Fin n → Set ℝ) (center : Fin n → ℝ)
      (hmeas : ∀ j, MeasurableSet (cell j))
      (hwidth : ∀ j v, v ∈ cell j → |v - center j| ≤ a / 2),
    (∀ᵐ v ∂(volume : Measure ℝ), v ∈ Icc lo hi ↔ ∃ j, v ∈ cell j) →
    (∀ᵐ v ∂(volume : Measure ℝ), ∀ j k, v ∈ cell j → v ∈ cell k → j = k) →
    let U := polynomialSpace m cell center hmeas hwidth
    let J := U.starProjection
    Cardinal.toNat (V.readout () () J.toLinearMap) ≤ m * n ∧
    ∀ (output : Set ℝ), MeasurableSet output →
      ∀ (hK : MemLp (restrictedKernel a (Icc lo hi) output) 2 (volume.prod volume)),
      let L := integralKernelOp volume _ hK
      let hL : IsHilbertSchmidt L := integralKernelOp_hilbertSchmidt volume _ hK
      let hR : IsHilbertSchmidt (L * (1 - J)) := isHilbertSchmidt_mul_right hL
      hsSq (L * (1 - J)) hR ≤ (1 / 4 : ℝ) ^ m * hsSq L hL

abbrev arena : Arena where
  signature := signature
  Law := rankLaw

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h (n := 0) 0 (a := 1) zero_lt_one 1 0 Fin.elim0 Fin.elim0
    (fun j => j.elim0) (fun j => j.elim0)
    (.of_forall fun _ => by simp)
    (.of_forall fun _ j => j.elim0)).1
  simp [rejected, realize] at hbad

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, LinearMap.id, ?_⟩
  change LinearMap.rank (0 : Input →ₗ[ℂ] Input) ≠ LinearMap.rank LinearMap.id
  rw [LinearMap.rank_zero, ne_comm, pos_iff_ne_zero.symm]
  apply rank_pos_iff_exists_ne_zero.mpr
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
  let f : Input := indicatorConstLp 2 measurableSet_Icc (hvol ▸ ENNReal.one_ne_top) (1 : ℂ)
  refine ⟨⟨f, f, rfl⟩, ?_⟩
  intro hf
  have he : f = 0 := congrArg Subtype.val hf
  have hn : ‖f‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    simp [measureReal_def, hvol]
  simp [he] at hn

def family : Registration arena (type_of% @cauchy_input_projection) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cauchy_input_projection, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · rintro ⟨⟩
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim _ _)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cauchy_input_projection) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Fourier.CauchyInputProjection.unit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyInputProjection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ T => LinearMap.rank T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyInputProjection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Fourier.CauchyInputProjection
