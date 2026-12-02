import D5.S3.Zeros.GRH.New.Columns.UniformFourierClearing
import D5.S3.Zeros.GRH.New.Data.DataExist
import D5.S3.Zeros.GRH.Lib.PadicHodge.PeriodRings.Ainf
import D5.S3.Zeros.GRH.Lib.GLn.SchurModule.SchurOrthogonality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The scaled N-adic gauge as an actual observation of the Weyl vector. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace Reg.D5.S3.Zeros.GRH.New.Columns.UniformFourierClearing

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Cardinal Matrix IsSplitLevel Gf

/-- The adelic gauge parameters, including the captured local embedding. -/
abbrev Params :=
  Σ P : _root_.Parameters, Σ D : _root_.Data P, Σ place : PadicPlace D.N,
    Gf D.E (D.X 0)

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Params
    (fun p => WeylIndex (p.2.1.X 0) p.2.1.κ → ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature
    (fun _ p ξ => by
      letI := p.2.2.1
      exact weylGauge p.2.1.κ (p.2.1.lastEntry 0)
        p.2.2.2 ((p.2.1.N : ℂ) ^ (p.2.1.f * p.2.1.a) • ξ))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => (1 : ℝ)) (fun e => nomatch e)

/-- Every original source binder and its mode remain in the law. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {P : _root_.Parameters} (D : _root_.Data P)
    [place : PadicPlace D.N] [split : IsSplitLevel D.nonInducedPlaces D.N]
    (S : Finset (FinPlace D.E)) (g : Gf D.E (D.X 0))
    (ξ : WeylIndex (D.X 0) D.κ → ℂ),
    R.readout () ⟨P, D, place, g⟩ ξ ≤
      weylGauge D.κ (D.lastEntry 0)
        (g * (split.embedGL (diagN (D.InitIndex 0) S))⁻¹) ξ

private def sampleParameters : _root_.Parameters where
  N₀ := 18480
  d := 9239
  dvd_N₀ := dvd_rfl
  d_prime := by norm_num
  d_congr := by norm_num

private theorem sample_data_nonempty : Nonempty (_root_.Data sampleParameters) := by
  obtain ⟨x, hx⟩ :=
    (exists_data sampleParameters (ε := (1 : ℝ) / 200)
      (by norm_num) (by norm_num)).exists
  obtain ⟨D, _⟩ := hx
  exact ⟨D⟩

private def sampleData : _root_.Data sampleParameters :=
  Classical.choice sample_data_nonempty

private abbrev samplePlace : PadicPlace sampleData.N := by
  let iso : ℂ ≃+* PadicAlgCl sampleData.N :=
    (IsAlgClosed.ringEquiv_of_equiv_of_charZero
      (mk_complex ▸ cantor _)
      (Quotient.exact (@mk_complex_eq_mk_padicAlgCl sampleData.N _))).some
  exact ⟨(algebraMap (PadicAlgCl sampleData.N) ℂ_[sampleData.N]).comp iso.toRingHom⟩

private theorem sampleSplit :
    letI := samplePlace
    IsSplitLevel sampleData.nonInducedPlaces sampleData.N := by
  letI := samplePlace
  exact sampleData.isSplitLevel_nonInducedPlaces

private def sampleParams : Params :=
  ⟨sampleParameters, sampleData, samplePlace, 1⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  letI := samplePlace
  letI := sampleSplit
  have hh := h sampleData ∅ 1 (0 : WeylIndex (sampleData.X 0) sampleData.κ → ℂ)
  norm_num [rejected, realize, weylGauge] at hh

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  letI := samplePlace
  letI := sampleSplit
  refine ⟨sampleParams, (0 : signature.State sampleParams),
    (1 : signature.State sampleParams), ?_⟩
  change weylGauge sampleData.κ (sampleData.lastEntry 0)
    (1 : Gf sampleData.E (sampleData.X 0))
    ((sampleData.N : ℂ) ^ (sampleData.f * sampleData.a) • (fun _ => (0 : ℂ))) ≠
      weylGauge sampleData.κ (sampleData.lastEntry 0)
        (1 : Gf sampleData.E (sampleData.X 0))
        ((sampleData.N : ℂ) ^ (sampleData.f * sampleData.a) • (fun _ => (1 : ℂ)))
  have hn : ‖(sampleData.N : ℂ_[sampleData.N])‖ ^ (sampleData.f * sampleData.a) ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (NeZero.ne sampleData.N)))
  simpa [weylGauge, weylRep, _root_.Data.lastEntry, Function.comp_def] using Ne.symm hn

def gaugeFamily : Registration arena
    (type_of% @_root_.Data.weylGauge_pow_le_diagN) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.Data.weylGauge_pow_le_diagN, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

/-- The source selector uses lexical binder ordinals; dictionaries are captured. -/
def gaugeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.Data.weylGauge_pow_le_diagN) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Zeros.GRH.New.Columns.UniformFourierClearing.weylGauge_pow_le_diagN.__information_unit
  realizationName := `Reg.D5.S3.Zeros.GRH.New.Columns.UniformFourierClearing.gaugeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨gaugeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p ξ => by
      letI := p.2.2.1
      exact weylGauge p.2.1.κ (p.2.1.lastEntry 0)
        p.2.2.2 ((p.2.1.N : ℂ) ^ (p.2.1.f * p.2.1.a) • ξ))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.New.Columns.UniformFourierClearing
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms gaugeFamily
#print axioms gaugeAudit

end Reg.D5.S3.Zeros.GRH.New.Columns.UniformFourierClearing
