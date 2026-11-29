import D5.S3.Zeros.GRH.New.Columns.UniformFourierClearing
import D5.S3.Zeros.GRH.New.Data.DataExist
import D5.S3.Zeros.GRH.Lib.PadicHodge.PeriodRings.Ainf
import D5.S3.Zeros.GRH.Lib.GLn.SchurModule.SchurOrthogonality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The right-hand N-adic gauge as an actual observation of the Weyl vector. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace Reg.D5.S3.Zeros.GRH.New.Columns.UniformFourierClearing

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Cardinal Matrix IsSplitLevel Gf

/-- The source's six parameters, including its two captured dictionaries. -/
abbrev Params :=
  Σ P : _root_.Parameters, Σ D : _root_.Data P, Σ place : PadicPlace D.N,
    letI := place
    Σ split : PLift (IsSplitLevel D.nonInducedPlaces D.N),
      Σ S : Finset (FinPlace D.E), Gf D.E (D.X 0)

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Params
    (fun p => WeylIndex (p.2.1.X 0) p.2.1.κ → ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature
    (fun _ p ξ => by
      letI := p.2.2.1
      letI := p.2.2.2.1.down
      exact weylGauge p.2.1.κ (p.2.1.lastEntry 0)
        (p.2.2.2.2.2 *
          (p.2.2.2.1.down.embedGL (diagN (p.2.1.InitIndex 0) p.2.2.2.2.1))⁻¹) ξ)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

/-- Every original source binder and its mode remain in the law. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {P : _root_.Parameters} (D : _root_.Data P)
    [place : PadicPlace D.N] [split : IsSplitLevel D.nonInducedPlaces D.N]
    (S : Finset (FinPlace D.E)) (g : Gf D.E (D.X 0))
    (ξ : WeylIndex (D.X 0) D.κ → ℂ),
    weylGauge D.κ (D.lastEntry 0) g ((D.N : ℂ) ^ (D.f * D.a) • ξ) ≤
      R.readout () ⟨P, D, place, ⟨split⟩, S, g⟩ ξ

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
  ⟨sampleParameters, sampleData, samplePlace, ⟨sampleSplit⟩, ∅, 1⟩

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
  norm_num [actual, realize, sampleParams, IsSplitLevel.diagN,
    weylGauge, weylRep, _root_.Data.lastEntry, Function.comp_def]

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
  unitName := `D5.S3.Zeros.GRH.New.Columns.UniformFourierClearing.weylGauge_pow_le_diagN.__information_unit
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
      letI := p.2.2.2.1.down
      exact weylGauge p.2.1.κ (p.2.1.lastEntry 0)
        (p.2.2.2.2.2 *
          (p.2.2.2.1.down.embedGL (diagN (p.2.1.InitIndex 0) p.2.2.2.2.1))⁻¹) ξ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.New.Columns.UniformFourierClearing
    definition := none
    coordinates := #[0, 1, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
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
