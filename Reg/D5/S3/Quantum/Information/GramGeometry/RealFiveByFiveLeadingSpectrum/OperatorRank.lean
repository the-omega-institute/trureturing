import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Readouts for the contracting bilinear form and the rank-two skew witness. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

/-- The order relation is applied to the actual covariance eigenvalues
and bounds written in the source proposition. -/
private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
  norm_num at hbad

namespace SquaredPairing
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal (contraction_of_squared_pairing)

private abbrev Coeff := Matrix (Fin 5) (Fin 5) ℝ

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Coeff) (fun _ => Coeff)

private def observe : Realization sig :=
  realize sig (fun _ _ G => 1 - G) (fun e => nomatch e)

private def zeroCap : Realization sig :=
  realize sig (fun _ _ G => -G) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (M : Coeff)
    (_h : ∀ x y : Fin 5 → ℝ, (x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    (R.readout () () (Mᵀ * M)).PosSemidef

private theorem rejects : ¬ arena.Law zeroCap := by
  intro h
  have hpair (x y : Fin 5 → ℝ) :
      (x ⬝ᵥ ((1 : Coeff) *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    rw [Matrix.one_mulVec]
    simpa only [dotProduct, pow_two] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y)
  have hn : (-1 : Coeff).PosSemidef := by
    simpa [zeroCap, realize] using h 1 hpair
  have hq := hn.2 (Finsupp.single (0 : Fin 5) (1 : ℝ))
  have : (1 : ℝ) ≤ 0 := by simpa using hq
  norm_num at this

private theorem dependence : ObservationalDependence sig observe := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro he
  have h := congrFun (congrFun he 0) 0
  change ((1 : Coeff) - 0) 0 0 = ((1 : Coeff) - 1) 0 0 at h
  norm_num at h

def source : Registration arena (type_of% @contraction_of_squared_pairing) where
  actual := observe
  bridge := Iff.rfl
  variation := ⟨@contraction_of_squared_pairing, zeroCap, rejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law observe zeroCap rejects
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contraction_of_squared_pairing) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal.contraction_of_squared_pairing.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.SquaredPairing.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ G => 1 - G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SquaredPairing

namespace UnitSkewEnergy
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal
  (energy symmetricPart exists_unit_skew_energy_le_two)

private def smallerBudget : Realization signature :=
  realize signature (fun _ _ x y => x + 3 ≤ y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ V : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ,
    ∃ y : Fin 4 → ℝ, y ⬝ᵥ y = 1 ∧
      ((∀ u v : Fin 5 → ℝ, (u ⬝ᵥ (V y *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v)) →
        R.readout () () (energy (V y)) (2 + energy (symmetricPart (V y))))

private theorem rejects : ¬ arena.Law smallerBudget := by
  intro h
  obtain ⟨y, _, hy⟩ := h 0
  have hpair (u v : Fin 5 → ℝ) :
      (u ⬝ᵥ ((0 : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ) y *ᵥ v)) ^ 2 ≤
        (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    simpa using mul_nonneg hu hv
  have he := hy hpair
  have : (3 : ℝ) ≤ 2 := by simpa [smallerBudget, realize, energy, symmetricPart] using he
  norm_num at this

def source : Registration arena (type_of% @exists_unit_skew_energy_le_two) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_unit_skew_energy_le_two, smallerBudget, rejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual smallerBudget rejects
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_unit_skew_energy_le_two) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal.exists_unit_skew_energy_le_two.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.UnitSkewEnergy.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnitSkewEnergy

open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal
  (energy energy_eq_trace exists_real_orthogonal_diagonalization)

private abbrev EqR : ℝ → ℝ → Prop := Eq

private theorem eq_dep :
    ObservationalDependence signature (realize signature (fun _ _ => EqR) (fun e => nomatch e)) := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mp (congrFun h 0) rfl).symm

namespace EnergyTrace

private def strict : Realization signature :=
  realize signature (fun _ _ x y => x < y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ M : Matrix (Fin 5) (Fin 5) ℝ,
    R.readout () () (energy M) (Mᵀ * M).trace

private theorem rejects : ¬ arena.Law strict := by
  intro h
  have bad := h (0 : Matrix (Fin 5) (Fin 5) ℝ)
  change energy (0 : Matrix (Fin 5) (Fin 5) ℝ) < _ at bad
  rw [energy_eq_trace] at bad
  exact (lt_irrefl _) bad

def source : Registration arena (type_of% @energy_eq_trace) where
  actual := (realize signature (fun _ _ => EqR) (fun e => nomatch e))
  bridge := Iff.rfl
  variation := ⟨@energy_eq_trace, strict, rejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law (realize signature (fun _ _ => EqR) (fun e => nomatch e)) strict rejects
  dependence := eq_dep

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@energy_eq_trace) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal.energy_eq_trace.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.EnergyTrace.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => EqR) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EnergyTrace

namespace OrthogonalDiagonalization
universe u

private def positiveFloor : Realization signature :=
  realize signature (fun _ _ x y => x + 1 ≤ y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law S := ∀ {n : Type u} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
    ∃ L R : Matrix.orthogonalGroup n ℝ,
      ∃ d : n → ℝ, (∀ i, S.readout () () 0 (d i)) ∧ L.valᵀ * A * R.val = Matrix.diagonal d

private theorem rejects : ¬ arena.{u}.Law positiveFloor := by
  intro h
  let i : ULift.{u} (Fin 1) := ULift.up 0
  obtain ⟨L, R, d, hfloor, hdiag⟩ := h (0 : Matrix (ULift.{u} (Fin 1)) (ULift.{u} (Fin 1)) ℝ)
  have hzero : d i = 0 := by
    have hentry := congrFun (congrFun hdiag i) i
    simpa using hentry.symm
  have hbad := hfloor i
  change (0 : ℝ) + 1 ≤ d i at hbad
  rw [hzero] at hbad
  norm_num at hbad

def source : Registration arena (type_of% @exists_real_orthogonal_diagonalization.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_real_orthogonal_diagonalization.{u}, positiveFloor, rejects⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual positiveFloor rejects
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_real_orthogonal_diagonalization.{u}) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal.exists_real_orthogonal_diagonalization.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.OrthogonalDiagonalization.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "body", "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrthogonalDiagonalization

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
