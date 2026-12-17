import D5.S3.Analytic.Fourier.CauchyCompoundMoment
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source registrations for the compact compound and the two Vandermonde moment formulas. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Fourier.CauchyCompoundMoment

open LeanInformationAudit MeasureTheory Set
open _root_.D5.S3.Analytic.Fourier.CauchyCompoundMoment
open _root_.D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def observe (k : ℕ) : ℝ :=
  ∫ x : Fin k → ℝ in Icc 0 1, (∑ i, x i ^ 2) * orderedDifferences x ^ 2

private def actual : Realization signature :=
  realize signature (fun _ _ k => observe k) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ}, 0 < k →
    R.readout () () k =
      ((k : ℝ) * (3 * (k : ℝ) ^ 2 - 1) / (2 * (4 * (k : ℝ) ^ 2 - 1))) *
        ∫ x : Fin k → ℝ in Icc 0 1, orderedDifferences x ^ 2

private theorem observe_one : observe 1 = 1 / 3 := by
  have hmass : (∫ x : Fin 1 → ℝ in Icc 0 1, orderedDifferences x ^ 2) = 1 := by
    have hs : Icc (0 : Fin 1 → ℝ) 1 = Set.univ.pi (fun _ => Icc (0 : ℝ) 1) := by
      ext x
      simp [Set.mem_Icc, Pi.le_def]
    have hIoi (i : Fin 1) : Finset.Ioi i = ∅ := by
      ext j
      simp [Subsingleton.elim j i]
    simp only [orderedDifferences, hIoi, Finset.prod_empty, Finset.prod_const_one, one_pow, hs]
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi, integral_const, measureReal_def,
      Measure.pi_univ]
    simp
  have h := integral_sqVandermonde_secondMoment (k := 1) Nat.one_pos
  change observe 1 = _ at h
  rw [hmass] at h
  norm_num at h ⊢
  exact h

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro hbad
  have h := hbad (k := 1) Nat.one_pos
  change (-1 : ℝ) = _ at h
  exact (by norm_num : (-1 : ℝ) ≠ 1 / 3)
    (h.trans ((integral_sqVandermonde_secondMoment (k := 1) Nat.one_pos).symm.trans observe_one))

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  change observe 0 ≠ observe 1
  rw [observe_one]
  norm_num [observe]

def family : Registration arena (type_of% @integral_sqVandermonde_secondMoment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨integral_sqVandermonde_secondMoment, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_sqVandermonde_secondMoment) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCompoundMoment.integral_sqVandermonde_secondMoment.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompoundMoment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => observe k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompoundMoment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev compoundSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ k : ℕ, Σ _ : ℝ, Σ _ : ℝ, Fin k → ℝ) (fun p => Fin p.1 → ℝ) (fun _ => ℝ)

private def compoundActual : Realization compoundSignature :=
  realize compoundSignature (fun _ p U => continuedCauchyCompound p.2.1 p.2.2.1 U p.2.2.2)
    (fun e => nomatch e)

private def compoundRejected : Realization compoundSignature :=
  realize compoundSignature (fun _ _ _ => -1) (fun e => nomatch e)

private def compoundArena : Arena where
  signature := compoundSignature
  Law R := ∀ {k : ℕ}, 0 < k → ∀ (N m b : ℝ), 0 < N → 0 < m → b ∈ Icc (-N) N →
    ∀ (U X : Fin k → ℝ), U ∈ orderedChamber m → X ∈ orderedChamber m →
      let M := N + m
      let a := fun i => (m + b - U i) / M
      let c := fun i => (m - b - X i) / M
      R.readout () ⟨k, N, b, X⟩ U =
        (M⁻¹) ^ (k * k) * orderedDifferences U * orderedDifferences X *
          compactNormalizer a c ∧ 0 < compactNormalizer a c

private def increasingPair (i : Fin 2) : ℝ := i.val + 1

private theorem increasingPair_mem : increasingPair ∈ orderedChamber 3 := by
  constructor
  · intro i j hij
    have h : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hij
    dsimp [increasingPair]
    linarith
  · intro i
    have h : (i.val : ℝ) < 2 := Nat.cast_lt.mpr i.isLt
    exact ⟨by unfold increasingPair; positivity, by unfold increasingPair; linarith⟩

private theorem increasingPair_differences : orderedDifferences increasingPair = 1 := by
  norm_num [orderedDifferences, increasingPair, Fin.prod_univ_succ, Fin.prod_Ioi_zero,
    Fin.prod_Ioi_succ]

private theorem compound_at_pair :
    let a := fun i => (3 - increasingPair i) / 4
    continuedCauchyCompound 1 0 increasingPair increasingPair =
      ((4 : ℝ)⁻¹) ^ (2 * 2) * orderedDifferences increasingPair *
        orderedDifferences increasingPair * compactNormalizer a a ∧ 0 < compactNormalizer a a :=
  by
    have h := continuedCauchyCompound_eq_compact (k := 2) (by decide) 1 3 0
      (by norm_num) (by norm_num) (by norm_num)
      increasingPair increasingPair increasingPair_mem increasingPair_mem
    norm_num at h ⊢
    exact h

private theorem compound_at_pair_pos :
    0 < continuedCauchyCompound 1 0 increasingPair increasingPair := by
  rw [compound_at_pair.1, increasingPair_differences]
  exact mul_pos (by norm_num) compound_at_pair.2

private theorem compoundRejected_fails : ¬ compoundArena.Law compoundRejected := by
  intro h
  have hbad := (h (k := 2) (by decide) 1 3 0 (by norm_num) (by norm_num) (by norm_num)
    increasingPair increasingPair increasingPair_mem increasingPair_mem).1
  have hactual := (continuedCauchyCompound_eq_compact (k := 2) (by decide) 1 3 0
    (by norm_num) (by norm_num) (by norm_num)
    increasingPair increasingPair increasingPair_mem increasingPair_mem).1
  have heq : (-1 : ℝ) = continuedCauchyCompound 1 0 increasingPair increasingPair :=
    hbad.trans hactual.symm
  have hpos := compound_at_pair_pos
  rw [← heq] at hpos
  norm_num at hpos

private theorem compoundActual_dependence :
    ObservationalDependence compoundSignature compoundActual := by
  intro role
  cases role
  refine ⟨⟨2, 1, 0, increasingPair⟩, increasingPair, 0, ?_⟩
  change continuedCauchyCompound 1 0 increasingPair increasingPair ≠
    continuedCauchyCompound 1 0 0 increasingPair
  have hzero : continuedCauchyCompound 1 0 0 increasingPair = 0 := by
    unfold continuedCauchyCompound
    exact Matrix.det_zero_of_row_eq (show (0 : Fin 2) ≠ 1 by decide) rfl
  rw [hzero]
  exact compound_at_pair_pos.ne'

def compoundFamily : Registration compoundArena (type_of% @continuedCauchyCompound_eq_compact) where
  actual := compoundActual
  bridge := Iff.rfl
  variation := ⟨continuedCauchyCompound_eq_compact, compoundRejected, compoundRejected_fails⟩
  sensitivity :=
    sensitivity compoundArena.Law compoundActual compoundRejected compoundRejected_fails
  dependence := compoundActual_dependence

def compoundAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuedCauchyCompound_eq_compact) (Realization compoundSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCompoundMoment.continuedCauchyCompound_eq_compact.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompoundMoment.compoundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨compoundArena⟩
  objectArena := .source ⟨compoundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source compoundArena ⟨compoundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize compoundSignature
    (fun _ p U => continuedCauchyCompound p.2.1 p.2.2.1 U p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompoundMoment
    definition := none
    coordinates := #[0, 2, 4, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private def orderedMoment (k : ℕ) : ℝ :=
  (∫ y : Fin k → ℝ in orderedChamber 1, (∑ i, y i ^ 2) * orderedDifferences y ^ 2) /
    compactNormalizer (0 : Fin k → ℝ) 0

private def orderedMomentActual : Realization signature :=
  realize signature (fun _ _ k => orderedMoment k) (fun e => nomatch e)

private def orderedMomentArena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ}, 0 < k →
    R.readout () () k =
      (k : ℝ) * (3 * (k : ℝ) ^ 2 - 1) / (2 * (4 * (k : ℝ) ^ 2 - 1))

private theorem orderedMoment_one : orderedMoment 1 = 1 / 3 := by
  have h := ordered_sqVandermonde_secondMoment (k := 1) Nat.one_pos
  change orderedMoment 1 = _ at h
  norm_num at h ⊢
  exact h

private theorem orderedMomentRejected_fails : ¬ orderedMomentArena.Law rejected := by
  intro h
  have hbad := h (k := 1) Nat.one_pos
  change (-1 : ℝ) = _ at hbad
  norm_num at hbad

private theorem orderedMomentActual_dependence :
    ObservationalDependence signature orderedMomentActual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  change orderedMoment 0 ≠ orderedMoment 1
  rw [orderedMoment_one]
  norm_num [orderedMoment]

def orderedMomentFamily :
    Registration orderedMomentArena (type_of% @ordered_sqVandermonde_secondMoment) where
  actual := orderedMomentActual
  bridge := Iff.rfl
  variation := ⟨ordered_sqVandermonde_secondMoment, rejected, orderedMomentRejected_fails⟩
  sensitivity :=
    sensitivity orderedMomentArena.Law orderedMomentActual rejected orderedMomentRejected_fails
  dependence := orderedMomentActual_dependence

def orderedMomentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordered_sqVandermonde_secondMoment) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCompoundMoment.ordered_sqVandermonde_secondMoment.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompoundMoment.orderedMomentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨orderedMomentArena⟩
  objectArena := .source ⟨orderedMomentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source orderedMomentArena ⟨orderedMomentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => orderedMoment k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompoundMoment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCompoundMoment
