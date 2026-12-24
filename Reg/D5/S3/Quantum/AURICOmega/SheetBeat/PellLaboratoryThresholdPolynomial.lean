import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the signed threshold polynomial. -/

open LeanInformationAudit Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryBellGap
  (empty_score score score_sq_eq_threshold_iff zero_gate_eight_score)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => List (Fin 64)) (fun _ => ℤ → Polynomial ℤ)

def actual : Realization signature :=
  realize signature (fun _ _ gs => signedThresholdPolynomial gs) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

def thresholdArena : Arena where
  signature := signature
  Law R := ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → ∀ gs : List (Fin 64),
    ∀ {M : Polynomial ℤ}, M.IsPrimitive →
      Irreducible (M.map (Int.castRingHom ℚ)) →
      M.eval₂ (Int.castRingHom ℝ) c = 0 →
      score c gs ^ 2 = 196 / 25 →
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ M ∣ R.readout () () gs s

private theorem rejectsConstant : ¬ thresholdArena.Law rejected := by
  intro h
  have hit : score 0 [] ^ 2 = 196 / 25 := by rw [empty_score]; norm_num
  obtain ⟨_, _, hdvd⟩ := h (c := 0) le_rfl zero_le_one [] (M := X)
    monic_X.isPrimitive (by simpa using (irreducible_X : Irreducible (X : Polynomial ℚ)))
    (by simp) hit
  exact not_isUnit_X (isUnit_of_dvd_one hdvd)

open private scoreNumerator scoreDenominator evaluate eval_scoreNumerator eval_scoreDenominator
  from D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial

private theorem eval_signed_product (c : ℝ) (gs : List (Fin 64)) :
    evaluate c (signedThresholdPolynomial gs 1) *
      evaluate c (signedThresholdPolynomial gs (-1)) =
      25 * (evaluate c (scoreNumerator gs)) ^ 2 -
      196 * (evaluate c (scoreDenominator gs)) ^ 2 := by
  simp [signedThresholdPolynomial, evaluate]
  ring

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), [], [8], ?_⟩
  intro he
  change signedThresholdPolynomial [] = signedThresholdPolynomial [8] at he
  have hnil : evaluate 0 (signedThresholdPolynomial [] 1) *
      evaluate 0 (signedThresholdPolynomial [] (-1)) = 0 := by
    rw [eval_signed_product, eval_scoreNumerator, eval_scoreDenominator]
    exact (score_sq_eq_threshold_iff (c := 0) le_rfl zero_le_one []).mp (by
      rw [empty_score]
      norm_num)
  rw [he, eval_signed_product, eval_scoreNumerator, eval_scoreDenominator] at hnil
  have hbad := (score_sq_eq_threshold_iff (c := 0) le_rfl zero_le_one [8]).mpr hnil
  norm_num [zero_gate_eight_score] at hbad

def thresholdFamily :
    Registration thresholdArena
      (type_of% @exists_signed_threshold_dvd_of_score_sq_eq_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@exists_signed_threshold_dvd_of_score_sq_eq_threshold, rejected, rejectsConstant⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    thresholdArena.Law actual rejected rejectsConstant
  dependence := dependence

set_option linter.style.longLine false in
def thresholdRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_signed_threshold_dvd_of_score_sq_eq_threshold)
    (type_of% (realize signature (fun _ _ gs => signedThresholdPolynomial gs)
      (fun e => nomatch e)))
    Type Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial.exists_signed_threshold_dvd_of_score_sq_eq_threshold.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial.thresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨thresholdArena⟩
  objectArena := .source ⟨thresholdArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source thresholdArena ⟨thresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ gs => signedThresholdPolynomial gs)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial
end

namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial

private abbrev rootSignature : Signature where
  Params := ℝ
  State _ := Polynomial ℤ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def rootActual : Realization rootSignature :=
  realize rootSignature (fun _ x p => p.eval₂ (Int.castRingHom ℝ) x) (fun e => nomatch e)

private noncomputable def rootRejected (role : Bool) : Realization rootSignature :=
  realize rootSignature
    (fun j x p => if j = role then 0 else p.eval₂ (Int.castRingHom ℝ) x)
    (fun e => nomatch e)

noncomputable def rootArena : Arena where
  signature := rootSignature
  Law R := ∀ {p q : Polynomial ℤ} {x : ℝ}, p.IsPrimitive →
    Irreducible (p.map (Int.castRingHom ℚ)) →
    R.readout false x p = 0 → R.readout true x q = 0 → p ∣ q

private theorem rejectsRoot (role : Bool) : ¬ rootArena.Law (rootRejected role) := by
  intro h
  have hp := (monic_X (R := ℤ)).isPrimitive
  have hirr : Irreducible ((X : Polynomial ℤ).map (Int.castRingHom ℚ)) := by
    rw [map_X]
    exact irreducible_X
  cases role
  · have hdvd := h (p := X) (q := X - 1) (x := 1) hp hirr
      (by simp [rootRejected, realize]) (by simp [rootRejected, realize])
    have hz := X_dvd_iff.mp hdvd
    simp at hz
  · have hdvd := h (p := X) (q := 1) (x := 0) hp hirr
      (by simp [rootRejected, realize]) (by simp [rootRejected, realize])
    exact not_isUnit_X (isUnit_of_dvd_one hdvd)

noncomputable def rootFamily : Registration rootArena (type_of% @dvd_of_real_eval_zero) where
  actual := rootActual
  bridge := Iff.rfl
  variation := ⟨@dvd_of_real_eval_zero, rootRejected false, rejectsRoot false⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rootRejected role, ?_, rfl, rejectsRoot role⟩
      intro other unequal
      funext x p
      simp only [rootActual, rootRejected, realize]
      exact (ite_eq_right (show (other : Bool) ≠ role from unequal)).symm
    · intro e
      exact nomatch e
  dependence := by
    intro role
    refine ⟨(0 : ℝ), (0 : Polynomial ℤ), (1 : Polynomial ℤ), ?_⟩
    change eval₂ (Int.castRingHom ℝ) 0 (0 : Polynomial ℤ) ≠
      eval₂ (Int.castRingHom ℝ) 0 (1 : Polynomial ℤ)
    rw [eval₂_zero, eval₂_one]
    exact zero_ne_one

set_option linter.style.longLine false in
noncomputable def realRootRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@dvd_of_real_eval_zero)
    (type_of% (realize rootSignature (fun _ x p => p.eval₂ (Int.castRingHom ℝ) x)
      (fun e => nomatch e))) Type Unit where
  unitName := `D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial.dvd_of_real_eval_zero.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial.rootFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rootArena⟩
  objectArena := .source ⟨rootArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rootArena ⟨rootFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rootSignature (fun _ x p => p.eval₂ (Int.castRingHom ℝ) x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryThresholdPolynomial
