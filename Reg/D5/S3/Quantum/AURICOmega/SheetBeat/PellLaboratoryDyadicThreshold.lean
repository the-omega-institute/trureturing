import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the score in the dyadic side-certificate transfer. -/

open LeanInformationAudit Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryBellGap
  (score empty_score zero_gate_eight_score)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport
  (BlockCoordinates)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
  (no_hit_of_side_certificate)

noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ
    (fun _ => List (Fin 64)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ c gs => score c gs) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 14 / 5) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law F := ∀ {R : Type} [CommRing R] (r : R),
    (∀ (rows : List (Fin 3)) (side : Fin 3), (side = 0 ∨ side = 1) →
      BlockCoordinates.read (BlockCoordinates.step r
        (rows.foldl (BlockCoordinates.step r) BlockCoordinates.seed) side) ≠ 0) →
    ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → ∀ gs : List (Fin 64), gs ≠ [] →
    ∀ {Q : Polynomial ℤ}, Q.IsPrimitive → Irreducible (Q.map (Int.castRingHom ℚ)) →
      Q.eval₂ (Int.castRingHom ℝ) ((1 - c) / 2) = 0 →
      Q.eval₂ (Int.castRingHom R) r = 0 →
      F.readout () c gs ^ 2 ≠ 196 / 25

open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport.BlockCoordinates in
private def residueThreeStates : Fin 3 → BlockCoordinates (ZMod 3) :=
  ![seed, ⟨2, 2, 1, 0, 0⟩, ⟨1, 1, 0, 1, 1⟩]

open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport.BlockCoordinates in
private theorem residueThreeCertificate (rows : List (Fin 3)) (side : Fin 3)
    (hside : side = 0 ∨ side = 1) :
    read (step (2 : ZMod 3) (rows.foldl (step 2) seed) side) ≠ 0 := by
  have closed : ∀ i row, ∃ j, step 2 (residueThreeStates i) row = residueThreeStates j := by
    decide +kernel
  have nonzero : ∀ i row, (row = 0 ∨ row = 1) → read (step 2 (residueThreeStates i) row) ≠ 0 := by
    decide +kernel
  have fold_closed (front : List (Fin 3)) (i : Fin 3) :
      ∃ j, front.foldl (step 2) (residueThreeStates i) = residueThreeStates j := by
    induction front generalizing i with
    | nil => exact ⟨i, rfl⟩
    | cons row rest ih =>
      obtain ⟨j, hj⟩ := closed i row
      rw [List.foldl_cons, hj]
      exact ih j
  change read (step 2 (rows.foldl (step 2) (residueThreeStates 0)) side) ≠ 0
  obtain ⟨i, hi⟩ := fold_closed rows 0
  rw [hi]
  exact nonzero i side hside

private theorem rejectsConstant : ¬ arena.Law rejected := by
  intro law
  let Q : Polynomial ℤ := C 2 * X - 1
  have hprim : Q.IsPrimitive := by
    intro d hd
    obtain ⟨f, hf⟩ := hd
    have h := congrArg (fun p : Polynomial ℤ => p.coeff 0) hf
    have hd' : d ∣ (-1 : ℤ) := ⟨f.coeff 0, by simpa [Q, coeff_C_mul] using h⟩
    exact isUnit_of_dvd_unit hd' (by simp)
  have hirr : Irreducible (Q.map (Int.castRingHom ℚ)) := by
    apply Polynomial.irreducible_of_degree_eq_one
    have hQ : Q.map (Int.castRingHom ℚ) = C 2 * X + C (-1) := by
      simp [Q, sub_eq_add_neg, C_ofNat]
    rw [hQ]
    compute_degree!
  have hreal : Q.eval₂ (Int.castRingHom ℝ) ((1 - (0 : ℝ)) / 2) = 0 := by
    norm_num [Q, eval₂_sub, eval₂_mul]
  have hresidue : Q.eval₂ (Int.castRingHom (ZMod 3)) 2 = 0 := by
    norm_num [Q, eval₂_sub, eval₂_mul]
    decide +kernel
  have h := law (2 : ZMod 3) residueThreeCertificate (c := 0) le_rfl zero_le_one
    [8] (by decide) (Q := Q) hprim hirr hreal hresidue
  apply h
  change (14 / 5 : ℝ) ^ 2 = 196 / 25
  norm_num

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, [], [8], ?_⟩
  change score 0 [] ≠ score 0 [8]
  rw [empty_score, zero_gate_eight_score]
  norm_num

def sideCertificateFamily : Registration arena (type_of% @no_hit_of_side_certificate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@no_hit_of_side_certificate, rejected, rejectsConstant⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejectsConstant
  dependence := dependence

set_option linter.style.longLine false in
def sideCertificateRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@no_hit_of_side_certificate)
    (type_of% (realize signature (fun _ c gs => score c gs) (fun e => nomatch e)))
    Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.no_hit_of_side_certificate.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.sideCertificateFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sideCertificateFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c gs => score c gs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
end
