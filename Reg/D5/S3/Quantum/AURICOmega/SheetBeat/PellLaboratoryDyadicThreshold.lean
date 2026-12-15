import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of comparison polynomial evaluation. -/

open LeanInformationAudit Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicBlockTransport
  (BlockCoordinates)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
  (eval_comparisonPolynomial_at)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.Mod8Residue2
  (comparisonPolynomial)

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (List (Fin 3))
    (fun _ => Fin 3) (fun _ => Polynomial ℤ)

def actual : Realization signature :=
  realize signature (fun _ rows side => comparisonPolynomial rows side) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def comparisonArena : Arena where
  signature := signature
  Law family := ∀ {R : Type} [CommRing R] (r : R) (rows : List (Fin 3)) (side : Fin 3),
    eval₂RingHom (Int.castRingHom R) r (family.readout () rows side) =
      BlockCoordinates.read (BlockCoordinates.step r
        (rows.foldl (BlockCoordinates.step r) BlockCoordinates.seed) side)

private theorem eval_empty_zero :
    eval₂RingHom (Int.castRingHom ℤ) 1 (comparisonPolynomial [] 0) = -175 := by
  rw [eval_comparisonPolynomial_at]
  norm_num [BlockCoordinates.read, BlockCoordinates.step, BlockCoordinates.pinch,
    BlockCoordinates.square, BlockCoordinates.seed]

private theorem eval_empty_two :
    eval₂RingHom (Int.castRingHom ℤ) 1 (comparisonPolynomial [] 2) = -150 := by
  rw [eval_comparisonPolynomial_at]
  norm_num [BlockCoordinates.read, BlockCoordinates.step, BlockCoordinates.pinch,
    BlockCoordinates.square, BlockCoordinates.seed, Fin.isValue]

private theorem rejectsZero : ¬ comparisonArena.Law rejected := by
  intro h
  have hzero := h (R := ℤ) 1 [] 0
  change eval₂RingHom (Int.castRingHom ℤ) 1 0 = _ at hzero
  rw [← eval_comparisonPolynomial_at, eval_empty_zero, map_zero] at hzero
  norm_num at hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨[], 0, 2, ?_⟩
  intro h
  change comparisonPolynomial [] 0 = comparisonPolynomial [] 2 at h
  have he := congrArg (eval₂RingHom (Int.castRingHom ℤ) 1) h
  rw [eval_empty_zero, eval_empty_two] at he
  norm_num at he

def comparisonFamily :
    Registration comparisonArena (type_of% @eval_comparisonPolynomial_at) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eval_comparisonPolynomial_at, rejected, rejectsZero⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    comparisonArena.Law actual rejected rejectsZero
  dependence := dependence

set_option linter.style.longLine false in
def comparisonRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@eval_comparisonPolynomial_at)
    (type_of% (realize signature (fun _ rows side => comparisonPolynomial rows side)
      (fun e => nomatch e)))
    Type Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.eval_comparisonPolynomial_at.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.comparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨comparisonArena⟩
  objectArena := .source ⟨comparisonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source comparisonArena ⟨comparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ rows side => comparisonPolynomial rows side)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
end

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold

open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.Mod8Residue2
  (eval_comparisonPolynomial_eq_four)

private def residueArena : Arena where
  signature := signature
  Law family := ∀ (rows : List (Fin 3)) (row : Fin 3), (row = 0 ∨ row = 1) →
    (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 8)) 2)
      (family.readout () rows row) = 4

private theorem residueRejectsZero : ¬ residueArena.Law rejected := by
  intro h
  have hz := h [] 0 (.inl rfl)
  change (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 8)) 2) 0 = 4 at hz
  rw [map_zero] at hz
  exact (by decide : (0 : ZMod 8) ≠ 4) hz

def residueFamily :
    Registration residueArena (type_of% @eval_comparisonPolynomial_eq_four) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eval_comparisonPolynomial_eq_four, rejected, residueRejectsZero⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    residueArena.Law actual rejected residueRejectsZero
  dependence := dependence

set_option linter.style.longLine false in
def residueRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@eval_comparisonPolynomial_eq_four)
    (type_of% (realize signature (fun _ rows side => comparisonPolynomial rows side)
      (fun e => nomatch e))) Type Unit where
  unitName := `D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.Mod8Residue2.eval_comparisonPolynomial_eq_four.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.residueFamily
  realizationSource := none
  generated := false
  arena := .source ⟨residueArena⟩
  objectArena := .source ⟨residueArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source residueArena ⟨residueFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ rows side => comparisonPolynomial rows side)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
end

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold

open _root_.D5.S3.Quantum.AURICOmega.SheetBeat
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryBellGap (score)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
  (side_comparison_of_hit)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.RationalLabTransfer (chronologicalRows)

private abbrev chronologicalSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => List (Fin 64)) (fun _ => List (Fin 3))

private def chronologicalActual : Realization chronologicalSignature :=
  realize chronologicalSignature (fun _ _ gs => chronologicalRows gs) (fun e => nomatch e)

private def chronologicalRejected : Realization chronologicalSignature :=
  realize chronologicalSignature (fun _ _ _ => []) (fun e => nomatch e)

private def chronologicalArena : Arena where
  signature := chronologicalSignature
  Law family := ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → ∀ (gs : List (Fin 64)), gs ≠ [] →
    score c gs ^ 2 = 196 / 25 →
    ∃ (rows : List (Fin 3)) (side : Fin 3),
      family.readout () () gs = rows ++ [side] ∧
      (side = 0 ∨ side = 1) ∧ (comparisonPolynomial rows side).eval₂
        (Int.castRingHom ℝ) ((1 - c) / 2) = 0

open private gate_eq_table from
  D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction evaluates the exact rational four-by-four matrix fold for gate 52.
private theorem fullRetentionHit : score 1 [52] ^ 2 = 196 / 25 := by
  have h : (RationalLabTransfer.laboratoryFold 1 [52] PellBellReadoutCap.laboratorySeed *
      RationalLabTransfer.laboratoryBell).trace = (14 / 5 : ℚ) := by
    simp only [RationalLabTransfer.laboratoryFold, List.foldl_cons, List.foldl_nil,
      gate_eq_table]
    decide +kernel
  rw [← Rat.cast_one, score, ← RationalLabTransfer.cast_laboratoryFold,
    ← RationalLabTransfer.cast_laboratoryBell, ← map_mul]
  have htrace : ∀ A : RationalLabTransfer.Mat, (RationalLabTransfer.castMat A).trace =
      (A.trace : ℝ) := by
    intro A
    simp [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply]
  rw [htrace, h]
  norm_num

private theorem chronologicalRejectsEmpty : ¬ chronologicalArena.Law chronologicalRejected := by
  intro h
  obtain ⟨rows, side, hrows, _, _⟩ :=
    h (c := 1) zero_le_one le_rfl [52] (by simp) fullRetentionHit
  change [] = rows ++ [side] at hrows
  simpa using congrArg List.length hrows

def chronologicalFamily : Registration chronologicalArena (type_of% @side_comparison_of_hit) where
  actual := chronologicalActual
  bridge := Iff.rfl
  variation := ⟨@side_comparison_of_hit, chronologicalRejected, chronologicalRejectsEmpty⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    chronologicalArena.Law chronologicalActual chronologicalRejected chronologicalRejectsEmpty
  dependence := by
    intro _
    refine ⟨(), [], [0], ?_⟩
    change chronologicalRows [] ≠ chronologicalRows [0]
    intro h
    have hlen := congrArg List.length h
    simp [RationalLabTransfer.chronologicalRows_length] at hlen

set_option linter.style.longLine false in
def chronologicalRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@side_comparison_of_hit)
    (type_of% (realize chronologicalSignature (fun _ _ gs => chronologicalRows gs)
      (fun e => nomatch e))) Type Unit where
  unitName := `D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.side_comparison_of_hit.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold.chronologicalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨chronologicalArena⟩
  objectArena := .source ⟨chronologicalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chronologicalArena ⟨chronologicalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize chronologicalSignature (fun _ _ gs => chronologicalRows gs)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryBellGap
  (empty_score zero_gate_eight_score)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellLaboratoryDyadicThreshold
  (no_hit_of_side_certificate)


private abbrev scoreSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ
    (fun _ => List (Fin 64)) (fun _ => ℝ)

private def scoreActual : Realization scoreSignature :=
  realize scoreSignature (fun _ c gs => score c gs) (fun e => nomatch e)

private def scoreRejected : Realization scoreSignature :=
  realize scoreSignature (fun _ _ _ => 14 / 5) (fun e => nomatch e)

private def arena : Arena where
  signature := scoreSignature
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

private theorem rejectsConstant : ¬ arena.Law scoreRejected := by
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

private theorem scoreDependence : ObservationalDependence scoreSignature scoreActual := by
  intro i
  cases i
  refine ⟨0, [], [8], ?_⟩
  change score 0 [] ≠ score 0 [8]
  rw [empty_score, zero_gate_eight_score]
  norm_num

def sideCertificateFamily : Registration arena (type_of% @no_hit_of_side_certificate) where
  actual := scoreActual
  bridge := Iff.rfl
  variation := ⟨@no_hit_of_side_certificate, scoreRejected, rejectsConstant⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law scoreActual scoreRejected rejectsConstant
  dependence := scoreDependence

set_option linter.style.longLine false in
def sideCertificateRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@no_hit_of_side_certificate)
    (type_of% (realize scoreSignature (fun _ c gs => score c gs) (fun e => nomatch e)))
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
  readout := some (realize scoreSignature (fun _ c gs => score c gs) (fun e => nomatch e))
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
