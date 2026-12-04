import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.FourGapCubeAgreement
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.FourGapCubeAgreement
open _root_.D5.S3.Observer.Conditioning.FourGapCubeAgreement
open _root_.D5.S3.Observer.Conditioning.NoisyCubeIntegerAgreement
open _root_.D5.S3.Observer.Conditioning.NonwrappingCubePhaseFits
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit


abbrev cubeSignature := SingleDependentReadout.signature Unit (fun _ => Window 6) (fun _ => ℕ)
def measured : Realization cubeSignature :=
  realize cubeSignature (fun _ _ p => observed p) (fun e => nomatch e)
def erased : Realization cubeSignature :=
  realize cubeSignature (fun _ _ _ => 64) (fun e => nomatch e)

private def phase : Phase := ((1 / 5 : ℝ) : Phase)

private theorem clears : fourGap phase 0 := by
  intro k nz small
  rw [mul_zero, norm_pos_iff]
  intro vanish
  change k • (((1 / 5 : ℝ)) : Phase) = 0 at vanish
  rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at vanish
  obtain ⟨n, hn⟩ := vanish
  simp only [zsmul_eq_mul, mul_one] at hn
  have eq : 5 * n = k := by
    exact_mod_cast (show (5 : ℝ) * n = k by linarith)
  obtain ⟨_, _⟩ := abs_le.mp small
  omega

private def preparation (a : Phase) : Window 6 :=
  ⟨⟨fun _ => false, phase, a, fun _ => 0⟩, 0⟩

private theorem count (a : Phase) : observed (preparation a) = if a = 0 then 64 else 0 := by
  classical
  change (Finset.univ.filter fun x : Word 6 =>
    ‖a + (∑ _i ∈ x, (0 : Phase)) - (0 : ℤ) • phase‖ ≤ 0).card = _
  by_cases h : a = 0 <;> simp [h, Word]

private theorem depends : ObservationalDependence cubeSignature measured := by
  intro _
  refine ⟨(), preparation 0, preparation phase, ?_⟩
  have pos := clears 1 (by decide) (by decide)
  have nz : phase ≠ 0 := by simpa using pos
  change observed (preparation 0) ≠ observed (preparation phase)
  simp [count, nz]

abbrev cubeArena : Arena where
  signature := cubeSignature
  Law observer := ∀ (p : Window 6), 0 ≤ p.radius → fourGap p.trial.contrast p.radius →
    (∃ (c : ℤ) (e : Fin 6 → ℤ), (∀ i, |e i| ≤ 1) ∧ observer.readout () () p ≤ integerScore p.trial c e) ∧
    ∀ (c : ℤ) (e : Fin 6 → ℤ), integerScore p.trial c e ≤ noisyScore (install p.trial c e) p.radius

private theorem erased_fails : ¬cubeArena.Law erased := by
  intro law
  classical
  let t : Trial 6 := ⟨fun x => decide ((0 : Fin 6) ∈ x ∧ (1 : Fin 6) ∈ x), phase, 0, fun _ => 0⟩
  obtain ⟨c, e, _, bound⟩ := (law (⟨t, 0⟩ : Window 6) le_rfl clears).1
  let hits := Finset.univ.filter fun x : Word 6 =>
    c + (∑ i ∈ x, e i) = (if t.role x then (1 : ℤ) else 0)
  have lower : 64 ≤ hits.card := bound
  have upper := Finset.card_le_univ hits
  have full : hits = Finset.univ := by
    apply Finset.eq_univ_of_card
    have size : Fintype.card (Word 6) = 64 := by simp [Word]
    omega
  have atWord (x : Word 6) : c + (∑ i ∈ x, e i) = (if t.role x then (1 : ℤ) else 0) := by
    have mem : x ∈ hits := full ▸ Finset.mem_univ x
    exact (Finset.mem_filter.mp mem).2
  have a := atWord ∅
  have b := atWord {0}
  have d := atWord {1}
  have f := atWord {0, 1}
  have ne : (0 : Fin 6) ≠ 1 := by decide
  simp [t, ne, Ne.symm ne] at a b d f
  omega

def registrationEvidence : Registration cubeArena (type_of% (@four_gap_agreement)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@four_gap_agreement, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity cubeArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_gap_agreement) (Realization cubeSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.FourGapCubeAgreement.four_gap_agreement.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.FourGapCubeAgreement.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cubeArena⟩
  objectArena := .source ⟨cubeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubeArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cubeSignature (fun _ _ p => observed p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the number of measured circle residuals in the supplied closed angular window.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.FourGapCubeAgreement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","fn","arg","arg","body","arg","body","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.FourGapCubeAgreement
