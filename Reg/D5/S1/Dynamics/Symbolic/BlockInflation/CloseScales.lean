import D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Reg.Support.UniverseSingleReadout

/-! Observation of the sum of a scale and a gap. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales

theorem multIndep_two_three : MultIndep 2 3 := fun m n h => by
  have hm : m = 0 := by
    by_contra hm
    have h2 : 2 ∣ 3 ^ n := h ▸ dvd_pow_self 2 hm
    exact absurd (Nat.prime_two.dvd_of_dvd_pow h2) (by norm_num)
  subst hm
  exact ⟨rfl, by simpa using h.symm⟩

namespace Pairs

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    ℕ (fun _ => ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ b t => b + t)
    (fun e => nomatch e)

/-- Every sum is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {S : Submonoid ℕ} {α β : ℕ} (_ : α ∈ S) (_ : β ∈ S) (_ : 2 ≤ α) (_ : 2 ≤ β)
    (_ : MultIndep α β) {h : ℕ} (_ : 0 < h) (K B : ℕ),
    ∃ b ∈ S, ∃ t, 1 ≤ t ∧ T.readout () b t ∈ S ∧ B ≤ b ∧ h ∣ t ∧ K * t ≤ b

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨b, -, t, -, h, -⟩ := law (S := nonZeroDivisors ℕ) (α := 2) (β := 3)
    (mem_nonZeroDivisors_of_ne_zero (by norm_num)) (mem_nonZeroDivisors_of_ne_zero (by norm_num))
    (by norm_num) (by norm_num) multIndep_two_three one_pos 0 0
  exact nonZeroDivisors.ne_zero h rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(0 : ℕ), (0 : ℕ), (1 : ℕ), fun h => ?_⟩
  have h1 : 0 + 0 = 0 + 1 := h
  omega

noncomputable def source : Registration arena (type_of% @exists_close_pair) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_close_pair, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_close_pair)
    (Realization signature) Unit Unit where
  unitName := .str ``exists_close_pair "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ b t => b + t)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales
    definition := none
    coordinates := #[12]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Pairs

end Reg.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales
