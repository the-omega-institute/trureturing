import D5.S3.Geometry.FiniteGeometry.LiFullCharacter.FullSpectrumBound
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.PUnit
import Reg.Support.SingleDependentReadout

/-! The endpoint reads the power of two at the residual rank increased by one.
The spectrum hypothesis still ranges over every required mass and all ambient flats. -/

namespace Reg.D5.S3.Geometry.FiniteGeometry.LiFullCharacter.FullSpectrumBound

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.FiniteGeometry.LiFullCharacter
open LeanInformationAudit Module Submodule

set_option autoImplicit false

universe uK uE uι

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ e => 2 ^ e) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {K : Type uK} {E : Type uE} {ι : Type uι}
    [Field K] [AddCommGroup E] [Module K E] [Fintype ι] [FiniteDimensional K E]
    (v : ι → E) (_hnonzero : ∀ i, v i ≠ 0)
    (_hspan : span K (Set.range v) = ⊤) (r : ℕ) (_hr : r ≤ finrank K E)
    (_hfull : ∀ m ≤ Fintype.card ι - r, ∃ W : Submodule K E,
      finrank K W = finrank K E - r ∧ mass v W = m),
    Fintype.card ι - r + 1 < R.readout () () (finrank K E - r + 1)

private theorem erased_fails : ¬ arena.{uK, uE, uι}.Law erased := by
  intro law
  let K := ULift.{uK} ℚ
  let E := PUnit.{uE + 1}
  let ι := ULift.{uι} (Fin 0)
  let v : ι → E := fun _ => 0
  have hspan : span K (Set.range v) = ⊤ := Subsingleton.elim _ _
  have hrank : finrank K E = 0 := Module.finrank_zero_of_subsingleton
  have hspectrum : ∀ m ≤ Fintype.card ι - 0, ∃ W : Submodule K E,
      finrank K W = finrank K E - 0 ∧ mass v W = m := by
    intro m hm
    have hmzero : m = 0 := by simpa [ι] using hm
    subst m
    refine ⟨⊤, by simp, ?_⟩
    classical
    simp [mass, ι]
  have hbad := law v (fun i => Fin.elim0 i.down) hspan 0 (Nat.zero_le _) hspectrum
  exact (Nat.not_lt_zero _) hbad

def evidence : Registration arena.{uK, uE, uι}
    (type_of% @_root_.D5.S3.Geometry.FiniteGeometry.LiFullCharacter.fullSpectrumBound.{uK, uE, uι}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fullSpectrumBound, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 0, 1, by decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Geometry.FiniteGeometry.LiFullCharacter.fullSpectrumBound.{uK, uE, uι})
    (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.FiniteGeometry.LiFullCharacter.fullSpectrumBound.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.LiFullCharacter.FullSpectrumBound.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ e => 2 ^ e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.LiFullCharacter.FullSpectrumBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.FiniteGeometry.LiFullCharacter.FullSpectrumBound
