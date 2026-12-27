import D5.S1.Dynamics.Symbolic.BlockInflation.WallImages
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales

/-! Observation of iterates and of shifted walls. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S1.Dynamics.Symbolic.BlockInflation.WallImages

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales
open _root_.D5.S1.Dynamics.Symbolic.BlockInflation.WallImages
open Reg.D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales (multIndep_two_three)

private theorem hasRadius_id : HasRadius 0 id where
  loc x y i h := h i (by simp) (by simp)
  shift _ _ := rfl

namespace Iterates

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    ((ℤ → Bool) → ℤ → Bool) (fun _ => ℕ) (fun _ => (ℤ → Bool) → ℤ → Bool)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ F t => F^[t])
    (fun e => nomatch e)

/-- Every iterate is replaced by a map that marks the origin. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ v => decide (v = 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {F : (ℤ → Bool) → ℤ → Bool} {r : ℕ} (_ : HasRadius r F) (t : ℕ),
    HasRadius (r * t) (T.readout () F t)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := congrFun ((law hasRadius_id 0).shift 1 fun _ => false) 0
  exact absurd h (by simp [rejected, realize])

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨fun x i => !(x i), (0 : ℕ), (1 : ℕ), fun h => ?_⟩
  exact Bool.false_ne_true (congrFun (congrFun h fun _ => false) 0)

noncomputable def source : Registration arena (type_of% @hasRadius_iterate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@hasRadius_iterate, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hasRadius_iterate)
    (Realization signature) Unit Unit where
  unitName := .str ``hasRadius_iterate "__information_unit"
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
      (fun _ F t => F^[t])
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.WallImages
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Iterates

namespace Walls

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    ℤ (fun _ => ℤ) (fun _ => ℤ → Bool)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ p s => wall false (s + p))
    (fun e => nomatch e)

/-- Every shifted wall is replaced by a constant. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {F : (ℤ → Bool) → ℤ → Bool} {r : ℕ} (_ : HasRadius r F)
    (_ : HasClosePairs (scaleSet F)),
    (∃ α, (∀ a, F (fun _ => a) = fun _ => α) ∧ ∀ c s, F (wall c s) = fun _ => α) ∨
    (∃ p q : ℤ, (∀ a, F (fun _ => a) = fun _ => a) ∧ ∀ s,
      F (wall false s) = T.readout () p s ∧ F (wall true s) = wall true (s + q)) ∨
    ∃ p : ℤ, (∀ a, F (fun _ => a) = fun _ => !a) ∧ ∀ c s, F (wall c s) = wall (!c) (s + p)

private theorem mem_scaleSet_id {b : ℕ} (hb : 1 ≤ b) : b ∈ scaleSet (id : (ℤ → Bool) → ℤ → Bool) :=
  ⟨hb, fun x => by rw [Function.iterate_id]; rfl⟩

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  rcases law hasRadius_id fun K B h hh => exists_close_pair (mem_scaleSet_id one_le_two)
    (mem_scaleSet_id (by norm_num : 1 ≤ 3)) (by norm_num) (by norm_num) multIndep_two_three hh K B
    with ⟨α, h, -⟩ | ⟨p, q, -, h⟩ | ⟨p, h, -⟩
  · exact Bool.false_ne_true ((congrFun (h false) 0).trans (congrFun (h true) 0).symm)
  · exact absurd (congrFun (h 0).1 (-1)) (by simp [wall, rejected, realize])
  · exact absurd (congrFun (h false) 0) (by simp)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(0 : ℤ), (0 : ℤ), (1 : ℤ), fun h => ?_⟩
  have h1 : wall false (0 + 0) 0 = wall false (1 + 0) 0 := congrFun h 0
  exact absurd h1 (by decide)

noncomputable def source : Registration arena (type_of% @image_const_wall) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@image_const_wall, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@image_const_wall)
    (Realization signature) Unit Unit where
  unitName := .str ``image_const_wall "__information_unit"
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
      (fun _ p s => wall false (s + p))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BlockInflation.WallImages
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "arg", "fn", "arg", "arg", "body", "arg", "body", "arg",
        "body", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Walls

end Reg.D5.S1.Dynamics.Symbolic.BlockInflation.WallImages
