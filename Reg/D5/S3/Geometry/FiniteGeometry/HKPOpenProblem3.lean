import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.FiniteGeometry.HKPOpenProblem3
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.GaloisField
import Reg.Support.DependentFamily

/-! Source-bound audit of both normalized mean limits. -/

namespace Reg.D5.S3.Geometry.FiniteGeometry.HKPOpenProblem3

open _root_.D5.S3.Geometry.FiniteGeometry.HKPOpenProblem3
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

universe u v

set_option linter.checkUnivs false in
private abbrev Params :=
  Σ I : Type u, Σ F : I → Type v, Σ _ : (i : I) → Field (F i), (i : I) → Fintype (F i)

private abbrev signature : Signature where
  Params := Params.{u, v}
  State p := p.1
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe (role : Bool) (p : Params.{u, v}) (i : p.1) : ℝ :=
  match role with
  | false =>
    (@pointMean (p.2.1 i) (p.2.2.1 i) (p.2.2.2 i) : ℝ) /
      ((@Fintype.card _ (p.2.2.2 i) : ℝ) * ((@Fintype.card _ (p.2.2.2 i) : ℝ) - 1) / 2)
  | true =>
    (@functionMean (p.2.1 i) (p.2.2.1 i) (p.2.2.2 i) : ℝ) /
      ((@Fintype.card _ (p.2.2.2 i) : ℝ) * ((@Fintype.card _ (p.2.2.2 i) : ℝ) - 1) / 2)

private def actual : Realization signature.{u, v} :=
  realize signature observe (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {I : Type u} (l : Filter I) (F : I → Type v)
    [field : ∀ i, Field (F i)] [finite : ∀ i, Fintype (F i)],
    Tendsto (fun i ↦ Fintype.card (F i)) l atTop →
      Tendsto (fun i ↦ R.readout false ⟨I, F, field, finite⟩ i) l (𝓝 (2 / Real.exp 1)) ∧
      Tendsto (fun i ↦ R.readout true ⟨I, F, field, finite⟩ i) l (𝓝 (2 / Real.exp 1))

private def intervention (role : Bool) : Realization signature.{u, v} :=
  realize signature (fun r p i ↦ if r = role then 0 else observe r p i)
    (fun e => nomatch e)

private instance primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

private abbrev GrowingField (n : ℕ) := GaloisField 2 (n + 1)

private noncomputable instance growingFintype (n : ℕ) : Fintype (GrowingField n) :=
  Fintype.ofFinite _

private theorem growing :
    Tendsto (fun n ↦ Fintype.card (GrowingField n)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 (n + 1) (by omega)]
  exact hn.trans (by have := Nat.lt_pow_self (a := 2) (n := n + 1) (by decide : 1 < 2); omega)

private theorem rejects (role : Bool) : ¬ arena.{u, v}.Law (intervention role) := by
  intro law
  let l : Filter (ULift.{u} ℕ) := Filter.map ULift.up atTop
  let F (n : ULift.{u} ℕ) := ULift.{v} (GrowingField n.down)
  let : ∀ n, Field (F n) := fun _ ↦ ULift.field
  let : ∀ n, Fintype (F n) := fun _ ↦ inferInstanceAs (Fintype (ULift (GrowingField _)))
  have hF : Tendsto (fun n ↦ Fintype.card (F n)) l atTop := by
    change Filter.map (fun n ↦ Fintype.card (F n)) (Filter.map ULift.up atTop) ≤ atTop
    rw [Filter.map_map]
    simpa [Tendsto, Function.comp_def, F] using growing
  have h := law l F hF
  have hz : Tendsto (fun _ : ULift.{u} ℕ ↦ (0 : ℝ)) l (𝓝 (2 / Real.exp 1)) := by
    cases role
    · simpa [intervention, realize] using h.1
    · simpa [intervention, realize] using h.2
  have he : (2 / Real.exp 1 : ℝ) = 0 := tendsto_nhds_unique hz tendsto_const_nhds
  exact (ne_of_gt (div_pos (by norm_num) (Real.exp_pos 1))) he

private instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private def SmallField (b : ULift.{u} Bool) : Type v :=
  if b.down then ULift.{v} (ZMod 3) else ULift.{v} (ZMod 2)

private abbrev smallField (b : ULift.{u} Bool) : Field (SmallField.{u, v} b) := by
  obtain ⟨b⟩ := b
  cases b
  · exact (inferInstance : Field (ULift (ZMod 2)))
  · exact (inferInstance : Field (ULift (ZMod 3)))

private abbrev smallFintype (b : ULift.{u} Bool) : Fintype (SmallField.{u, v} b) := by
  obtain ⟨b⟩ := b
  cases b
  · exact (inferInstance : Fintype (ULift (ZMod 2)))
  · exact (inferInstance : Fintype (ULift (ZMod 3)))

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro role
  refine ⟨⟨ULift.{u} Bool, SmallField.{u, v}, smallField, smallFintype⟩,
    ⟨false⟩, ⟨true⟩, ?_⟩
  let := smallField.{u, v} ⟨false⟩
  let := smallField.{u, v} ⟨true⟩
  let := smallFintype.{u, v} ⟨false⟩
  let := smallFintype.{u, v} ⟨true⟩
  have h2 : Fintype.card (SmallField.{u, v} ⟨false⟩) = 2 :=
    (Fintype.card_ulift _).trans (ZMod.card 2)
  have h3 : Fintype.card (SmallField.{u, v} ⟨true⟩) = 3 :=
    (Fintype.card_ulift _).trans (ZMod.card 3)
  have hp2 := (exactMeans (SmallField.{u, v} ⟨false⟩)).1
  have hp3 := (exactMeans (SmallField.{u, v} ⟨true⟩)).1
  have hf2 := (exactMeans (SmallField.{u, v} ⟨false⟩)).2
  have hf3 := (exactMeans (SmallField.{u, v} ⟨true⟩)).2
  cases role
  · change ((pointMean (SmallField.{u, v} ⟨false⟩) : ℝ) / _) ≠
      ((pointMean (SmallField.{u, v} ⟨true⟩) : ℝ) / _)
    rw [hp2, hp3, h2, h3]
    norm_num [show Nat.choose 4 3 = 4 by decide, show Nat.choose 7 3 = 35 by decide,
      show Nat.choose 9 4 = 126 by decide, show Nat.choose 13 4 = 715 by decide]
  · change ((functionMean (SmallField.{u, v} ⟨false⟩) : ℝ) / _) ≠
      ((functionMean (SmallField.{u, v} ⟨true⟩) : ℝ) / _)
    rw [hf2, hf3, h2, h3]
    norm_num

def family : Registration arena.{u, v} (type_of% @openProblem3.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨openProblem3, intervention false, rejects false⟩
  sensitivity := by
    constructor
    · intro r
      refine ⟨intervention r, ?_, rfl, rejects r⟩
      intro j h
      funext p i
      simp [actual, intervention, realize, h]
    · intro e
      exact nomatch e
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@openProblem3.{u, v}) (Realization signature.{u, v}) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.FiniteGeometry.HKPOpenProblem3.unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.HKPOpenProblem3.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := true
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.HKPOpenProblem3
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "fn", "fn", "arg", "body"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "fn", "arg", "body"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Geometry.FiniteGeometry.HKPOpenProblem3
