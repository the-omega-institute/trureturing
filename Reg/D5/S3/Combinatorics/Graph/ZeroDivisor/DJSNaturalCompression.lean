import D5.S3.Combinatorics.Graph.ZeroDivisor.DJSNaturalCompression
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Ring.ULift
import Reg.Support.DependentFamily

/-! The equivalence relation selected by a compression determines which pairs must be
associated by units. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.DJSNaturalCompression

open _root_.D5.S3.Combinatorics.Graph.ZeroDivisor.DJSNaturalCompression
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

noncomputable section

private abbrev signature : Signature where
  Params := Type u
  State _ := FiniteZeroProductCompression.{u}
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ A := ∀ [Ring A] [Finite A], Setoid A
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ A C => @C.rel A) (fun e => nomatch e)

private def indiscrete : Realization signature.{u} :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law S := ∀ (C : FiniteZeroProductCompression.{u}) {A : Type u} [Ring A] [Finite A]
    {a b : A}, (S.readout () A C).r a b →
      ∃ U V : Aˣ, a = b * (U : A) ∧ a = (V : A) * b

private def equalityCompression : FiniteZeroProductCompression.{u} where
  rel _ := ⊥
  map_rel {_ _ _ _ _ _} f {_ _} h := congrArg f h
  zero_iff {_ _ _ a a' b b'} ha hb := by
    rw [show a = a' from ha, show b = b' from hb]

private def signedCompression : FiniteZeroProductCompression.{u} where
  rel _ := {
    r := fun a b => a = b ∨ a = -b
    iseqv := ⟨fun _ => Or.inl rfl, by
      intro a b h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg]), by
      intro a b c hab hbc
      rcases hab with h | h <;> rcases hbc with k | k
      · exact Or.inl (h.trans k)
      · exact Or.inr (h.trans k)
      · exact Or.inr (by rw [h, k])
      · exact Or.inl (by rw [h, k, neg_neg])⟩ }
  map_rel {_ _ _ _ _ _} f {_ _} h := by
    rcases h with h | h
    · exact Or.inl (congrArg f h)
    · exact Or.inr ((congrArg f h).trans (map_neg f _))
  zero_iff ha hb := by
    rcases ha with h | h <;> rcases hb with k | k <;> simp [h, k, neg_mul, mul_neg]

private theorem indiscrete_fails : ¬ arena.{u}.Law indiscrete := by
  intro h
  let A := ULift.{u} (ZMod 2)
  obtain ⟨U, _, hU, _⟩ := h equalityCompression (A := A) (a := 1) (b := 0) trivial
  exact one_ne_zero (hU.trans (zero_mul _))

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let A := ULift.{u} (ZMod 3)
  refine ⟨A, equalityCompression, signedCompression, ?_⟩
  intro h
  have hEq : (@equalityCompression.rel A _ _).r (1 : A) (-1) := by
    have hSetoid := congrFun (congrFun h (inferInstance : Ring A)) (inferInstance : Finite A)
    change (@equalityCompression.rel A _ _) = (@signedCompression.rel A _ _) at hSetoid
    rw [hSetoid]
    exact Or.inr (neg_neg (1 : A)).symm
  have hNe : (1 : A) ≠ -1 := by decide
  change (1 : A) = -1 at hEq
  exact hNe hEq

def evidence : Registration arena.{u} (type_of% @exists_units_of_equivalent.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_units_of_equivalent.{u}, indiscrete, indiscrete_fails⟩
  sensitivity := ⟨fun i => ⟨indiscrete, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, indiscrete_fails⟩, fun e => nomatch e⟩
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_units_of_equivalent.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroDivisor.DJSNaturalCompression.exists_units_of_equivalent.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.DJSNaturalCompression.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ A C => @C.rel A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroDivisor.DJSNaturalCompression
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain",
        "fn", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      stateOperand := some #["fn", "arg"]
      functionOperand := false
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.DJSNaturalCompression
