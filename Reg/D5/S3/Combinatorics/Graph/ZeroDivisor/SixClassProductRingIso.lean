import D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassProductRingIso
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Ring.ULift

/-! The invariant support of a six-class vertex under the native graph isomorphism. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassProductRingIso

open _root_.D5.S3.Combinatorics.Graph.ZeroDivisor
open _root_.D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassProductRingIso
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u v

noncomputable section

private abbrev signature : Signature where
  Params := Σ K : Fin 3 → Type v, ∀ i, Fintype (K i)
  State p :=
    letI := p.2
    SixClassSupportGraph.Vertex (Fintype.card (p.1 0) - 1) (Fintype.card (p.1 1) - 1)
      (Fintype.card (p.1 2) - 1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Finset (Fin 3)
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{v} :=
  realize signature (fun _ _ x => SixClassSupportGraph.support x) (fun e => nomatch e)

private def rejected : Realization signature.{v} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{v}
  Law S := ∀ {R : Type u} [CommRing R] {K : Fin 3 → Type v} [∀ i, CommRing (K i)]
      [∀ i, Nontrivial (K i)] [∀ i, Fintype (K i)] [∀ i, NoZeroDivisors (K i)]
      (e : R ≃+* ∀ i, K i),
    ∃ f : SixClassSupportGraph.H (Fintype.card (K 0) - 1) (Fintype.card (K 1) - 1)
        (Fintype.card (K 2) - 1) ≃g Support.graph R,
      ∀ x, Support.support e (f x).1 = S.readout () ⟨K, inferInstance⟩ x

private abbrev Factor := ULift.{v} (ZMod 2)

private theorem factor_card : Fintype.card Factor.{v} = 2 := by
  simp [Factor, ZMod.card]

private def single (i : Fin 3) :
    signature.State ⟨fun _ => Factor.{v}, fun _ => inferInstance⟩ :=
  Sum.inr ⟨i, ⟨0, by
    change 0 < (![Fintype.card Factor.{v} - 1, Fintype.card Factor.{v} - 1,
      Fintype.card Factor.{v} - 1] : Fin 3 → ℕ) i
    rw [factor_card]
    fin_cases i <;> decide⟩⟩

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  let K : Fin 3 → Type v := fun _ => Factor.{v}
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let R := ULift.{u} (Fin 3 → ZMod 2)
  let e : R ≃+* (∀ i, K i) :=
    ULift.ringEquiv.trans (RingEquiv.piCongrRight fun _ => ULift.ringEquiv.symm)
  obtain ⟨f, hf⟩ := h e
  have hz := hf (single.{v} 0)
  have hn : (f (single.{v} 0)).1 ≠ 0 := (f (single.{v} 0)).2.1
  apply hn
  apply e.injective
  rw [map_zero]
  funext i
  have hi : i ∉ Support.support e (f (single.{v} 0)).1 := by
    rw [hz]
    simp [rejected, realize]
  by_contra hzero
  apply hi
  simp only [Support.support, Support.coordinateSupport, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact hzero

def evidence :
    Registration arena.{u, v} (type_of% @exists_support_preserving_iso.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_support_preserving_iso, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    refine ⟨⟨fun _ => Factor.{v}, fun _ => inferInstance⟩, single 0, single 1, ?_⟩
    change ({0} : Finset (Fin 3)) ≠ {1}
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_support_preserving_iso.{u, v}) (Realization signature.{v}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassProductRingIso.exists_support_preserving_iso.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassProductRingIso.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => SixClassSupportGraph.support x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassProductRingIso
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassProductRingIso
