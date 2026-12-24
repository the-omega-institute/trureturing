import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.LinFu.Bijection

/-! The full ordered tuple on a permutation is the observation in both statements. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.LinFu.Bijection

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.LinFu
open _root_.D5.S3.Combinatorics.Permutation.LinFu.Callan.Inversion110

noncomputable section

private abbrev Quadruple := Nat × Nat × Nat × Nat

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Nat Avoiders (fun _ => Quadruple)

private def actual : Realization signature :=
  realize signature
    (fun _ _ p => (rmin p.1.1, lmin p.1.1, rmax p.1.1, asc p.1.1)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0, 0, 0, 0)) (fun e => nomatch e)

private def one : Avoiders 1 :=
  ⟨⟨[1], List.Perm.refl _⟩, by
    intro i j k hij hjk hk
    change k < 1 at hk
    omega⟩

private def inc : Avoiders 2 :=
  ⟨⟨[1, 2], List.Perm.refl _⟩, by
    intro i j k hij hjk hk
    change k < 2 at hk
    omega⟩

private def dec : Avoiders 2 :=
  ⟨⟨[2, 1], List.Perm.swap 1 2 []⟩, by
    intro i j k hij hjk hk
    change k < 2 at hk
    omega⟩

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨2, inc, dec, ?_⟩
  intro h
  have hfirst := congrArg Prod.fst h
  change 2 = 1 at hfirst
  omega

private theorem singleton_sequence (e : Sequences 1) : e.1 = [0] := by
  rcases e with ⟨xs, hv, hl⟩
  cases xs with
  | nil => simp at hl
  | cons a rest =>
    have hrest : rest = [] := by
      apply List.length_eq_zero_iff.mp
      simpa using hl
    have ha : a < 1 := hv.1.1
    have hz : a = 0 := by omega
    simp [hz, hrest]

private abbrev pointwiseArena : Arena where
  signature := signature
  Law r := ∀ {n : Nat} (p : Avoiders n),
    let e := (linFuEquiv n p).1
    r.readout () n p = (e.count 0, maxCount e, strictRmin e, repeatCount e)

private theorem rejected_pointwise : ¬ pointwiseArena.Law rejected := by
  intro h
  have Hone := congrArg Prod.fst (h one)
  simp [singleton_sequence (linFuEquiv 1 one), rejected, realize] at Hone

def pointwiseFamily : Registration pointwiseArena (type_of% @linFuEquiv_statistics) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨linFuEquiv_statistics, rejected, rejected_pointwise⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    pointwiseArena.Law actual rejected rejected_pointwise
  dependence := dependence

private abbrev existenceArena : Arena where
  signature := signature
  Law r := ∀ n : Nat, ∃ f : Avoiders n ≃ Sequences n, ∀ p,
    r.readout () n p = ((f p).1.count 0, maxCount (f p).1, strictRmin (f p).1, repeatCount (f p).1)

private theorem rejected_existence : ¬ existenceArena.Law rejected := by
  intro h
  obtain ⟨f, hf⟩ := h 1
  have Hone := congrArg Prod.fst (hf one)
  simp [singleton_sequence (f one), rejected, realize] at Hone

def existenceFamily : Registration existenceArena (type_of% @linFu_conjecture_4_2) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨linFu_conjecture_4_2, rejected, rejected_existence⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    existenceArena.Law actual rejected rejected_existence
  dependence := dependence

def pointwiseRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@linFuEquiv_statistics) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.LinFu.linFuEquiv_statistics.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Bijection.pointwiseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pointwiseArena⟩
  objectArena := .source ⟨pointwiseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pointwiseArena ⟨pointwiseFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ p => (rmin p.1.1, lmin p.1.1, rmax p.1.1, asc p.1.1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Bijection
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def existenceRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@linFu_conjecture_4_2) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.LinFu.linFu_conjecture_4_2.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.LinFu.Bijection.existenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨existenceArena⟩
  objectArena := .source ⟨existenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source existenceArena ⟨existenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ p => (rmin p.1.1, lmin p.1.1, rmax p.1.1, asc p.1.1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.LinFu.Bijection
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permutation.LinFu.Bijection
