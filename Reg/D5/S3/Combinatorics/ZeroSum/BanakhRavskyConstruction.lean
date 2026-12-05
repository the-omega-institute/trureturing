import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.ZeroSum.BanakhRavskyConstruction

set_option autoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.ZeroSum.BanakhRavsky

namespace Reg.D5.S3.Combinatorics.ZeroSum.BanakhRavskyConstruction

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Finset ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ k => A k) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ}, 1 ≤ k →
    (Decomposable (R.readout () () k) ∧ (A k).card = k + 7 ∧ z (A k) = k + 3) ∧
    (Decomposable (AReal k) ∧ (AReal k).card = k + 7 ∧ z (AReal k) = k + 3)

private def empty : Realization signature :=
  realize signature (fun _ _ _ => (∅ : Finset ℤ)) (fun e => nomatch e)

private theorem empty_rejected : ¬ arena.Law empty := by
  intro h
  have hd := (h (k := 1) (by decide)).1.1
  simpa [empty, realize] using hd.1

private theorem role_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 1, 2, ?_⟩
  change A 1 ≠ A 2
  intro eq
  have h1 := (construction (k := 1) (by decide)).1.2.1
  have h2 := (construction (k := 2) (by decide)).1.2.1
  rw [eq, h2] at h1
  omega

def family : Registration arena (type_of% (@construction)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@construction, empty, empty_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨empty, ?_, rfl, empty_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := role_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@construction) (Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.ZeroSum.BanakhRavsky.construction.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.ZeroSum.BanakhRavskyConstruction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => A k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.ZeroSum.BanakhRavskyConstruction
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "fn", "arg", "fn", "arg", "arg"], stateBinder := 0,
        functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.ZeroSum.BanakhRavskyConstruction
