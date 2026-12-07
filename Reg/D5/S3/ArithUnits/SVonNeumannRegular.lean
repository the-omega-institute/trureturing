import D5.S3.ArithUnits.SVonNeumannRegular
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Ring.ULift
import Reg.Support.DependentFamily

/-! Source registrations for the sum of two relative units in each criterion. -/

namespace Reg.D5.S3.ArithUnits.SVonNeumannRegular

open _root_.D5.S3.ArithUnits.SVonNeumannRegular
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section
universe u

private abbrev signature : Signature where
  Params := Σ R : Type u, Σ _ : CommRing R, R
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p v => by
    letI := p.2.1
    exact p.2.2 + v) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => p.2.2) (fun e => nomatch e)

private abbrev addArena : Arena where
  signature := signature.{u}
  Law r := ∀ {R : Type u} [ring : CommRing R] (S : Submonoid R),
    (∀ a b : R, SVNR S a → SVNR S b → SVNR S (a + b)) ↔
      (∀ a b : R, SUnit S a → SUnit S b → SVNR S (r.readout () ⟨R, ring, a⟩ b))

private abbrev subringArena : Arena where
  signature := signature.{u}
  Law r := ∀ {R : Type u} [ring : CommRing R] (S : Submonoid R),
    (∃ A : Subring R, (A : Set R) = {a | SVNR S a}) ↔
      (∀ a b : R, SUnit S a → SUnit S b → SVNR S (r.readout () ⟨R, ring, a⟩ b))

private theorem rejected_pair {R : Type u} [ring : CommRing R] (S : Submonoid R) :
    ∀ a b : R, SUnit S a → SUnit S b →
      SVNR S (rejected.readout () ⟨R, ring, a⟩ b) := by
  rintro a b ⟨c, hc⟩ _
  exact ⟨a * c, hc, c, by dsimp only [rejected, realize]; ring⟩

private theorem one_regular : SVNR (⊥ : Submonoid (ULift.{u} ℤ)) 1 :=
  ⟨1, Submonoid.one_mem _, 1, by simp⟩

private theorem two_not_regular : ¬ SVNR (⊥ : Submonoid (ULift.{u} ℤ)) (1 + 1) := by
  rintro ⟨s, hs, x, hx⟩
  rw [Submonoid.mem_bot] at hs
  subst s
  have hh := congrArg ULift.down hx
  change (1 : ℤ) * (1 + 1) = (1 + 1) ^ 2 * x.down at hh
  norm_num at hh
  omega

private theorem rejected_add : ¬ addArena.{u}.Law rejected := by
  intro h
  exact two_not_regular
    ((h (⊥ : Submonoid (ULift.{u} ℤ))).mpr (rejected_pair _) 1 1 one_regular one_regular)

private theorem rejected_subring : ¬ subringArena.{u}.Law rejected := by
  intro h
  obtain ⟨A, hA⟩ := (h (⊥ : Submonoid (ULift.{u} ℤ))).mpr (rejected_pair _)
  have hmem : 1 + 1 ∈ A := A.add_mem A.one_mem A.one_mem
  change 1 + 1 ∈ (A : Set (ULift.{u} ℤ)) at hmem
  rw [hA] at hmem
  exact two_not_regular hmem

private theorem actual_depends : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℤ, inferInstance, 0⟩, 0, 1, ?_⟩
  intro h
  have hh := congrArg ULift.down h
  change (0 : ℤ) + 0 = 0 + 1 at hh
  norm_num at hh

private def addFamily :
    Registration addArena.{u} (type_of% @svnr_add_iff_sunit_pair.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@svnr_add_iff_sunit_pair, rejected, rejected_add⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_add⟩
    · intro e
      exact nomatch e
  dependence := actual_depends

private def subringFamily :
    Registration subringArena.{u} (type_of% @svnr_subring_iff_sunit_pair.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@svnr_subring_iff_sunit_pair, rejected, rejected_subring⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_subring⟩
    · intro e
      exact nomatch e
  dependence := actual_depends

private def selectedSum : Contract.SourceSelection where
  owner := `D5.S3.ArithUnits.SVonNeumannRegular
  definition := none
  coordinates := #[0, 3]
  readouts := #[{
    path := #["body", "body", "body", "arg", "body", "body", "body", "body", "arg"]
    stateBinder := 4
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }]

def addRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@svnr_add_iff_sunit_pair.{u}) (Realization signature.{u}) Unit Unit where
  unitName := .str ``svnr_add_iff_sunit_pair "__information_unit"
  realizationName := ``addFamily
  realizationSource := none
  generated := false
  arena := .source ⟨addArena⟩
  objectArena := .source ⟨addArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source addArena ⟨addFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v => by
    letI := p.2.1
    exact p.2.2 + v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some selectedSum
  continuation := .unknown
  familyRecord := none
  options := #[]

def subringRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@svnr_subring_iff_sunit_pair.{u}) (Realization signature.{u}) Unit Unit where
  unitName := .str ``svnr_subring_iff_sunit_pair "__information_unit"
  realizationName := ``subringFamily
  realizationSource := none
  generated := false
  arena := .source ⟨subringArena⟩
  objectArena := .source ⟨subringArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source subringArena ⟨subringFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v => by
    letI := p.2.1
    exact p.2.2 + v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some selectedSum
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.ArithUnits.SVonNeumannRegular
