import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Permanental.HoneycombTrapeziumHuckelPermanent
import Mathlib.Algebra.Ring.ULift
import Reg.Support.DependentFamily

/-! Dependent-family registration of the Hückel permanent–determinant identity. -/

namespace Reg.D5.S3.Combinatorics.Permanental.HoneycombTrapeziumHuckelPermanent

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.HoneycombTrapeziumHuckelDeterminant
  (huckel sourceTriangle sourceT)
open _root_.D5.S3.Combinatorics.Permanental.HoneycombTrapeziumHuckelPermanent (claim result)

set_option autoImplicit false
noncomputable section
universe u

private abbrev Site (k n : ℕ) := Σ m : Fin (n + 1 - k), Fin (2 * (m.val + k) + 1)

private abbrev signature : Signature where
  Params := Σ R : Type u, Σ _ : CommRing R, Σ _ : ℕ, ℕ
  State p := Matrix (Site p.2.2.1 p.2.2.2) (Site p.2.2.1 p.2.2.2) p.1
  Role := Bool
  finiteRole := Bool.fintype
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observed (role : Bool) (p : signature.{u}.Params) (M : signature.{u}.State p) :
    p.1 :=
  letI : CommRing p.1 := p.2.1
  Bool.rec (motive := fun _ => p.1) (Matrix.det M) (Matrix.permanent M) role

private def actual : Realization signature.{u} :=
  realize signature.{u} observed (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {R : Type u} [inst : CommRing R] (k n : ℕ) (x y : ℕ → R),
    r.readout true ⟨R, inst, k, n⟩ (huckel k n x y) =
      r.readout false ⟨R, inst, k, n⟩ (huckel k n x y)

private def erased (role : Bool) : Realization signature.{u} :=
  realize signature.{u}
    (fun j p M =>
      if j = role then
        letI : CommRing p.1 := p.2.1
        (0 : p.1)
      else actual.readout j p M)
    (fun e => nomatch e)

private def singletonSite : Site 0 0 := ⟨0, 0⟩

private theorem singletonIndex : Subsingleton (Site 0 0) := by
  have uniqueSite (i : Site 0 0) : i = singletonSite := by
    rcases i with ⟨row, column⟩
    have hrow : row = 0 := Fin.eq_zero row
    subst row
    have hcolumn : column = 0 := Fin.eq_zero column
    subst column
    rfl
  exact ⟨fun i j => (uniqueSite i).trans (uniqueSite j).symm⟩

private def singletonMatrix (value : ULift.{u} ℤ) : Matrix (Site 0 0) (Site 0 0) (ULift.{u} ℤ) :=
  huckel 0 0 (fun _ => value) (fun _ => 0)

private theorem singleton_entry (value : ULift.{u} ℤ) :
    singletonMatrix value singletonSite singletonSite = value := by
  simp [singletonMatrix, singletonSite, huckel, Matrix.submatrix_apply, sourceTriangle, sourceT]

private theorem singleton_permanent (value : ULift.{u} ℤ) :
    Matrix.permanent (singletonMatrix value) = value := by
  let := singletonIndex
  exact (Matrix.permanent_eq_elem_of_subsingleton (singletonMatrix value) singletonSite).trans
    (singleton_entry value)

private theorem singleton_det (value : ULift.{u} ℤ) :
    Matrix.det (singletonMatrix value) = value := by
  let := singletonIndex
  exact (Matrix.det_eq_elem_of_subsingleton (singletonMatrix value) singletonSite).trans
    (singleton_entry value)

private theorem erased_fails (role : Bool) : ¬ arena.{u}.Law (erased role) := by
  intro h
  have hOne := @h (ULift.{u} ℤ) inferInstance 0 0 (fun _ => 1) (fun _ => 0)
  cases role
  · change Matrix.permanent (singletonMatrix (1 : ULift.{u} ℤ)) = 0 at hOne
    exact one_ne_zero ((singleton_permanent 1).symm.trans hOne)
  · change (0 : ULift.{u} ℤ) = Matrix.det (singletonMatrix 1) at hOne
    exact zero_ne_one (hOne.trans (singleton_det 1))

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  refine ⟨⟨ULift.{u} ℤ, inferInstance, 0, 0⟩, singletonMatrix 0, singletonMatrix 1, ?_⟩
  cases role
  · change Matrix.det (singletonMatrix (0 : ULift.{u} ℤ)) ≠ Matrix.det (singletonMatrix 1)
    simpa only [singleton_det] using (zero_ne_one : (0 : ULift.{u} ℤ) ≠ 1)
  · change Matrix.permanent (singletonMatrix (0 : ULift.{u} ℤ)) ≠
      Matrix.permanent (singletonMatrix 1)
    simpa only [singleton_permanent] using (zero_ne_one : (0 : ULift.{u} ℤ) ≠ 1)

def family : Registration arena.{u} claim.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result.{u}, erased true, erased_fails true⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased i, ?_, rfl, erased_fails i⟩
      intro j hj
      funext p M
      simp only [erased, realize, ite_eq_right hj]
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Permanental.HoneycombTrapeziumHuckelPermanent.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permanental.HoneycombTrapeziumHuckelPermanent.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} observed (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permanental.HoneycombTrapeziumHuckelPermanent
    definition := some {
      owner := `D5.S3.Combinatorics.Permanental.HoneycombTrapeziumHuckelPermanent
      name := `D5.S3.Combinatorics.Permanental.HoneycombTrapeziumHuckelPermanent.claim
      path := #[] }
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Permanental.HoneycombTrapeziumHuckelPermanent
