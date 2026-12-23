import D5.S3.Geometry.AngularReadouts.RookCancellation
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Ring.ULift
import Reg.Support.UniverseSingleReadout

/-! The permanent is the surviving readout of the signed partial-matching sum. -/

namespace Reg.D5.S3.Geometry.AngularReadouts.RookCancellation

open _root_.D5.S3.Geometry.AngularReadouts.RookCancellation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _n : ℕ, Σ R : Type u, CommRing R)
    (fun p => Matrix (Fin p.1) (Fin p.1) p.2.1) (fun p => p.2.1)

private def actual : Realization signature.{u} :=
  realize signature
    (fun _ p A =>
      @Matrix.permanent (Fin p.1) inferInstance inferInstance p.2.1 p.2.2.toCommSemiring A)
    (fun e => nomatch e)

private def blind : Realization signature.{u} :=
  realize signature
    (fun _ p _ => by letI := p.2.2; exact (0 : p.2.1))
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {n : ℕ} {R : Type u} [ring : CommRing R] (A : Matrix (Fin n) (Fin n) R),
    (∑ f : Partial n, weight A f * ∑ b : Missing f → Bool, signed f b) =
      r.readout () ⟨n, R, ring⟩ A

private def missing : Partial 1 :=
  ⟨fun _ => none, fun _ _ _ h _ => nomatch h⟩

-- The inverse permutation assigns each column to its row.
private def embedFull {n : ℕ} : Equiv.Perm (Fin n) ↪ Partial n where
  toFun σ := ⟨fun i => some (σ.symm i), fun _ _ _ h₁ h₂ =>
    σ.symm.injective ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)⟩
  inj' := by
    intro σ τ h
    have hsymm : σ.symm = τ.symm :=
      Equiv.ext fun i => Option.some.inj (congrFun (congrArg Subtype.val h) i)
    exact congrArg Equiv.symm hsymm

private theorem missing_signs {n : ℕ} {R : Type u} [CommRing R] (f : Partial n)
    (i : Missing f) : (∑ b : Missing f → Bool, signed (R := R) f b) = 0 := by
  classical
  unfold signed
  rw [← Fintype.prod_sum (fun (_ : Missing f) (b : Bool) ↦ if b then (-1 : R) else 1)]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private theorem full_signs {n : ℕ} {R : Type u} [CommRing R] (σ : Equiv.Perm (Fin n)) :
    (∑ b : Missing (embedFull σ) → Bool, signed (R := R) (embedFull σ) b) = 1 := by
  classical
  have : IsEmpty (Missing (embedFull σ)) := ⟨fun i => nomatch i.property⟩
  rw [Fintype.sum_unique]
  simp [signed]

private theorem full_weight {n : ℕ} {R : Type u} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n)) :
    weight A (embedFull σ) = ∏ j, A (σ j) j := by
  change (∏ i, A i (σ.symm i)) = _
  exact
    (Fintype.prod_equiv σ (fun j ↦ A (σ j) j) (fun i ↦ A i (σ.symm i))
      (fun j ↦ by rw [σ.symm_apply_apply])).symm

private theorem one_cell_total {R : Type u} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R) :
    (∑ f : Partial 1, weight A f * ∑ b : Missing f → Bool, signed f b) = A 0 0 := by
  classical
  let full := embedFull (Equiv.refl (Fin 1))
  rw [Finset.sum_eq_single full]
  · rw [show full = embedFull (Equiv.refl (Fin 1)) from rfl, full_signs, mul_one, full_weight]
    simp
  · intro f _ hne
    have hm : f = missing := by
      apply Subtype.ext
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      cases h : f.val 0 with
      | none => rfl
      | some j =>
        exfalso
        apply hne
        apply Subtype.ext
        funext k
        have hk : k = 0 := Subsingleton.elim _ _
        subst k
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact h
    subst f
    rw [missing_signs missing ⟨0, rfl⟩, mul_zero]
  · intro h
    exact (h (Finset.mem_univ full)).elim

private theorem blind_fails : ¬ arena.{u}.Law blind := by
  intro law
  let A : Matrix (Fin 1) (Fin 1) (ULift.{u} ℤ) := fun _ _ => 1
  have h := law A
  change (∑ f : Partial 1, weight A f * ∑ b : Missing f → Bool, signed f b) = 0 at h
  rw [one_cell_total] at h
  exact one_ne_zero h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let A (c : ULift.{u} ℤ) : Matrix (Fin 1) (Fin 1) (ULift.{u} ℤ) := fun _ _ => c
  refine ⟨⟨1, ULift.{u} ℤ, inferInstance⟩, A 1, A 0, ?_⟩
  change (A 1).permanent ≠ (A 0).permanent
  rw [← cancellation (A 1), ← cancellation (A 0), one_cell_total, one_cell_total]
  exact one_ne_zero

def source : Registration arena.{u} (type_of% @cancellation.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cancellation.{u}, blind, blind_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual blind blind_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cancellation.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.AngularReadouts.RookCancellation.cancellation.__information_unit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.RookCancellation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p A =>
        @Matrix.permanent (Fin p.1) inferInstance inferInstance p.2.1 p.2.2.toCommSemiring A)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.RookCancellation
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.AngularReadouts.RookCancellation
