import D5.S3.Geometry.FiniteGeometry.SubspaceOrthocomplements
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ULift
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Reg.Support.UniverseSingleReadout

/-! Observation of the image of a subspace under an order-reversing map. -/

namespace Reg.D5.S3.Geometry.FiniteGeometry.SubspaceOrthocomplements

open _root_.D5.S3.Geometry.FiniteGeometry.SubspaceOrthocomplements
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Module

noncomputable section

universe u v

private abbrev Params := Σ K : Type u, Σ V : Type v, Σ _ : DivisionRing K, Σ _ : AddCommGroup V,
  Σ _ : Module K V, Submodule K V → Submodule K V

private abbrev perpSignature := signature Params.{u, v}
  (fun p => @Submodule p.1 p.2.1 p.2.2.1.toDivisionSemiring.toSemiring
    p.2.2.2.1.toAddCommMonoid p.2.2.2.2.1)
  (fun p => @Submodule p.1 p.2.1 p.2.2.1.toDivisionSemiring.toSemiring
    p.2.2.2.1.toAddCommMonoid p.2.2.2.2.1)

private def actual : Realization perpSignature.{u, v} :=
  realize perpSignature (fun _ p U => p.2.2.2.2.2 U) (fun e => nomatch e)

private def zero : Realization perpSignature.{u, v} :=
  realize perpSignature (fun _ p _ =>
    letI := p.2.2.1; letI := p.2.2.2.1; letI := p.2.2.2.2.1; ⊥) (fun e => nomatch e)

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev Sc := ULift.{u} (ZMod 2)
private abbrev Vec (n : ℕ) := ULift.{v} (Fin n → ZMod 2)

private instance (n : ℕ) : Finite (Vec.{v} n) := Finite.of_equiv _ Equiv.ulift.symm
private instance : Finite Sc.{u} := Finite.of_equiv _ Equiv.ulift.symm

private theorem finrank_vec (n : ℕ) : finrank Sc.{u} (Vec.{v} n) = n := by
  have h := Module.natCard_eq_pow_finrank (K := Sc.{u}) (V := Vec.{v} n)
  rw [Nat.card_congr Equiv.ulift, Nat.card_congr Equiv.ulift, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  exact (Nat.pow_right_injective le_rfl h).symm

private theorem rank_vec (n : ℕ) : Module.rank Sc.{u} (Vec.{v} n) = n := by
  rw [← finrank_eq_rank, finrank_vec]

/-- Orthogonality for the dot product. -/
private theorem exists_polarity (n : ℕ) :
    ∃ perp : Submodule Sc.{u} (Vec.{v} n) → Submodule Sc.{u} (Vec.{v} n),
      Antitone perp ∧ Function.Involutive perp := by
  let b := finBasisOfFinrankEq Sc.{u} (Vec.{v} n) (finrank_vec n)
  let B : LinearMap.BilinForm Sc.{u} (Vec.{v} n) := b.toDual
  have hs : ∀ x y, B x y = B y x := fun x y => by
    have : B = B.flip := b.ext fun i => b.ext fun j => by
      simp [B, Module.Basis.toDual_apply, eq_comm]
    exact LinearMap.congr_fun₂ this x y
  have hB : B.Nondegenerate := by
    refine ⟨fun x hx => b.toDual_inj x (LinearMap.ext hx), fun x hx => b.toDual_inj x ?_⟩
    exact LinearMap.ext fun y => (hs x y).trans (hx y)
  exact ⟨B.orthogonal, fun _ _ h => LinearMap.BilinForm.orthogonal_le h,
    LinearMap.BilinForm.orthogonal_orthogonal hB fun x y h => (hs y x).trans h⟩

private theorem dependence : ObservationalDependence perpSignature.{u, v} actual := by
  intro _
  refine ⟨⟨Sc, Vec 1, inferInstance, inferInstance, inferInstance, id⟩, ⊥, ⊤, fun h => ?_⟩
  have h1 : (⊥ : Submodule Sc.{u} (Vec.{v} 1)) = ⊤ := h
  have h2 := finrank_vec.{u, v} 1
  rw [← finrank_top, ← h1, finrank_bot] at h2
  omega

private abbrev existenceArena : Arena where
  signature := perpSignature.{u, v}
  Law R := ∀ {K : Type u} {V : Type v} [dk : DivisionRing K] [av : AddCommGroup V]
    [mv : Module K V] [Finite K], 2 < Module.rank K V →
    ∀ perp inv : Submodule K V → Submodule K V, Antitone perp → Antitone inv →
    Function.LeftInverse inv perp → Function.RightInverse inv perp →
    ∃ U : Submodule K V, finrank K U = 1 ∧ U ≤ R.readout () ⟨K, V, dk, av, mv, perp⟩ U

private theorem existence_rejected : ¬ existenceArena.{u, v}.Law zero := by
  intro h
  obtain ⟨perp, ha, hi⟩ := exists_polarity.{u, v} 3
  obtain ⟨U, hU, hle⟩ := h (by rw [rank_vec]; norm_num) perp perp ha ha hi hi
  have : U = ⊥ := le_bot_iff.mp hle
  rw [this, finrank_bot] at hU
  omega

def existenceSource : Registration existenceArena.{u, v}
    (type_of% @exists_self_orthogonal.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_self_orthogonal, zero, existence_rejected⟩
  sensitivity := sensitivity existenceArena.Law actual zero existence_rejected
  dependence := dependence

def existenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_self_orthogonal.{u, v}) (Realization perpSignature.{u, v}) Unit Unit where
  unitName := .str ``exists_self_orthogonal "audit"
  realizationName := ``existenceSource
  realizationSource := none
  generated := false
  arena := .source ⟨existenceArena⟩
  objectArena := .source ⟨existenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source existenceArena ⟨existenceSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize perpSignature (fun _ p U => p.2.2.2.2.2 U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.SubspaceOrthocomplements
    definition := none
    coordinates := #[0, 1, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev complementArena : Arena where
  signature := perpSignature.{u, v}
  Law R := ∀ {K : Type u} {V : Type v} [dk : DivisionRing K] [av : AddCommGroup V]
    [mv : Module K V] [Finite K],
    (∃ perp : Submodule K V → Submodule K V, Antitone perp ∧ Function.Involutive perp ∧
      ∀ U, IsCompl U (R.readout () ⟨K, V, dk, av, mv, perp⟩ U)) ↔
    Module.rank K V ≤ 1 ∨ (Module.rank K V = 2 ∧ Odd (Nat.card K))

private theorem complement_rejected : ¬ complementArena.{u, v}.Law zero := by
  intro h
  obtain ⟨perp, -, -, hc⟩ := (h (K := Sc.{u}) (V := Vec.{v} 1)).2
    (.inl (by rw [rank_vec]; norm_num))
  have h1 : IsCompl (⊥ : Submodule Sc.{u} (Vec.{v} 1)) ⊥ := hc ⊥
  have h2 := h1.sup_eq_top
  rw [sup_idem] at h2
  have h3 := finrank_vec.{u, v} 1
  rw [← finrank_top, ← h2, finrank_bot] at h3
  omega

def complementSource : Registration complementArena.{u, v}
    (type_of% @exists_orthocomplement_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_orthocomplement_iff, zero, complement_rejected⟩
  sensitivity := sensitivity complementArena.Law actual zero complement_rejected
  dependence := dependence

def complementAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_orthocomplement_iff.{u, v}) (Realization perpSignature.{u, v}) Unit Unit where
  unitName := .str ``exists_orthocomplement_iff "audit"
  realizationName := ``complementSource
  realizationSource := none
  generated := false
  arena := .source ⟨complementArena⟩
  objectArena := .source ⟨complementArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source complementArena ⟨complementSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize perpSignature (fun _ p U => p.2.2.2.2.2 U) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.SubspaceOrthocomplements
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg",
        "arg", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.FiniteGeometry.SubspaceOrthocomplements
