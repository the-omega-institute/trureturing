import D5.S3.HomologicalAlgebra.SignedSurfaceCohomology
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.ZMod.Basic

/-! Observations of the component totals of a face function, and of the curl of a gradient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.HomologicalAlgebra.SignedSurfaceCohomology

open _root_.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval (linked)
open _root_.D5.S3.HomologicalAlgebra.SignedSurfaceCohomology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u v w z

private abbrev Z₂ := ULift.{z} (ZMod 2)

private theorem one_ne : (1 : Z₂.{z}) ≠ 0 := fun h => by
  have h1 : (1 : ZMod 2) = 0 := congrArg ULift.down h
  exact absurd h1 (by decide)

namespace Totals

private abbrev Params := Σ E : Type u, Σ F : Type v, Σ G : Type w, Σ _ : AddCommGroup G,
  Σ left : E → F, Σ right : E → F, Σ σ : E → ℤˣ, Σ _ : Fintype F, Σ S : Set F,
    OrientableComponent left right σ S → F → ℤˣ

private abbrev sig := signature Params.{u, v, w} (fun p => p.2.1 → p.2.2.1)
  (fun p => letI := p.2.2.2.1
    (OrientableComponent p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 →
        p.2.2.1) ×
      (NonorientableComponent p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 →
        p.2.2.1 ⧸ (nsmulAddMonoidHom 2 : p.2.2.1 →+ p.2.2.1).range))

open Classical in
private def actual : Realization sig.{u, v, w} := realize sig
  (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.2.2.2.1
    (fun q => ∑ f with Quotient.mk (linked p.2.2.2.2.1 p.2.2.2.2.2.1) f = q.1,
        p.2.2.2.2.2.2.2.2.2 q f • x f,
     fun q => QuotientAddGroup.mk
       (∑ f with Quotient.mk (linked p.2.2.2.2.1 p.2.2.2.2.2.1) f = q.1, x f)))
  (fun e => nomatch e)

private def erased : Realization sig.{u, v, w} := realize sig
  (fun _ p _ => letI := p.2.2.2.1; 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v, w}
  Law Obs := ∀ {E : Type u} {F : Type v} {G : Type w} [AddCommGroup G] (left right : E → F)
    (σ : E → ℤˣ) [Fintype E] [DecidableEq F] [Fintype F] (S : Set F)
    (ε : OrientableComponent left right σ S → F → ℤˣ)
    (_ : ∀ q, Orients left right σ q.1 (ε q)),
    ∃ φ : ({f // f ∉ S} → G) ⧸ (curlOff left right σ S : (E → G) →+ _).range ≃+
        (OrientableComponent left right σ S → G) ×
          (NonorientableComponent left right σ S → G ⧸ (nsmulAddMonoidHom 2 : G →+ G).range),
      ∀ v : F → G, φ (QuotientAddGroup.mk fun f => v f) =
        Obs.readout () ⟨E, F, G, inferInstance, left, right, σ, inferInstance, S, ε⟩ v

private abbrev E₀ := ULift.{u} Empty
private abbrev F₀ := ULift.{v} Unit
private def l₀ : E₀.{u} → F₀.{v} := fun e => e.down.elim

private theorem not_curl : (fun _ => 1 : {f : F₀.{v} // f ∉ (∅ : Set F₀.{v})} → Z₂.{w}) ∉
    (curlOff (l₀.{u, v}) l₀ 1 ∅ : (E₀.{u} → Z₂.{w}) →+ _).range := by
  rintro ⟨c, hc⟩
  have h1 : (0 : Z₂.{w}) = 1 := (congrFun hc ⟨⟨()⟩, id⟩)
  exact one_ne h1.symm

private theorem erased_rejected : ¬ arena.{u, v, w}.Law erased := by
  intro h
  obtain ⟨φ, hφ⟩ := h (G := Z₂.{w}) (l₀.{u, v}) l₀ 1 ∅ (fun _ => 1) fun _ e => e.down.elim
  have h1 := (map_eq_zero_iff φ φ.injective).mp (hφ fun _ => 1)
  exact not_curl ((QuotientAddGroup.eq_zero_iff _).mp h1)

private theorem dependence : ObservationalDependence sig.{u, v, w} actual := by
  intro _
  refine ⟨⟨E₀, F₀, Z₂, inferInstance, l₀, l₀, 1, inferInstance, ∅, fun _ => 1⟩,
    (fun _ => 1 : F₀.{v} → Z₂.{w}), (0 : F₀.{v} → Z₂.{w}), fun h => ?_⟩
  obtain ⟨φ, hφ⟩ := second_cohomology (G := Z₂.{w}) (l₀.{u, v}) l₀ 1 ∅ (fun _ => 1)
    fun _ e => e.down.elim
  have h1 := φ.injective ((hφ fun _ => 1).trans (Eq.trans h (hφ 0).symm))
  exact not_curl ((QuotientAddGroup.eq_zero_iff _).mp h1)

def source : Registration arena.{u, v, w} (type_of% @second_cohomology.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@second_cohomology, erased, erased_rejected⟩
  sensitivity := sensitivity arena.Law actual erased erased_rejected
  dependence := dependence

open Classical in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@second_cohomology.{u, v, w}) (Realization sig.{u, v, w}) Unit Unit where
  unitName := .str ``second_cohomology "audit"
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
  readout := some (realize sig
    (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.2.2.2.1
      (fun q => ∑ f with Quotient.mk (linked p.2.2.2.2.1 p.2.2.2.2.2.1) f = q.1,
          p.2.2.2.2.2.2.2.2.2 q f • x f,
       fun q => QuotientAddGroup.mk
         (∑ f with Quotient.mk (linked p.2.2.2.2.1 p.2.2.2.2.2.1) f = q.1, x f)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SignedSurfaceCohomology
    definition := none
    coordinates := #[0, 1, 2, 4, 5, 6, 10, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "body", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Totals

namespace GradientCurl

private abbrev Params := Σ E : Type u, Σ F : Type v, Σ V : Type w, Σ G : Type z,
  Σ _ : AddCommGroup G, Σ _ : Fintype E, Σ _ : DecidableEq F, Σ _ : E → F, Σ _ : E → F,
    Σ _ : E → ℤˣ, Σ _ : E → V, Σ _ : E → V, Set F

private abbrev sig := signature Params.{u, v, w, z} (fun p => p.2.2.1 → p.2.2.2.1)
  (fun p => {f // f ∉ p.2.2.2.2.2.2.2.2.2.2.2.2} → p.2.2.2.1)

private def actual : Realization sig.{u, v, w, z} := realize sig
  (fun _ p x => letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; letI := p.2.2.2.2.2.2.1
    curlOff p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2
      (gradient p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 x))
  (fun e => nomatch e)

private def erased : Realization sig.{u, v, w, z} := realize sig
  (fun _ p _ => letI := p.2.2.2.2.1; fun _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u, v, w, z}
  Law Obs := ∀ {E : Type u} {F : Type v} {V : Type w} {G : Type z} [AddCommGroup G]
    (left right : E → F) (σ : E → ℤˣ) [Fintype E] [DecidableEq F] [Finite F] [Finite V]
    [Finite G] (tail head : E → V) (S : Set F),
    (∀ g : V → G, Obs.readout () ⟨E, F, V, G, inferInstance, inferInstance, inferInstance,
      left, right, σ, tail, head, S⟩ g = 0) ↔
      Nat.card ((curlOff left right σ S : (E → G) →+ _).ker ⧸
          (gradient tail head : (V → G) →+ (E → G)).range.addSubgroupOf
            (curlOff left right σ S).ker) *
        Nat.card G ^ (Nat.card V + Nat.card {f // f ∉ S}) =
      Nat.card G ^ (Nat.card E + Nat.card (Quotient (linked tail head)) +
          Nat.card (OrientableComponent left right σ S)) *
        Nat.card {x : G // 2 • x = 0} ^ Nat.card (NonorientableComponent left right σ S)

private abbrev E₀ := ULift.{u} Unit
private abbrev Ends := ULift.{v} Bool
private def a₀ : E₀.{u} → Ends.{v} := fun _ => ⟨false⟩
private def b₀ : E₀.{u} → Ends.{v} := fun _ => ⟨true⟩
private def bump : Ends.{w} → Z₂.{z} := fun x => if x.down then 1 else 0

/-- An edge between two faces and between two vertices: the gradient of `bump` is not closed. -/
private theorem not_closed :
    curlOff (a₀.{u, v}) b₀ 1 ∅ (gradient (a₀.{u, w}) b₀ bump.{w, z}) ≠ 0 := by
  intro h
  have h1 : signedCurl (a₀.{u, v}) b₀ 1 (gradient (a₀.{u, w}) b₀ bump.{w, z}) ⟨false⟩ = 0 :=
    congrFun h ⟨⟨false⟩, id⟩
  have h2 : (1 : Z₂.{z}) = 0 := by
    simpa [signedCurl, gradient, a₀, b₀, bump] using h1
  exact one_ne h2

private theorem erased_rejected : ¬ arena.{u, v, w, z}.Law erased := by
  intro h
  have h1 := (h (G := Z₂.{z}) (a₀.{u, v}) b₀ 1 (a₀.{u, w}) b₀ ∅).mp fun _ => rfl
  exact not_closed ((card_first_cohomology _ _ _ _ _ _).mpr h1 bump)

private theorem dependence : ObservationalDependence sig.{u, v, w, z} actual := by
  intro _
  refine ⟨⟨E₀, Ends, Ends, Z₂, inferInstance, inferInstance, inferInstance, a₀, b₀, 1, a₀, b₀, ∅⟩,
    bump, (0 : Ends.{w} → Z₂.{z}), fun h => ?_⟩
  refine not_closed.{u, v, w, z} (Eq.trans h ?_)
  change curlOff (a₀.{u, v}) b₀ 1 ∅ (gradient (a₀.{u, w}) b₀ 0) = 0
  rw [map_zero, map_zero]

def source : Registration arena.{u, v, w, z}
    (type_of% @card_first_cohomology.{u, v, w, z}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_first_cohomology, erased, erased_rejected⟩
  sensitivity := sensitivity arena.Law actual erased erased_rejected
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_first_cohomology.{u, v, w, z}) (Realization sig.{u, v, w, z}) Unit Unit where
  unitName := .str ``card_first_cohomology "audit"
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
  readout := some (realize sig
    (fun _ p x => letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; letI := p.2.2.2.2.2.2.1
      curlOff p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2
        (gradient p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 x))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SignedSurfaceCohomology
    definition := none
    coordinates := #[0, 1, 2, 3, 5, 6, 7, 13, 14, 15]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GradientCurl

end Reg.D5.S3.HomologicalAlgebra.SignedSurfaceCohomology
