import LeanInformationAuditInterface.Contract.Registration
import D5.S3.HomologicalAlgebra.SurfaceFaceRemoval
import Reg.Support.DependentFamily
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Int.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval
open _root_.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
universe u v w z

private abbrev Z := ULift.{w} ℤ
private abbrev E₀ := ULift.{u} Unit
private abbrev F₀ := ULift.{v} Bool
private def l₀ : E₀.{u} → F₀.{v} := fun _ => ⟨false⟩
private def r₀ : E₀.{u} → F₀.{v} := fun _ => ⟨true⟩
private def sample : (Σ E : Type u, Σ F : Type v, Σ A : Type w, Σ _ : Fintype E,
    Σ _ : DecidableEq F, Σ _ : AddCommGroup A, Σ _ : E → F, E → F) :=
  ⟨E₀, F₀, Z, inferInstance, inferInstance, inferInstance, l₀, r₀⟩

private theorem one_ne : (1 : Z.{w}) ≠ 0 := fun h => one_ne_zero (congrArg ULift.down h)

private theorem sample_linked : linked (l₀.{u,v}) r₀ ⟨false⟩ ⟨true⟩ :=
  Relation.EqvGen.rel _ _ ⟨⟨()⟩, rfl, rfl⟩

private theorem sample_connected : ∀ f g, linked (l₀.{u,v}) r₀ f g := by
  rintro ⟨_ | _⟩ ⟨_ | _⟩
  · exact Setoid.refl' _ _
  · exact sample_linked
  · exact Setoid.symm' _ sample_linked
  · exact Setoid.refl' _ _

private theorem sample_curl :
    curl (l₀.{u,v}) r₀ (fun _ => (1 : Z.{w})) ⟨true⟩ ≠ 0 := by
  simp [curl, l₀, r₀]

private def removedSample : (Σ E : Type u, Σ F : Type v, Σ A : Type w, Σ _ : Fintype E,
    Σ _ : DecidableEq F, Σ _ : AddCommGroup A, Σ _ : E → F, Σ _ : E → F, Set F) :=
  ⟨E₀, F₀, Z, inferInstance, inferInstance, inferInstance, l₀, r₀, Set.univ⟩

private def pole : Vertex 1 → Z.{w} := Sum.elim (fun b => if b then 1 else 0) fun _ => 0

private theorem pole_nonconstant : ¬ ∃ a : Z.{w}, pole = fun _ => a := by
  rintro ⟨a, h⟩
  have h1 : (1 : Z.{w}) = a := congrFun h (.inl true)
  have h0 : (0 : Z.{w}) = a := congrFun h (.inl false)
  exact one_ne (h1.trans h0.symm)

private theorem bipyramid_nonclosed :
    ∃ c : Edge 1 → Z.{w}, curl (leftFace 1) (rightFace 1) c (true, 0) ≠ 0 := by
  let v : Face 1 → Z.{w} := Pi.single (true, 0) 1 - Pi.single (false, 0) 1
  obtain ⟨c, hc⟩ := ((bipyramid_exact 1 (A := Z.{w})).2.2 v).mpr (by simp [v])
  refine ⟨c, ?_⟩
  rw [hc]
  simp [v]

private def bipyramidFull (c : Edge 1 → Z.{w}) :
    (closedOff (leftFace 1) (rightFace 1) Set.univ : AddSubgroup (Edge 1 → Z.{w})) :=
  ⟨c, fun _ hf => (hf trivial).elim⟩

private def full (c : E₀.{u} → Z.{w}) :
    (closedOff (l₀.{u,v}) r₀ Set.univ : AddSubgroup (E₀.{u} → Z.{w})) :=
  ⟨c, fun _ hf => (hf trivial).elim⟩

namespace Range

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature (Σ E : Type u, Σ F : Type v, Σ A : Type w, Σ _ : Fintype E, Σ _ : DecidableEq F,
    Σ _ : AddCommGroup A, Σ _ : E → F, E → F)
  (fun p => p.2.1 → p.2.2.1) (fun _ => Bool)

def actual : Realization signature.{u,v,w} := realize signature
  (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; @decide (x ∈ (curl p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 : (p.1 → p.2.2.1) →+ (p.2.1 → p.2.2.1)).range) (Classical.propDecidable _)) (fun e => nomatch e)

def rejected : Realization signature.{u,v,w} := realize signature
  (fun _ _ _ => false) (fun e => nomatch e)

open Classical in
abbrev arena : Arena where
  signature := signature.{u,v,w}
  Law R := ∀ {E : Type u} {F : Type v} {A : Type w} [Fintype E] [DecidableEq F] [AddCommGroup A] [Fintype F]
    (left right : E → F) (v : F → A),
    R.readout () ⟨E, F, A, inferInstance, inferInstance, inferInstance, left, right⟩ v = true ↔
      ∀ f, ∑ g with linked left right f g, v g = 0

theorem rejected_law : ¬ arena.{u,v,w}.Law rejected.{u,v,w} := by
  intro h
  exact Bool.false_ne_true ((h (l₀.{u,v}) r₀ (0 : F₀.{v} → Z.{w})).mpr (by simp))

theorem dependence : ObservationalDependence signature.{u,v,w} actual := by
  intro _
  classical
  refine ⟨sample, (0 : F₀.{v} → Z.{w}), (fun _ => 1 : F₀.{v} → Z.{w}), ?_⟩
  intro h
  have h1 : (fun _ => 1 : F₀.{v} → Z.{w}) ∈
      (curl (l₀.{u,v}) r₀ : (E₀.{u} → Z.{w}) →+ (F₀.{v} → Z.{w})).range := ((@decide_eq_decide _ _ (Classical.propDecidable _) (Classical.propDecidable _)).mp h).mp (zero_mem _)
  have h2 := (mem_range_curl_iff _ _ _).mp h1 ⟨false⟩
  rw [Finset.filter_true_of_mem fun g _ => sample_connected _ g] at h2
  have h3 := congrArg ULift.down h2
  simp at h3

theorem law : arena.{u,v,w}.Law actual := by
  intro _ _ _ _ _ _ _ _ _ _
  exact (@decide_eq_true_iff _ (Classical.propDecidable _)).trans (mem_range_curl_iff _ _ _)

def family : Registration arena.{u,v,w} (type_of% @mem_range_curl_iff.{u,v,w}) where
  actual := actual
  bridge := ⟨fun _ => @law, fun _ => @mem_range_curl_iff⟩
  variation := ⟨@law.{u,v,w}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.mem_range_curl_iff.{u,v,w})
    (type_of% (realize signature.{u,v,w} (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; @decide (x ∈ (curl p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 : (p.1 → p.2.2.1) →+ (p.2.1 → p.2.2.1)).range) (Classical.propDecidable _)) (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.Range.mem_range_curl_iff
  realizationName := `Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.Range.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨family.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,v,w} (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; @decide (x ∈ (curl p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 : (p.1 → p.2.2.1) →+ (p.2.1 → p.2.2.1)).range) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceFaceRemoval
    definition := none
    coordinates := #[0,1,2,7,8]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Range

namespace Relation

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature (Σ E : Type u, Σ F : Type v, Σ A : Type w, Σ _ : Fintype E, Σ _ : DecidableEq F,
    Σ _ : AddCommGroup A, Σ _ : E → F, E → F)
  (fun p => p.1 → p.2.2.1) (fun p => p.2.1 → p.2.2.1)

def actual : Realization signature.{u,v,w} := realize signature
  (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; curl p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 x) (fun e => nomatch e)

def rejected : Realization signature.{u,v,w} := realize signature
  (fun _ p _ => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; (0 : p.2.1 → p.2.2.1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v,w}
  Law R := ∀ {E : Type u} {F : Type v} {A : Type w} [Fintype E] [DecidableEq F] [AddCommGroup A] {B : Type z}
    [AddCommGroup B] [Fintype F] (left right : E → F) (a : F → A →+ B),
    (∀ c : E → A, ∑ f, a f (R.readout () ⟨E, F, A, inferInstance, inferInstance, inferInstance, left, right⟩ c f) = 0) ↔
      ∀ f g, linked left right f g → a f = a g

theorem rejected_law : ¬ arena.{u,v,w,z}.Law rejected.{u,v,w} := by
  intro h
  let j : Z.{w} →+ ULift.{z} ℤ := AddEquiv.ulift.symm.toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom
  have h1 := (h (l₀.{u,v}) r₀ (fun f => if f.down then j else 0)).mp (by
    intro c
    refine Finset.sum_eq_zero fun f _ => ?_
    exact map_zero _) _ _ sample_linked.{u,v}
  have h2 := DFunLike.congr_fun h1 1
  have h3 : (0 : ULift.{z} ℤ) = 1 := h2
  exact one_ne h3.symm

theorem dependence : ObservationalDependence signature.{u,v,w} actual := by
  intro _
  refine ⟨sample, (0 : E₀.{u} → Z.{w}), (fun _ => 1 : E₀.{u} → Z.{w}), ?_⟩
  intro h
  have h : curl (l₀.{u,v}) r₀ (0 : E₀.{u} → Z.{w}) = curl (l₀.{u,v}) r₀ (fun _ => (1 : Z.{w})) := h
  exact sample_curl ((congrFun h ⟨true⟩).symm.trans (congrFun (map_zero (curl (l₀.{u,v}) r₀)) ⟨true⟩))

def family : Registration arena.{u,v,w,z} (type_of% @curl_relation_iff.{u,v,w,z}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@curl_relation_iff.{u,v,w,z}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.curl_relation_iff.{u,v,w,z})
    (type_of% (realize signature.{u,v,w} (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; curl p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 x) (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.Relation.curl_relation_iff
  realizationName := `Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.Relation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w,z}⟩
  objectArena := .source ⟨arena.{u,v,w,z}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w,z} ⟨family.{u,v,w,z}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,v,w} (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; curl p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceFaceRemoval
    definition := none
    coordinates := #[0,1,2,9,10]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","fn","arg","body","fn","arg","arg","body","arg","fn"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Relation

namespace Classification

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature (Σ E : Type u, Σ F : Type v, Σ A : Type w, Σ _ : Fintype E, Σ _ : DecidableEq F,
    Σ _ : AddCommGroup A, Σ _ : E → F, Σ _ : E → F, Set F)
  (fun p => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; (closedOff p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 : AddSubgroup (p.1 → p.2.2.1))) (fun p => p.2.1 → p.2.2.1)

def actual : Realization signature.{u,v,w} := realize signature
  (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; curl p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 (x : p.1 → p.2.2.1)) (fun e => nomatch e)

def rejected : Realization signature.{u,v,w} := realize signature
  (fun _ p _ => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; (0 : p.2.1 → p.2.2.1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v,w}
  Law R := ∀ {E : Type u} {F : Type v} {A : Type w} [Fintype E] [DecidableEq F] [AddCommGroup A] [Fintype F]
    (left right : E → F) (S : Set F),
    ∃ φ : (closedOff left right S : AddSubgroup (E → A)) ⧸
        (curl left right : (E → A) →+ (F → A)).ker.addSubgroupOf (closedOff left right S) ≃+
          (balanced left right S : AddSubgroup (F → A)),
      ∀ c : (closedOff left right S : AddSubgroup (E → A)),
        (φ (QuotientAddGroup.mk c) : F → A) = R.readout () ⟨E, F, A, inferInstance, inferInstance, inferInstance, left, right, S⟩ c

theorem rejected_law : ¬ arena.{u,v,w}.Law rejected.{u,v,w} := by
  intro h
  obtain ⟨φ, hφ⟩ := h (A := Z.{w}) (l₀.{u,v}) r₀ Set.univ
  have h1 : φ (QuotientAddGroup.mk (full.{u,v,w} fun _ => 1)) = 0 := by
    exact Subtype.ext (hφ _)
  have h2 := (QuotientAddGroup.eq_zero_iff _).mp ((map_eq_zero_iff φ φ.injective).mp h1)
  rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker] at h2
  exact sample_curl (congrFun h2 ⟨true⟩)

theorem dependence : ObservationalDependence signature.{u,v,w} actual := by
  intro _
  refine ⟨removedSample, full 0, full fun _ => 1, ?_⟩
  intro h
  have h : curl (l₀.{u,v}) r₀ (0 : E₀.{u} → Z.{w}) = curl (l₀.{u,v}) r₀ (fun _ => (1 : Z.{w})) := h
  exact sample_curl ((congrFun h ⟨true⟩).symm.trans (congrFun (map_zero (curl (l₀.{u,v}) r₀)) ⟨true⟩))

def family : Registration arena.{u,v,w} (type_of% @removed_faces_classification.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@removed_faces_classification.{u,v,w}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.removed_faces_classification.{u,v,w})
    (type_of% (realize signature.{u,v,w} (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; curl p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 (x : p.1 → p.2.2.1)) (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.Classification.removed_faces_classification
  realizationName := `Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.Classification.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨family.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,v,w} (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; curl p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 (x : p.1 → p.2.2.1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceFaceRemoval
    definition := none
    coordinates := #[0,1,2,7,8,9]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","arg","body","body","arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Classification

namespace Coordinates

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature (Σ E : Type u, Σ F : Type v, Σ A : Type w, Σ _ : Fintype E, Σ _ : DecidableEq F,
    Σ _ : AddCommGroup A, Σ _ : E → F, Σ _ : E → F, Set F)
  (fun p => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; (closedOff p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 : AddSubgroup (p.1 → p.2.2.1))) (fun p => p.2.1 → p.2.2.1)

def actual : Realization signature.{u,v,w} := realize signature
  (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; curl p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 (x : p.1 → p.2.2.1)) (fun e => nomatch e)

def rejected : Realization signature.{u,v,w} := realize signature
  (fun _ p _ => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; (0 : p.2.1 → p.2.2.1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v,w}
  Law R := ∀ {E : Type u} {F : Type v} {A : Type w} [Fintype E] [DecidableEq F] [AddCommGroup A] 
    (left right : E → F) (_ : ∀ f g, linked left right f g) (S : Set F) (f₀ : F) (_ : f₀ ∈ S),
    ∃ φ : (closedOff left right S : AddSubgroup (E → A)) ⧸
        (curl left right : (E → A) →+ (F → A)).ker.addSubgroupOf (closedOff left right S) ≃+
          ({f // f ∈ S ∧ f ≠ f₀} → A),
      ∀ (c : (closedOff left right S : AddSubgroup (E → A))) f,
        φ (QuotientAddGroup.mk c) f = R.readout () ⟨E, F, A, inferInstance, inferInstance, inferInstance, left, right, S⟩ c f

theorem rejected_law : ¬ arena.{u,v,w}.Law rejected.{u,v,w} := by
  intro h
  obtain ⟨φ, hφ⟩ := h (A := Z.{w}) (l₀.{u,v}) r₀ sample_connected Set.univ ⟨false⟩ trivial
  have h1 : φ (QuotientAddGroup.mk (full.{u,v,w} fun _ => 1)) = 0 := by
    exact funext (hφ _)
  have h2 := (QuotientAddGroup.eq_zero_iff _).mp ((map_eq_zero_iff φ φ.injective).mp h1)
  rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker] at h2
  exact sample_curl (congrFun h2 ⟨true⟩)

theorem dependence : ObservationalDependence signature.{u,v,w} actual := by
  intro _
  refine ⟨removedSample, full 0, full fun _ => 1, ?_⟩
  intro h
  have h : curl (l₀.{u,v}) r₀ (0 : E₀.{u} → Z.{w}) = curl (l₀.{u,v}) r₀ (fun _ => (1 : Z.{w})) := h
  exact sample_curl ((congrFun h ⟨true⟩).symm.trans (congrFun (map_zero (curl (l₀.{u,v}) r₀)) ⟨true⟩))

def family : Registration arena.{u,v,w} (type_of% @removed_faces_equiv.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@removed_faces_equiv.{u,v,w}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.removed_faces_equiv.{u,v,w})
    (type_of% (realize signature.{u,v,w} (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; curl p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 (x : p.1 → p.2.2.1)) (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.Coordinates.removed_faces_equiv
  realizationName := `Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.Coordinates.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨family.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,v,w} (fun _ p x => letI := p.2.2.2.1; letI := p.2.2.2.2.1; letI := p.2.2.2.2.2.1; curl p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 (x : p.1 → p.2.2.1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceFaceRemoval
    definition := none
    coordinates := #[0,1,2,6,7,9]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","arg","body","body","body","arg","fn"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Coordinates

namespace Bipyramid

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ, Σ A : Type w, AddCommGroup A)
  (fun p => Vertex p.1 → p.2.1) (fun p => Edge p.1 → p.2.1)

def actual : Realization signature.{w} := realize signature
  (fun _ p x => letI := p.2.2; gradient p.1 p.2.1 x) (fun e => nomatch e)

def rejected : Realization signature.{w} := realize signature
  (fun _ p _ => letI := p.2.2; (0 : Edge p.1 → p.2.1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{w}
  Law R := ∀ (n : ℕ) [NeZero n] {A : Type w} [AddCommGroup A],
    (∀ g : Vertex n → A, R.readout () ⟨n, A, inferInstance⟩ g = 0 ↔ ∃ a, g = fun _ => a) ∧
    (curl (leftFace n) (rightFace n) : (Edge n → A) →+ (Face n → A)).ker =
      (gradient n A).range ∧
    ∀ v : Face n → A,
      v ∈ (curl (leftFace n) (rightFace n) : (Edge n → A) →+ (Face n → A)).range ↔
        ∑ f, v f = 0

theorem rejected_law : ¬ arena.{w}.Law rejected.{w} := by
  intro h
  exact pole_nonconstant (((h 1 (A := Z.{w})).1 pole).mp rfl)

theorem dependence : ObservationalDependence signature.{w} actual := by
  intro _
  refine ⟨⟨1, Z.{w}, inferInstance⟩, (0 : Vertex 1 → Z.{w}), pole, ?_⟩
  intro h
  have h1 : gradient 1 Z.{w} 0 = gradient 1 Z.{w} pole := h
  exact pole_nonconstant (((bipyramid_exact 1 (A := Z.{w})).1 pole).mp
    (h1.symm.trans (map_zero (gradient 1 Z.{w}))))

def family : Registration arena.{w} (type_of% @bipyramid_exact.{w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bipyramid_exact.{w}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.bipyramid_exact.{w})
    (type_of% (realize signature.{w} (fun _ p x => letI := p.2.2; gradient p.1 p.2.1 x) (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.Bipyramid.bipyramid_exact
  realizationName := `Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.Bipyramid.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{w}⟩
  objectArena := .source ⟨arena.{w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{w} ⟨family.{w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{w} (fun _ p x => letI := p.2.2; gradient p.1 p.2.1 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceFaceRemoval
    definition := none
    coordinates := #[0,2]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","body","fn","arg","fn","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Bipyramid

namespace RemovedBipyramid

abbrev signature : Signature := Reg.Support.UniverseSingleReadout.signature (Σ _ : ℕ, Σ A : Type w, AddCommGroup A)
  (fun p => letI := p.2.2; (Vertex p.1 → p.2.1) →+ (Edge p.1 → p.2.1)) (fun p => letI := p.2.2; AddSubgroup (Edge p.1 → p.2.1))

def actual : Realization signature.{w} := realize signature
  (fun _ p x => letI := p.2.2; (x : (Vertex p.1 → p.2.1) →+ (Edge p.1 → p.2.1)).range) (fun e => nomatch e)

def rejected : Realization signature.{w} := realize signature
  (fun _ p _ => letI := p.2.2; (⊤ : AddSubgroup (Edge p.1 → p.2.1))) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{w}
  Law R := ∀ (n : ℕ) [NeZero n] {A : Type w} [AddCommGroup A] (S : Set (Face n))
    (f₀ : Face n) (_ : f₀ ∈ S),
    ∃ φ : (closedOff (leftFace n) (rightFace n) S : AddSubgroup (Edge n → A)) ⧸
        (R.readout () ⟨n, A, inferInstance⟩ (gradient n A) : AddSubgroup (Edge n → A)).addSubgroupOf
          (closedOff (leftFace n) (rightFace n) S) ≃+
          ({f // f ∈ S ∧ f ≠ f₀} → A),
      ∀ (c : (closedOff (leftFace n) (rightFace n) S : AddSubgroup (Edge n → A))) f,
        φ (QuotientAddGroup.mk c) f = curl (leftFace n) (rightFace n) (c : Edge n → A) f

theorem rejected_law : ¬ arena.{w}.Law rejected.{w} := by
  intro h
  obtain ⟨c, hc⟩ := bipyramid_nonclosed.{w}
  obtain ⟨φ, hφ⟩ := h 1 (A := Z.{w}) Set.univ (false, 0) trivial
  have h1 : φ (QuotientAddGroup.mk (bipyramidFull c)) = 0 :=
    (congrArg φ ((QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.mem_addSubgroupOf.mpr trivial))).trans (map_zero φ)
  exact hc ((hφ (bipyramidFull c) ⟨(true, 0), trivial, by simp⟩).symm.trans (congrFun h1 _))

theorem dependence : ObservationalDependence signature.{w} actual := by
  intro _
  refine ⟨⟨1, Z.{w}, inferInstance⟩, gradient 1 Z.{w},
    (0 : (Vertex 1 → Z.{w}) →+ (Edge 1 → Z.{w})), ?_⟩
  intro h
  have h1 : (gradient 1 Z.{w}).range = (0 : (Vertex 1 → Z.{w}) →+ (Edge 1 → Z.{w})).range := h
  have h3 : gradient 1 Z.{w} pole ∈ (0 : (Vertex 1 → Z.{w}) →+ (Edge 1 → Z.{w})).range := by
    rw [← h1]
    exact ⟨pole, rfl⟩
  obtain ⟨_, h2⟩ := h3
  exact pole_nonconstant (((bipyramid_exact 1 (A := Z.{w})).1 pole).mp h2.symm)

def family : Registration arena.{w} (type_of% @bipyramid_removed_faces.{w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bipyramid_removed_faces.{w}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.bipyramid_removed_faces.{w})
    (type_of% (realize signature.{w} (fun _ p x => letI := p.2.2; (x : (Vertex p.1 → p.2.1) →+ (Edge p.1 → p.2.1)).range) (fun e => nomatch e))) Unit Unit := {
  unitName := `Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.RemovedBipyramid.bipyramid_removed_faces
  realizationName := `Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval.RemovedBipyramid.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{w}⟩
  objectArena := .source ⟨arena.{w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{w} ⟨family.{w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{w} (fun _ p x => letI := p.2.2; (x : (Vertex p.1 → p.2.1) →+ (Edge p.1 → p.2.1)).range) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.SurfaceFaceRemoval
    definition := none
    coordinates := #[0,2]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","fn","arg","fn","fn","fn","arg","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end RemovedBipyramid

end Reg.D5.S3.HomologicalAlgebra.SurfaceFaceRemoval
