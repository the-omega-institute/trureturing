import D5.S3.Combinatorics.Poset.UMEL.Shellability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Combinatorics.Poset.UMEL.Shellability

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

open scoped CFL.Poset
open Quiver CoronFerroniLi
open CFL.CoverBridge (edgeLabel coverEL_to_pathEL)

universe u v

set_option linter.checkUnivs false in
private abbrev LabelParams :=
  Σ (P : Type u) (_ : PartialOrder P), Type v

set_option linter.checkUnivs false in
private abbrev coverLabelSig : Signature :=
  Reg.Support.UniverseSingleReadout.signature LabelParams.{u,v}
    (fun p => @CoverLabel p.1 p.2.1 p.2.2)
    (fun p => @CFL.Poset.EdgeLabel p.1 p.2.2 p.2.1)

private def edgeReadout : Realization coverLabelSig.{u,v} :=
  realize coverLabelSig (fun _ p f => fun {x y} => @edgeLabel p.1 p.2.1 p.2.2 f x y)
    (fun e => nomatch e)

private def constantEdge : Realization coverLabelSig.{u,v} :=
  realize coverLabelSig (fun _ p f => fun {x y} e =>
    Classical.choice (show Nonempty p.2.2 from ⟨@edgeLabel p.1 p.2.1 p.2.2 f x y e⟩))
    (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev labelArena : Arena where
  signature := coverLabelSig.{u,v}
  Law R := ∀ {P : Type u} [p : PartialOrder P] {Λ : Type v} [LinearOrder Λ]
    (f : CoverLabel P Λ), CoverEL f → CFL.Poset.IsEL (fun {x y} => R.readout () ⟨P, p, Λ⟩ f (x := x) (y := y))

private abbrev Diamond := ULift.{u} (Bool × Bool)
private abbrev TwoLabels := ULift.{v} Bool

private def bottom : Diamond.{u} := ⟨(false, false)⟩
private def vertical : Diamond.{u} := ⟨(false, true)⟩
private def horizontal : Diamond.{u} := ⟨(true, false)⟩
private def top : Diamond.{u} := ⟨(true, true)⟩

local instance diamondLE : DecidableLE Diamond.{u} := fun x y =>
  inferInstanceAs (Decidable (x.down.1 ≤ y.down.1 ∧ x.down.2 ≤ y.down.2))

local instance diamondLT : DecidableLT Diamond.{u} := fun _ _ =>
  decidable_of_iff _ lt_iff_le_not_ge.symm

local instance diamondCovBy (x y : Diamond.{u}) : Decidable (x ⋖ y) :=
  decidable_of_iff (x < y ∧ ∀ z : Diamond.{u}, x < z → ¬ z < y) Iff.rfl

private def diamondLabel : CoverLabel Diamond.{u} TwoLabels.{v} :=
  fun e => ⟨e.val.1.down.1 != e.val.2.down.1⟩

private def diamondGrade (x : Diamond.{u}) : ℕ := x.down.1.toNat + x.down.2.toNat

private theorem diamondGrade_le : ∀ x : Diamond.{u}, diamondGrade x ≤ 2 := by decide

private theorem diamondCover_grade :
    ∀ x y : Diamond.{u}, x ⋖ y → diamondGrade x + 1 = diamondGrade y := by decide

private theorem saturated_grade {x y : Diamond.{u}} {d : List Diamond.{u}}
    (h : Saturated x y d) : diamondGrade x + d.length = diamondGrade y := by
  induction d generalizing x with
  | nil =>
    change x = y at h
    subst y
    simp
  | cons z d ih =>
    have h₁ := diamondCover_grade x z h.1
    have h₂ := ih h.2
    simp only [List.length_cons]
    omega

private theorem saturated_shapes {x y : Diamond.{u}} {d : List Diamond.{u}}
    (h : Saturated x y d) :
    (x = y ∧ d = []) ∨ (x ⋖ y ∧ d = [y]) ∨
      (x = bottom ∧ y = top ∧ (d = [vertical, top] ∨ d = [horizontal, top])) := by
  have hlen := saturated_grade h
  have hbound := diamondGrade_le y
  cases d with
  | nil => exact Or.inl ⟨h, rfl⟩
  | cons z d =>
    cases d with
    | nil =>
      have he : z = y := h.2
      subst z
      exact Or.inr (Or.inl ⟨h.1, rfl⟩)
    | cons w d =>
      have hempty : d = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
      subst d
      have hwy : w = y := h.2.2
      subst w
      have valid : ∀ a b c : Diamond.{u}, a ⋖ b → b ⋖ c →
          a = bottom ∧ c = top ∧ (b = vertical ∨ b = horizontal) := by decide
      obtain ⟨hx, hy, hz⟩ := valid x z y h.1 h.2.1
      subst x
      subst y
      rcases hz with rfl | rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inr rfl⟩)

private theorem comparable_shapes :
    ∀ x y : Diamond.{u}, x ≤ y → x = y ∨ x ⋖ y ∨ (x = bottom ∧ y = top) := by decide

private theorem bottom_vertical : bottom.{u} ⋖ vertical.{u} := by decide
private theorem vertical_top : vertical.{u} ⋖ top.{u} := by decide
private theorem bottom_horizontal : bottom.{u} ⋖ horizontal.{u} := by decide
private theorem horizontal_top : horizontal.{u} ⋖ top.{u} := by decide

private theorem diamondEL : CoverEL diamondLabel.{u,v} := by
  intro x y hxy
  rcases comparable_shapes x y hxy with h | h | ⟨hx, hy⟩
  · subst y
    refine ⟨[], rfl, trivial, ?_⟩
    intro d hd
    have he : d = [] := List.length_eq_zero_iff.mp (by have := saturated_grade hd; omega)
    subst d
    exact ⟨fun _ => rfl, trivial⟩
  · refine ⟨[y], ⟨h, rfl⟩, trivial, ?_⟩
    intro d hd
    have hlen := saturated_grade hd
    have hstep := diamondCover_grade x y h
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (show d.length = 1 by omega)
    have he : z = y := hd.2
    subst z
    exact ⟨fun _ => rfl, Or.inr ⟨rfl, trivial⟩⟩
  · subst x
    subst y
    have hvt : Saturated bottom.{u} top.{u} [vertical.{u}, top.{u}] :=
      ⟨bottom_vertical, vertical_top, rfl⟩
    refine ⟨_, hvt, by change (ULift.up false : TwoLabels.{v}) ≤ ULift.up true ∧ True; decide, ?_⟩
    intro d hd
    rcases saturated_shapes hd with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, h | h⟩
    · exact False.elim ((by decide : bottom.{u} ≠ top.{u}) hbad)
    · exact False.elim ((by decide : ¬ bottom.{u} ⋖ top.{u}) hbad)
    · subst d
      exact ⟨fun _ => rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, trivial⟩⟩⟩
    · subst d
      constructor
      · intro hbad
        exact False.elim ((by decide : ¬ (ULift.up true : TwoLabels.{v}) ≤ ULift.up false) hbad.1)
      · exact Or.inl (show (ULift.up false : TwoLabels.{v}) < ULift.up true by decide)

private theorem constantRejected : ¬ labelArena.{u,v}.Law constantEdge := by
  intro h
  have hel := h diamondLabel.{u,v} diamondEL
  obtain ⟨p, _, unique, _⟩ := hel bottom.{u} top.{u} (by decide)
  let pv : Path bottom.{u} top.{u} := (@Hom.toPath Diamond.{u} inferInstance bottom.{u} vertical.{u} ⟨bottom_vertical⟩).cons ⟨vertical_top⟩
  let ph : Path bottom.{u} top.{u} := (@Hom.toPath Diamond.{u} inferInstance bottom.{u} horizontal.{u} ⟨bottom_horizontal⟩).cons ⟨horizontal_top⟩
  have hv : CFL.Poset.Rising (constantEdge.readout () ⟨Diamond.{u}, inferInstance, TwoLabels.{v}⟩
      diamondLabel.{u,v}) pv := by
    simp [CFL.Poset.Rising, CFL.Poset.labels, Hom.toPath, pv, constantEdge, realize]
  have hh : CFL.Poset.Rising (constantEdge.readout () ⟨Diamond.{u}, inferInstance, TwoLabels.{v}⟩
      diamondLabel.{u,v}) ph := by
    simp [CFL.Poset.Rising, CFL.Poset.labels, Hom.toPath, ph, constantEdge, realize]
  have heq := (unique pv hv).trans (unique ph hh).symm
  have he := congrArg (CFL.Poset.labels (edgeLabel diamondLabel.{u,v})) heq
  change [ULift.up false, ULift.up true] = ([ULift.up true, ULift.up false] : List TwoLabels.{v}) at he
  exact (by decide : [ULift.up false, ULift.up true] ≠ ([ULift.up true, ULift.up false] : List TwoLabels.{v})) he

private theorem edgeDependence : ObservationalDependence coverLabelSig.{u,v} edgeReadout := by
  intro i
  refine ⟨⟨Diamond.{u}, inferInstance, TwoLabels.{v}⟩, (fun _ => ⟨false⟩), (fun _ => ⟨true⟩), ?_⟩
  intro eq
  have he := congrArg (fun (f : CFL.Poset.EdgeLabel Diamond.{u} TwoLabels.{v}) =>
    f (x := bottom) (y := vertical) ⟨bottom_vertical⟩) eq
  change (ULift.up false : TwoLabels.{v}) = ULift.up true at he
  exact (by decide : (ULift.up false : TwoLabels.{v}) ≠ ULift.up true) he

def labelFamily : _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily.Registration
    labelArena.{u,v} (type_of% (@coverEL_to_pathEL.{u,v})) where
  actual := edgeReadout
  bridge := Iff.rfl
  variation := ⟨@coverEL_to_pathEL.{u,v}, constantEdge, constantRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ constantRejected
  dependence := edgeDependence

def coverEL_to_pathEL_audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@CFL.CoverBridge.coverEL_to_pathEL.{u,v}) (Realization coverLabelSig.{u,v}) Unit Unit where
  unitName := `CFL.CoverBridge.coverEL_to_pathEL.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Poset.UMEL.Shellability.labelFamily
  realizationSource := none
  generated := false
  arena := .source ⟨labelArena.{u,v}⟩
  objectArena := .source ⟨labelArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source labelArena.{u,v} ⟨labelFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coverLabelSig.{u,v} (edgeReadout).readout (edgeReadout).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.UMEL.Shellability
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"],
      stateBinder := 4,
      functionOperand := false,
      stateOperand := none,
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms labelFamily
#print axioms coverEL_to_pathEL_audit

end
end Reg.D5.S3.Combinatorics.Poset.UMEL.Shellability
