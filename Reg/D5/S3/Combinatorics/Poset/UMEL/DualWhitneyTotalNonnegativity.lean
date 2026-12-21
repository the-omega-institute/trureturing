import D5.S3.Combinatorics.Poset.UMEL.DualWhitneyTotalNonnegativity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Combinatorics.Poset.UMEL.DualWhitneyTotalNonnegativity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CoronFerroniLi LeanInformationAudit

noncomputable section
universe u v

private abbrev Params :=
  Σ (V : Type u) (p : PartialOrder V) (_ : @BoundedOrder V p.toLE),
    @GradeMinOrder ℕ V inferInstance p.toPreorder

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params (fun p => p.1ᵒᵈ) (fun _ => ℕ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p =>
    let _ : PartialOrder p.1 := p.2.1
    let _ : BoundedOrder p.1 := p.2.2.1
    let _ : GradeMinOrder ℕ p.1 := p.2.2.2
    @grade ℕ p.1ᵒᵈ _ _ (dualGradeMin p.1).toGradeOrder) (fun e => nomatch e)

private def constantGrade : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [p : PartialOrder V] [b : BoundedOrder V] [Fintype V]
    [g : GradeMinOrder ℕ V],
    UMELShellable.{u,v} V → TN (R.readout () ⟨V, p, b, g⟩)

private abbrev Two := ULift.{u} Bool

local instance twoGrade : GradeMinOrder ℕ Two.{u} where
  grade x := x.down.toNat
  grade_strictMono := by
    intro a b h
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    change a < b at h
    cases a <;> cases b <;> revert h <;> decide
  covBy_grade := by
    intro a b h
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    have hlt : a < b := h.lt
    apply Nat.covBy_iff_add_one_eq.mpr
    cases a <;> cases b <;> revert hlt <;> decide
  isMin_grade := by
    intro a h
    have ha : a = ⊥ := isMin_iff_eq_bot.mp h
    subst a
    exact isMin_bot

private theorem saturated_length {V : Type u} [PartialOrder V] [GradeOrder ℕ V]
    {x y : V} {c : List V} (h : Saturated x y c) :
    grade ℕ x + c.length = grade ℕ y := by
  induction c generalizing x with
  | nil =>
    change x = y at h
    subst y
    simp
  | cons z c ih =>
    have hstep := Nat.covBy_iff_add_one_eq.mp (h.1.grade ℕ)
    have htail := ih h.2
    simp only [List.length_cons]
    omega

private theorem nonemptyCover (x y : Two.{u}) :
    x < y → x ⋖ y := by
  intro h
  refine ⟨h, fun z hx hz => ?_⟩
  have h₁ := (grade_strictMono (𝕆 := ℕ)) hx
  have h₂ := (grade_strictMono (𝕆 := ℕ)) hz
  have hy : grade ℕ y ≤ 1 := by rcases y with ⟨y⟩; cases y <;> decide
  omega

private def oneLabel : CoverLabel Two.{u} (ULift.{v} Bool) := fun _ => ⟨false⟩

private theorem coverEL_two : CoverEL (oneLabel.{u,v}) := by
  intro x y hxy
  by_cases eq : x = y
  · subst y
    refine ⟨[], rfl, trivial, ?_⟩
    intro d hd
    have hlen := saturated_length hd
    have hd' : d = [] := List.length_eq_zero_iff.mp (by omega)
    subst d
    exact ⟨fun _ => rfl, trivial⟩
  · have hcov := nonemptyCover x y (lt_of_le_of_ne hxy eq)
    refine ⟨[y], ⟨hcov, rfl⟩, trivial, ?_⟩
    intro d hd
    have hlen := saturated_length hd
    have hstep := Nat.covBy_iff_add_one_eq.mp (hcov.grade ℕ)
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (show d.length = 1 by omega)
    have hz : z = y := hd.2
    subst z
    exact ⟨fun _ => rfl, Or.inr ⟨rfl, trivial⟩⟩

private theorem twoUMEL : UMELShellable.{u,v} Two.{u} := by
  refine ⟨ULift.{v} Bool, inferInstance, oneLabel, coverEL_two, ?_, ?_, ?_⟩
  · intro x y heq i
    have hxy := (grade_strictMono (𝕆 := ℕ)).injective heq
    subst y
    rfl
  · intro x y z w e f _ _
    change ((coverOutgoing oneLabel y).filter (· < ULift.up false)).card =
      ((coverOutgoing oneLabel w).filter (· < ULift.up false)).card
    have h : ∀ a : ULift.{v} Bool, ¬ a < ULift.up false := by
      rintro ⟨a⟩
      cases a <;> decide
    simp [h]
  · intro x y z w e f _ _
    change ((coverOutgoing oneLabel y).filter (· < ULift.up false)).card ≤
      ((coverOutgoing oneLabel w).filter (· < ULift.up false)).card
    have h : ∀ a : ULift.{v} Bool, ¬ a < ULift.up false := by
      rintro ⟨a⟩
      cases a <;> decide
    simp [h]

private theorem constantGrade_rejected : ¬ arena.{u,v}.Law constantGrade := by
  classical
  intro h
  have huniform := (h (V := Two.{u}) twoUMEL).1
  have hcounts := huniform (⊥ : Two.{u}ᵒᵈ) (⊤ : Two.{u}ᵒᵈ) rfl 0 (by rfl)
  change lowerCount (fun _ : Two.{u}ᵒᵈ => 0) ⊥ 0 =
    lowerCount (fun _ : Two.{u}ᵒᵈ => 0) ⊤ 0 at hcounts
  have eqCount (x : Two.{u}ᵒᵈ) : lowerCount (fun _ : Two.{u}ᵒᵈ => 0) x 0 =
      (Finset.univ.filter fun y => y ≤ x).card := by
    unfold lowerCount
    congr 1
    ext y
    simp
  rw [eqCount, eqCount] at hcounts
  have eqBot : (Finset.univ.filter fun y : Two.{u}ᵒᵈ => y ≤ ⊥) = {⊥} := by
    ext y
    simp [le_bot_iff]
  have eqTop : (Finset.univ.filter fun y : Two.{u}ᵒᵈ => y ≤ ⊤) = Finset.univ := by
    ext y
    simp
  rw [eqBot, eqTop, Finset.card_singleton, Finset.card_univ] at hcounts
  simp [Two] at hcounts

private theorem rankDependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨Two.{u}, inferInstance, inferInstance, twoGrade⟩, ⊥, ⊤, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

def family : _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily.Registration arena.{u,v} (type_of% (@umel_dual_tn.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@umel_dual_tn.{u,v}, constantGrade, constantGrade_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual constantGrade constantGrade_rejected
  dependence := rankDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@umel_dual_tn.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `CoronFerroniLi.umel_dual_tn.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Poset.UMEL.DualWhitneyTotalNonnegativity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.UMEL.DualWhitneyTotalNonnegativity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end
end Reg.D5.S3.Combinatorics.Poset.UMEL.DualWhitneyTotalNonnegativity
