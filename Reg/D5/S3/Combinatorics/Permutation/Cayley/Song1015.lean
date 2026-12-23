import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Permutation.Cayley.Song1015
import Reg.Support.DependentFamily

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.Cayley.Song1015
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1015

universe u

noncomputable section

abbrev Family (m l : ℕ) :=
  (U : Type u) → [LinearOrder U] → [Fintype U] → AvoidersOn m l U ≃ PartsOn m l U

abbrev Parameters :=
  Σ m : ℕ, Σ l : ℕ, Σ _ : Family.{u} m l,
    Σ U : Type u, Σ V : Type u, Σ orderU : LinearOrder U, Σ orderV : LinearOrder V,
      Σ _ : Fintype U, Σ _ : Fintype V,
        @OrderIso U V orderU.toPartialOrder.toLE orderV.toPartialOrder.toLE

namespace Parameters

abbrev m (p : Parameters.{u}) : ℕ := p.1
abbrev l (p : Parameters.{u}) : ℕ := p.2.1
abbrev family (p : Parameters.{u}) : Family.{u} p.m p.l := p.2.2.1
abbrev U (p : Parameters.{u}) : Type u := p.2.2.2.1
abbrev V (p : Parameters.{u}) : Type u := p.2.2.2.2.1
abbrev orderU (p : Parameters.{u}) : LinearOrder p.U := p.2.2.2.2.2.1
abbrev orderV (p : Parameters.{u}) : LinearOrder p.V := p.2.2.2.2.2.2.1
abbrev finiteU (p : Parameters.{u}) : Fintype p.U := p.2.2.2.2.2.2.2.1
abbrev finiteV (p : Parameters.{u}) : Fintype p.V := p.2.2.2.2.2.2.2.2.1
abbrev iso (p : Parameters.{u}) :
    @OrderIso p.U p.V p.orderU.toPartialOrder.toLE p.orderV.toPartialOrder.toLE :=
  p.2.2.2.2.2.2.2.2.2

end Parameters

abbrev signature : Signature where
  Params := Parameters.{u}
  State p := @AvoidersOn p.m p.l p.U p.orderU p.finiteU
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := @PartsOn p.m p.l p.V p.finiteV
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature
    (fun _ p w =>
      @relabelParts p.m p.l p.U p.V p.orderU p.orderV p.finiteU p.finiteV
        p.iso (@Parameters.family p p.U p.orderU p.finiteU w))
    (fun e => nomatch e)

def arena : Arena where
  signature := signature.{u}
  Law R := ∀ (m l : ℕ), 0 < m + l →
    ∃ family : Family.{u} m l,
      ∀ (U V : Type u) [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
        (e : U ≃o V) (w : AvoidersOn m l U),
        family V (relabelWord e w) =
          R.readout () ⟨m, l, family, U, V, inferInstance, inferInstance,
            inferInstance, inferInstance, e⟩ w

def partOne (m l : ℕ) (h : 0 < m+l) : PointedParts m l 2 := by
  refine .inr ⟨⟨⟨1, by decide⟩, by decide⟩, 1, ?_, ⟨0, by omega⟩, ⟨0, rfl⟩⟩
  change Avoider m l 1 1
  refine ⟨⟨fun _ => 0, ?_⟩, ?_⟩
  · intro x
    exact ⟨0, Subsingleton.elim _ _⟩
  · intro hc
    obtain ⟨f, hf, _⟩ := hc
    have hf := hf.injective (Subsingleton.elim (f 0) (f ⟨1, by omega⟩))
    exact Nat.zero_ne_one (congrArg Fin.val hf)

def partTwo (m l : ℕ) : PointedParts m l 2 :=
  .inr ⟨⟨⟨2, by decide⟩, by decide⟩, 0, ⟨⟨Fin.elim0, fun x => x.elim0⟩,
      fun hc => by obtain ⟨f, _⟩ := hc; exact (f 0).elim0⟩, 0, ⟨0, rfl⟩⟩

def suffixSize {m l n : ℕ} : PointedParts m l n → ℕ
  | .inl _ => 0
  | .inr data => data.1.val.val

theorem parts_ne (m l : ℕ) (h : 0 < m+l) :
    partOne m l h ≠ partTwo m l := by
  intro eq
  exact (by decide : (1 : ℕ) ≠ 2) (congrArg suffixSize eq)

def flipAtTwo (m l n : ℕ) (z : PointedParts m l n) : PointedParts m l n := by
  classical
  by_cases hr : 0 < m + l
  · by_cases h : n = 2
    · subst n
      exact if z = partTwo m l then partOne m l hr else partTwo m l
    · exact z
  · exact z

theorem flipAtTwo_ne (m l : ℕ) (hr : 0 < m+l) (z : PointedParts m l 2) :
    z ≠ flipAtTwo m l 2 z := by
  classical
  unfold flipAtTwo
  simp only [dite_eq_left hr]
  by_cases hz : z = partTwo m l
  · simpa [hz] using (parts_ne m l hr).symm
  · simp [hz]

theorem flipAtTwo_ne_of_card (m l n : ℕ) (hr : 0 < m+l)
    (hn : n = 2) (z : PointedParts m l n) : z ≠ flipAtTwo m l n z := by
  subst n
  exact flipAtTwo_ne m l hr z

def rejected : Realization signature.{u} :=
  realize signature
    (fun _ p w => flipAtTwo p.m p.l (@Fintype.card p.V p.finiteV) (actual.readout () p w))
    (fun e => nomatch e)

theorem word_refl {m l : ℕ} {U : Type u} [LinearOrder U] [Fintype U]
    (w : AvoidersOn m l U) : relabelWord (OrderIso.refl U) w = w := by
  cases w
  rfl

theorem parts_refl {m l : ℕ} {U : Type u} [LinearOrder U] [Fintype U]
    (z : PartsOn m l U) : relabelParts (OrderIso.refl U) z = z := rfl

theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro H
  obtain ⟨family, law⟩ := H 0 1 (by decide)
  let U := ULift.{u} (Fin 2)
  have hc : Fintype.card U = 2 := by simp [U]
  let e := OrderIso.refl U
  let z := cast (congrArg (PointedParts 0 1) hc.symm) (partTwo 0 1)
  let w := (family U).symm z
  have bad := law U U e w
  change family U (relabelWord e w) =
    flipAtTwo 0 1 (Fintype.card U) (relabelParts e (family U w)) at bad
  rw [word_refl, parts_refl, Equiv.apply_symm_apply] at bad
  exact flipAtTwo_ne_of_card 0 1 _ (by decide) hc z bad

def registration : Registration arena.{u}
    (∀ (m l : ℕ), 0 < m+l → ∃ family : Family.{u} m l,
      ∀ (U V : Type u) [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
        (e : U ≃o V) (w : AvoidersOn m l U),
        family V (relabelWord e w) = relabelParts e (family U w)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (@Subsingleton.elim Unit _ j i)).elim, rfl, rejected_law⟩,
    fun i => nomatch i⟩
  dependence := by
    intro i
    cases i
    let family := Classical.choose (result.{u} 0 1 (by decide))
    let U := ULift.{u} (Fin 2)
    have hc : Fintype.card U = 2 := by simp [U]
    let z₁ : PartsOn 0 1 U :=
      cast (congrArg (PointedParts 0 1) hc.symm) (partOne 0 1 (by decide))
    let z₂ : PartsOn 0 1 U := cast (congrArg (PointedParts 0 1) hc.symm) (partTwo 0 1)
    refine ⟨⟨0, 1, family, U, U, inferInstance, inferInstance, inferInstance, inferInstance,
      OrderIso.refl U⟩, (family U).symm z₁, (family U).symm z₂, ?_⟩
    change relabelParts (OrderIso.refl U) (family U ((family U).symm z₁)) ≠
      relabelParts (OrderIso.refl U) (family U ((family U).symm z₂))
    rw [parts_refl, parts_refl, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact fun eq => parts_ne 0 1 (by decide) ((Equiv.cast (congrArg (PointedParts 0 1) hc.symm)).injective eq)

noncomputable def registration_1 :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@_root_.D5.S3.Combinatorics.Permutation.Cayley.Song1015.result.{u})
      (type_of% (realize signature.{u}
        (fun _ p w =>
          @relabelParts p.m p.l p.U p.V p.orderU p.orderV p.finiteU p.finiteV
            p.iso (@Parameters.family p p.U p.orderU p.finiteU w))
        (fun e => nomatch e))) Unit Unit := {
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Permutation.Cayley.Song1015.result
    "Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1015/Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1015.arena/[anonymous]")
    "__information_unit",
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1015.registration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨arena.{u}⟩,
  objectArena := .source ⟨arena.{u}⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source arena.{u} ⟨registration.{u}⟩,
  correspondence := {stage := .evidence, objectStage := .evidence},
  bundleNonempty := .absent,
  readout := some (realize signature.{u}
    (fun _ p w =>
      @relabelParts p.m p.l p.U p.V p.orderU p.orderV p.finiteU p.finiteV
        p.iso (@Parameters.family p p.U p.orderU p.finiteU w))
    (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.Cayley.Song1015,
    definition := none,
    coordinates := #[0, 1, 3, 4, 5, 10],
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"],
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  },
  continuation := .unknown,
  familyRecord := none,
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]
}

end

end Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1015
