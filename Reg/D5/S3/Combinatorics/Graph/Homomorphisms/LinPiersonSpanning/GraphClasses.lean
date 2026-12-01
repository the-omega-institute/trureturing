import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses
import Reg.Support.SingleDependentReadout

/-! Source-bound observations for Lin–Pierson's graph classes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses

open LinPiersonClone
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

private abbrev singleSignature := _root_.Reg.Support.SingleDependentReadout.signature

private theorem graph_count_positive (n : ℕ) : 0 < graphCount n :=
  Nat.card_pos_iff.mpr ⟨⟨Quotient.mk _ ⊥⟩, inferInstance⟩

private def empty_twin_class : FalseTwinClass 2 :=
  ⟨Quotient.mk _ ⊥, ⟨0, 1, by decide, fun _ => Iff.rfl⟩⟩

private theorem false_twin_two_positive : 0 < Nat.card (FalseTwinClass 2) :=
  Nat.card_pos_iff.mpr ⟨⟨empty_twin_class⟩, inferInstance⟩

private theorem top_has_no_false_twins (A : Type*) :
    ¬ HasFalseTwins (⊤ : SimpleGraph A) := by
  rintro ⟨x, y, hxy, h⟩
  exact (show ¬ (⊤ : SimpleGraph A).Adj x x from SimpleGraph.irrefl _) ((h x).mpr
    (fun he => hxy he.symm))

private theorem surjection_has_distinct_values {A B : Type} {f : A → B}
    (hf : Function.Surjective f) {b c : B} (hbc : b ≠ c) :
    ∃ x y, f x ≠ f y := by
  obtain ⟨x, hx⟩ := hf b
  obtain ⟨y, hy⟩ := hf c
  exact ⟨x, y, fun h => hbc (hx.symm.trans (h.trans hy))⟩

namespace FalseTwinSuccessor

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => n * graphCount n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ,
    Nat.card (FalseTwinClass (n + 1)) ≤ R.readout () () n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (Nat.not_lt_zero _) (false_twin_two_positive.trans_le (h 1))

def source_registration :
    Registration arena (type_of% (@LinPiersonClone.falseTwinClass_card_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@LinPiersonClone.falseTwinClass_card_le, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change 0 * graphCount 0 ≠ 1 * graphCount 1
    simpa using (graph_count_positive 1).ne

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@LinPiersonClone.falseTwinClass_card_le) (Realization signature) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.FalseTwinSuccessor
    "falseTwinClass_card_le_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.FalseTwinSuccessor
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n * graphCount n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FalseTwinSuccessor

namespace FalseTwinAllOrders

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => (n - 1) * graphCount (n - 1)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ,
    Nat.card (FalseTwinClass n) ≤ R.readout () () n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (Nat.not_lt_zero _) (false_twin_two_positive.trans_le (h 2))

def source_registration :
    Registration arena (type_of% (@LinPiersonClone.falseTwinClass_card_le_all)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@LinPiersonClone.falseTwinClass_card_le_all, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 2, ?_⟩
    change 0 * graphCount 0 ≠ 1 * graphCount 1
    simpa using (graph_count_positive 1).ne

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@LinPiersonClone.falseTwinClass_card_le_all) (Realization signature) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.FalseTwinAllOrders
    "falseTwinClass_card_le_all_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.FalseTwinAllOrders
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => (n - 1) * graphCount (n - 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FalseTwinAllOrders

namespace ExceptionalClass

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => (n - 1) * graphCount (n - 1)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (good : ∀ n, GraphClass n → Prop)
    (_ : ∀ n g, ¬ ClassHasFalseTwins g → good n g) (n : ℕ),
    Nat.card {g : GraphClass n // ¬ good n g} ≤ R.readout () () n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let good : ∀ n, GraphClass n → Prop := fun _ g => ¬ ClassHasFalseTwins g
  have hp : 0 < Nat.card {g : GraphClass 2 // ¬ good 2 g} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨empty_twin_class.val, fun hg => hg empty_twin_class.property⟩⟩,
      inferInstance⟩
  exact (Nat.not_lt_zero _) (hp.trans_le (h good (fun _ _ hg => hg) 2))

def source_registration :
    Registration arena (type_of% (@LinPiersonClone.exceptionalClass_card_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@LinPiersonClone.exceptionalClass_card_le, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 2, ?_⟩
    change 0 * graphCount 0 ≠ 1 * graphCount 1
    simpa using (graph_count_positive 1).ne

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@LinPiersonClone.exceptionalClass_card_le) (Realization signature) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.ExceptionalClass
    "exceptionalClass_card_le_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.ExceptionalClass
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => (n - 1) * graphCount (n - 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExceptionalClass

namespace AdjacentRatio

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => (n : ℝ) * graphCount n / graphCount (n + 1)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, R.readout () () n =
    ((n : ℝ) * (n + 1) * (1 / 2 : ℝ) ^ n) *
      (normalizedGraphCount n / normalizedGraphCount (n + 1))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 0
  change (1 : ℝ) = _ at hb
  rw [← adjacentGraphCount_ratio] at hb
  norm_num at hb

def source_registration :
    Registration arena (type_of% (@LinPiersonClone.adjacentGraphCount_ratio)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@LinPiersonClone.adjacentGraphCount_ratio, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change ((0 : ℕ) : ℝ) * graphCount 0 / graphCount (0 + 1) ≠
      ((1 : ℕ) : ℝ) * graphCount 1 / graphCount (1 + 1)
    have h1 : (0 : ℝ) < graphCount 1 := by exact_mod_cast graph_count_positive 1
    have h2 : (0 : ℝ) < graphCount 2 := by exact_mod_cast graph_count_positive 2
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, zero_div, one_mul]
    exact (div_pos h1 h2).ne

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@LinPiersonClone.adjacentGraphCount_ratio) (Realization signature) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.AdjacentRatio
    "adjacentGraphCount_ratio_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.AdjacentRatio
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => (n : ℝ) * graphCount n / graphCount (n + 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AdjacentRatio

namespace RootClone

abbrev signature.{u} : Signature :=
  { Params := Σ A : Type u, SimpleGraph A
    State := fun p => p.1
    Role := Unit
    finiteRole := inferInstance
    nonemptyRole := inferInstance
    Output := fun _ p => SimpleGraph (Option p.1)
    Anchor := Empty
    finiteAnchor := inferInstance }

def actual.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ p r => cloneRoot p.2 r) (fun e => nomatch e)

private def rejected.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => ⊤) (fun e => nomatch e)

abbrev arena.{u} : Arena where
  signature := signature.{u}
  Law R := ∀ {A : Type u} (G : SimpleGraph A) (r : A), HasFalseTwins (R.readout () ⟨A, G⟩ r)

private theorem rejected_law.{u} : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  exact top_has_no_false_twins _ (h (⊥ : SimpleGraph (ULift.{u} Unit)) ⟨()⟩)

def source_registration.{u} :
    Registration arena.{u} (type_of% (@LinPiersonClone.cloneRoot_hasFalseTwins.{u})) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨@LinPiersonClone.cloneRoot_hasFalseTwins.{u}, rejected.{u}, rejected_law.{u}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let A := ULift.{u} Bool
    let a : A := ⟨false⟩
    let b : A := ⟨true⟩
    refine ⟨⟨A, ⊤⟩, a, b, ?_⟩
    change cloneRoot (⊤ : SimpleGraph A) a ≠ cloneRoot (⊤ : SimpleGraph A) b
    intro he
    have hd : (cloneRoot (⊤ : SimpleGraph A) b).Adj none (some a) :=
      fun hh => (by decide : true ≠ false) (congrArg ULift.down hh)
    rw [← he] at hd
    exact hd rfl

def registration.{u} :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@LinPiersonClone.cloneRoot_hasFalseTwins.{u}) (Realization signature.{u}) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.RootClone
    "cloneRoot_hasFalseTwins_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.RootClone.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p r => cloneRoot p.2 r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RootClone

namespace FiniteClone

abbrev signature : Signature :=
  singleSignature ℕ (fun n => SimpleGraph (Fin n) × Fin n)
    (fun n => SimpleGraph (Fin (n + 1)))

def actual : Realization signature :=
  realize signature (fun _ _ p => cloneFin p) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {H : SimpleGraph (Fin (n + 1))}, HasFalseTwins H →
    ∃ p : SimpleGraph (Fin n) × Fin n, Nonempty (R.readout () n p ≃g H)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let H : SimpleGraph (Fin (1 + 1)) := ⊥
  have ht : HasFalseTwins H := ⟨0, 1, by decide, fun _ => Iff.rfl⟩
  obtain ⟨p, ⟨e⟩⟩ := h ht
  exact top_has_no_false_twins _ ((hasFalseTwins_iff e).mpr ht)

def source_registration : Registration arena (type_of% (@LinPiersonClone.exists_cloneFin_iso)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@LinPiersonClone.exists_cloneFin_iso, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨2, (⊥, 0), (⊤, 0), ?_⟩
    change cloneFin (⊥, (0 : Fin 2)) ≠ cloneFin (⊤, (0 : Fin 2))
    intro he
    let a : Fin (2 + 1) := (finSuccEquiv 2).symm (some 0)
    let b : Fin (2 + 1) := (finSuccEquiv 2).symm (some 1)
    have hd : (cloneFin (⊤, (0 : Fin 2))).Adj a b := by
      change (((finSuccEquiv 2) a).getD 0) ≠ (((finSuccEquiv 2) b).getD 0)
      simp only [a, b, Equiv.apply_symm_apply, Option.getD_some]
      decide
    rw [← he] at hd
    exact hd

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@LinPiersonClone.exists_cloneFin_iso) (Realization signature) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.FiniteClone
    "exists_cloneFin_iso_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.FiniteClone.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => cloneFin p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteClone

namespace ClassClone

abbrev signature : Signature :=
  singleSignature ℕ (fun n => RootedGraphClass n) (fun n => FalseTwinClass (n + 1))

def actual : Realization signature :=
  realize signature (fun _ n x => cloneClass n x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature
    (fun _ n x => Classical.choice (show Nonempty (FalseTwinClass (n + 1)) from ⟨cloneClass n x⟩))
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, Function.Surjective (R.readout () n)

private theorem dependence_at_two :
    ∃ x y, cloneClass 2 x ≠ cloneClass 2 y := by
  let x : RootedGraphClass 2 := Quotient.mk _ ((⊥ : SimpleGraph (Fin 2)), 0)
  let y : RootedGraphClass 2 := Quotient.mk _ ((⊤ : SimpleGraph (Fin 2)), 0)
  refine ⟨x, y, ?_⟩
  intro he
  have hq : Quotient.mk (graphIsoSetoid 3) (cloneFin (⊥, (0 : Fin 2))) =
      Quotient.mk (graphIsoSetoid 3) (cloneFin (⊤, (0 : Fin 2))) :=
    congrArg Subtype.val he
  obtain ⟨e⟩ := Quotient.exact hq
  let a : Fin (2 + 1) := (finSuccEquiv 2).symm (some 0)
  let b : Fin (2 + 1) := (finSuccEquiv 2).symm (some 1)
  have hadj : (cloneFin (⊤, (0 : Fin 2))).Adj a b := by
    change (((finSuccEquiv 2) a).getD 0) ≠ (((finSuccEquiv 2) b).getD 0)
    simp only [a, b, Equiv.apply_symm_apply, Option.getD_some]
    decide
  exact (e.symm.map_adj_iff).mpr hadj

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨x, y, hxy⟩ := dependence_at_two
  obtain ⟨x', hx'⟩ := h 2 (cloneClass 2 x)
  obtain ⟨y', hy'⟩ := h 2 (cloneClass 2 y)
  have he : rejected.readout () 2 x' = rejected.readout () 2 y' := rfl
  exact hxy (hx'.symm.trans (he.trans hy'))

def source_registration :
    Registration arena (type_of% (@LinPiersonClone.cloneClass_surjective)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@LinPiersonClone.cloneClass_surjective, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    obtain ⟨x, y, hxy⟩ := dependence_at_two
    exact ⟨2, x, y, hxy⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@LinPiersonClone.cloneClass_surjective) (Realization signature) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.ClassClone
    "cloneClass_surjective_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.ClassClone.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n x => cloneClass n x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ClassClone

namespace RootRepresentative

abbrev signature : Signature :=
  singleSignature ℕ (fun n => GraphClass n × Fin n) (fun n => RootedGraphClass n)

def actual : Realization signature :=
  realize signature (fun _ n x => rootRepresentative n x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature
    (fun _ n x => Classical.choice
      (show Nonempty (RootedGraphClass n) from ⟨rootRepresentative n x⟩))
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, Function.Surjective (R.readout () n)

private theorem dependence_at_two :
    ∃ x y, rootRepresentative 2 x ≠ rootRepresentative 2 y := by
  let b : RootedGraphClass 2 := Quotient.mk _ ((⊥ : SimpleGraph (Fin 2)), 0)
  let c : RootedGraphClass 2 := Quotient.mk _ ((⊤ : SimpleGraph (Fin 2)), 0)
  apply surjection_has_distinct_values (rootRepresentative_surjective 2) (b := b) (c := c)
  intro h
  obtain ⟨e, _⟩ := Quotient.exact h
  exact (e.symm.map_adj_iff).mpr (show (0 : Fin 2) ≠ 1 by decide)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨x, y, hxy⟩ := dependence_at_two
  obtain ⟨x', hx'⟩ := h 2 (rootRepresentative 2 x)
  obtain ⟨y', hy'⟩ := h 2 (rootRepresentative 2 y)
  have he : rejected.readout () 2 x' = rejected.readout () 2 y' := rfl
  exact hxy (hx'.symm.trans (he.trans hy'))

def source_registration :
    Registration arena (type_of% (@LinPiersonClone.rootRepresentative_surjective)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@LinPiersonClone.rootRepresentative_surjective, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    obtain ⟨x, y, hxy⟩ := dependence_at_two
    exact ⟨2, x, y, hxy⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@LinPiersonClone.rootRepresentative_surjective) (Realization signature) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.RootRepresentative
    "rootRepresentative_surjective_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.RootRepresentative
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n x => rootRepresentative n x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RootRepresentative

private theorem empty_proportion (n : ℕ) :
    classProportion (fun _ : GraphClass n => ¬ True) = 0 := by
  have he : IsEmpty {g : GraphClass n // ¬ True} := ⟨fun g => g.property trivial⟩
  unfold classProportion
  rw [Nat.card_eq_zero.mpr (Or.inl he), Nat.cast_zero, zero_div]

namespace ComplementProportion

abbrev signature : Signature :=
  singleSignature ℕ (fun n => GraphClass n → Prop) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ P => classProportion P) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (P : GraphClass n → Prop),
    R.readout () n P + classProportion (fun g => ¬ P g) = 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h (n := 0) (fun _ => True)
  change (0 : ℝ) + classProportion (fun _ : GraphClass 0 => ¬ True) = 1 at he
  rw [zero_add, empty_proportion] at he
  exact zero_ne_one he

def source_registration : Registration arena (type_of% (@LinPiersonClone.classProportion_add_compl)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@LinPiersonClone.classProportion_add_compl, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨0, fun _ => True, fun _ => ¬ True, ?_⟩
    change classProportion (fun _ : GraphClass 0 => True) ≠
      classProportion (fun _ : GraphClass 0 => ¬ True)
    have he := classProportion_add_compl (n := 0) (fun _ => True)
    rw [empty_proportion, add_zero] at he
    rw [he, empty_proportion]
    exact one_ne_zero

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@LinPiersonClone.classProportion_add_compl) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.ComplementProportion.classProportion_add_compl_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses.ComplementProportion.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ P => classProportion P) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ComplementProportion

end Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.GraphClasses
