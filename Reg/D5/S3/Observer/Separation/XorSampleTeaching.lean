import D5.S3.Observer.Separation.XorSampleTeaching
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registrations for two-block XOR teaching. -/

namespace Reg.D5.S3.Observer.Separation.XorSampleTeaching

open _root_.D5.S3.Observer.Separation.XorSampleTeaching
open _root_.D5.S3.Observer.Separation.FixedBlockTeaching (Teaches)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u

private abbrev Side := ULift.{u} Bool

private def label (x : Side.{u}) : Bool := x.down

private theorem label_surj : Function.Surjective label.{u} :=
  fun q => ⟨⟨q⟩, rfl⟩

private theorem side_card : Fintype.card Side.{u} = 2 :=
  (Fintype.card_congr Equiv.ulift).trans Fintype.card_bool

private theorem all_teach {X Y : Type u} [Fintype X] [Fintype Y]
    (a : X → Bool) (b : Y → Bool) :
    Teaches (fun _ => True) (target a b)
      ((Finset.univ : Finset (X × Y)).map (wordEquiv X Y).toEmbedding) := by
  intro G _ hG
  apply Subtype.ext
  funext w
  obtain ⟨p, rfl⟩ := (wordEquiv X Y).surjective w
  exact hG _ (Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩)

namespace Criterion

set_option linter.checkUnivs false in
private abbrev Params := Σ _X : Type u, Type u

private abbrev Samples (P : Params.{u}) := Finset (P.1 × P.2)

private abbrev sig := signature Params.{u} Samples Samples

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ S => S) (fun e => nomatch e)

private def erased : Realization sig.{u} :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R :=
    ∀ {X Y : Type u} (a : X → Bool) (b : Y → Bool) (S : Finset (X × Y)),
      Function.Surjective a → Function.Surjective b →
        (Teaches (fun _ => True) (target a b) (S.map (wordEquiv X Y).toEmbedding) ↔
          (sampleGraph (R.readout () ⟨X, Y⟩ S)).Connected ∧ ∀ c, Witness a b S c)

private theorem bad : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have hh := (h label.{u} label.{u} Finset.univ label_surj label_surj).mp
    (all_teach label.{u} label.{u})
  have hc : (sampleGraph (∅ : Finset (Side.{u} × Side.{u}))).Connected := hh.1
  have edgeBound := hc.card_vert_le_card_edgeSet_add_one
  have hn : IsEmpty ↑(sampleGraph (∅ : Finset (Side.{u} × Side.{u}))).edgeSet := by
    constructor
    rintro ⟨q, hq⟩
    induction q using Sym2.inductionOn with
    | _ v w =>
        have h' := (SimpleGraph.mem_edgeSet _).mp hq
        cases v <;> cases w <;> simp [sampleGraph] at h'
  let _ := hn
  have zero : Nat.card ↑(sampleGraph (∅ : Finset (Side.{u} × Side.{u}))).edgeSet = 0 := by
    let _ := Fintype.ofFinite ↑(sampleGraph (∅ : Finset (Side.{u} × Side.{u}))).edgeSet
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero
  rw [zero, Nat.card_sum] at edgeBound
  simp only [Nat.card_eq_fintype_card, side_card] at edgeBound
  omega

def source : Registration arena.{u} (type_of% @teaches_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@teaches_iff.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    let p : Side.{u} × Side.{u} := (⟨false⟩, ⟨false⟩)
    refine ⟨⟨Side.{u}, Side.{u}⟩, ∅, {p}, ?_⟩
    change (∅ : Finset (Side.{u} × Side.{u})) ≠ {p}
    intro e
    exact Finset.notMem_empty p (e.symm ▸ Finset.mem_singleton_self p)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@teaches_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``teaches_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ S => S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.XorSampleTeaching
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Criterion

namespace Budget

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig := realize sig (fun _ _ k => k) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {X Y : Type u} [Fintype X] [Fintype Y] (a : X → Bool) (b : Y → Bool),
      Function.Surjective a → Function.Surjective b → ∀ k : ℕ,
        (∃ S : Finset (X × Y), S.card ≤ k ∧
          Teaches (fun _ => True) (target a b) (S.map (wordEquiv X Y).toEmbedding)) ↔
          max 4 (Fintype.card X + Fintype.card Y - 1) ≤ R.readout () () k

private theorem bad : ¬ arena.{u}.Law erased := by
  intro h
  have hh := (h label.{u} label.{u} label_surj label_surj 4).mp
    ⟨Finset.univ, by simp [Fintype.card_prod], all_teach label.{u} label.{u}⟩
  change max 4 (Fintype.card Side.{u} + Fintype.card Side.{u} - 1) ≤ 0 at hh
  exact (by decide : ¬ (4 : ℕ) ≤ 0) ((le_max_left 4 _).trans hh)

def source : Registration arena.{u} (type_of% @teaching_budget_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@teaching_budget_iff.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@teaching_budget_iff.{u}) (Realization sig) Unit Unit where
  unitName := .str ``teaching_budget_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.XorSampleTeaching
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Budget

end

end Reg.D5.S3.Observer.Separation.XorSampleTeaching
