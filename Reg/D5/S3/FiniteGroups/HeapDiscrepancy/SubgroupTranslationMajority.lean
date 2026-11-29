import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.ULift

/-! Intervene on the actual disagreement counts and derivative rows used by majority correction. -/

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority

open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Finset

set_option autoImplicit false
set_option linter.checkUnivs false
noncomputable section

universe u v

private theorem singleSensitivity {arena : Arena} {actual rejected : Realization arena.signature}
    [Subsingleton arena.signature.Role] [IsEmpty arena.signature.Anchor]
    (h : ¬ arena.Law rejected) : Sensitivity arena actual := by
  constructor
  · intro role
    refine ⟨rejected, ?_, ?_, h⟩
    · intro other hne
      exact (hne (Subsingleton.elim _ _)).elim
    · funext anchor
      exact isEmptyElim anchor
  · intro anchor
    exact isEmptyElim anchor

namespace FiniteSample

private abbrev Params :=
  Σ X : Type u, Σ Y : Type v, Σ _ : DecidableEq Y, Finset X

private abbrev signature : Signature where
  Params := Params.{u, v}
  State P := P.1 → P.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ P f => @disagreementCount _ _ P.2.2.1 P.2.2.2 f) (fun x => nomatch x)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 0) (fun x => nomatch x)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {X : Type u} {Y : Type v} [dy : DecidableEq Y] {s : Finset X} {f : X → Y}
    (_ : R.readout () ⟨X, Y, dy, s⟩ f < majorityCutoff s.card), ∃! a, StrictMajority s f a

private abbrev Sample := ULift.{u} (Fin 3)
private abbrev Color := ULift.{v} Bool

private def split (x : Sample.{u}) : Color.{v} := ⟨x.down.val == 0⟩

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have hm := h (s := (univ : Finset Sample.{u})) (f := split) (by decide)
  obtain ⟨a, ha, _⟩ := hm
  rcases a with ⟨a⟩
  cases a <;> exact (by unfold StrictMajority; decide : ¬ StrictMajority univ split _) ha

def family : Registration arena.{u, v}
    (type_of% @existsUnique_strictMajority_of_disagreement.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@existsUnique_strictMajority_of_disagreement, rejected, rejected_law⟩
  sensitivity := singleSensitivity rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨⟨Sample.{u}, Color.{v}, inferInstance, univ⟩, (fun _ => ⟨false⟩), split, ?_⟩
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@existsUnique_strictMajority_of_disagreement.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority.FiniteSample.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority.FiniteSample.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ P f => @disagreementCount _ _ P.2.2.1 P.2.2.2 f) (fun x => nomatch x))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteSample


private abbrev C3 := ULift.{u} (Multiplicative (ZMod 3))
private abbrev C2 := ULift.{v} (Multiplicative (ZMod 2))
private instance : Fintype C3.{u} := Fintype.ofEquiv (ZMod 3) Equiv.ulift.symm
private instance : Fintype C2.{v} := Fintype.ofEquiv (ZMod 2) Equiv.ulift.symm
private abbrev top3 : Subgroup C3.{u} := ⊤
private instance : Fintype top3.{u} :=
  Fintype.ofEquiv C3.{u} (Subgroup.topEquiv : top3.{u} ≃* C3.{u}).toEquiv.symm
private def generator : top3.{u} := ⟨⟨Multiplicative.ofAdd 1⟩, Subgroup.mem_top _⟩
private def spike (x : C3.{u}) : C2.{v} :=
  if x = 1 then ⟨Multiplicative.ofAdd 1⟩ else 1


namespace RowBound

private abbrev Params :=
  Σ G : Type u, Σ H : Type v, Σ _ : Group G, Σ _ : Group H,
    Σ _ : Fintype G, Σ _ : DecidableEq H, G → H

private abbrev signature : Signature where
  Params := Params.{u, v}
  State P := P.1
  Output _ _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ ⟨_, _, _, _, _, _, p⟩ x => rowDisagreements p x) (fun x => nomatch x)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 1) (fun x => nomatch x)

private theorem actual_dependence : ObservationalDependence signature.{u, v} actual := by
  rintro ⟨⟩
  refine ⟨⟨C3.{u}, C2.{v}, inferInstance, inferInstance, inferInstance, inferInstance, spike⟩,
    1, generator.{u}, ?_⟩
  decide

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R :=
    ∀ {G : Type u} {H : Type v} [g : Group G] [t : Group H] [fg : Fintype G]
      [dh : DecidableEq H] (K : Subgroup G) [fk : Fintype K] (h : K) (p : G → H),
      Fintype.card K * R.readout () ⟨G, H, g, t, fg, dh, p⟩ h ≤ 2 * totalDisagreements p K

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  let p : C3.{u} → C2.{v} := fun _ => 1
  have z := h top3.{u} generator.{u} p
  change Fintype.card top3.{u} * 1 ≤ 2 * totalDisagreements p top3.{u} at z
  exact (by decide : ¬ Fintype.card top3.{u} * 1 ≤ 2 * totalDisagreements p top3.{u}) z

def family : Registration arena.{u, v} (type_of% @card_mul_rowDisagreements_le.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_mul_rowDisagreements_le, rejected, rejected_law⟩
  sensitivity := singleSensitivity rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_mul_rowDisagreements_le.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority.RowBound.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority.RowBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ⟨_, _, _, _, _, _, p⟩ x => rowDisagreements p x) (fun x => nomatch x))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority
    definition := none
    coordinates := #[0, 1, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RowBound

namespace Coherence

private abbrev Params :=
  Σ G : Type u, Σ H : Type v, Σ g : Group G, Σ _ : Group H, Σ _ : G → H, @Subgroup G g

private abbrev signature : Signature where
  Params := Params.{u, v}
  State P := ↥P.2.2.2.2.2
  Output _ P := P.1 → P.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ ⟨_, _, _, _, p, _⟩ h => leftDerivative p h) (fun x => nomatch x)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ ⟨_, _, _, _, p, _⟩ _ _ => p 1) (fun x => nomatch x)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R :=
    ∀ {G : Type u} {H : Type v} [g : Group G] [t : Group H] [Fintype G] [DecidableEq H]
      (p : G → H) (K : Subgroup G)
      (_ : ∀ h : K, ∃ a, StrictMajority univ (leftDerivative p h) a),
      ∃! φ : K →* H, ∀ h : K, StrictMajority univ (R.readout () ⟨G, H, g, t, p, K⟩ h) (φ h)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  let a : C2.{v} := ⟨Multiplicative.ofAdd 1⟩
  let p : C3.{u} → C2.{v} := fun _ => a
  have hm (h : top3.{u}) : ∃ b, StrictMajority univ (leftDerivative p h) b := by
    refine ⟨1, ?_⟩
    simp [StrictMajority, fiberCount, leftDerivative, p]
    have hp : 0 < Fintype.card C3.{u} := Fintype.card_pos
    omega
  obtain ⟨φ, hφ, _⟩ := h p top3.{u} hm
  have hi := hφ 1
  rw [map_one] at hi
  change StrictMajority univ p 1 at hi
  have hne : a ≠ 1 := by decide
  simp [StrictMajority, fiberCount, p, hne] at hi

def family : Registration arena.{u, v} (type_of% @existsUnique_majorityHom.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@existsUnique_majorityHom, rejected, rejected_law⟩
  sensitivity := singleSensitivity rejected_law
  dependence := by
    intro role
    cases role
    let p : C3.{u} → C3.{v} := fun x => ⟨x.down⟩
    refine ⟨⟨C3.{u}, C3.{v}, inferInstance, inferInstance, p, top3.{u}⟩,
      1, generator.{u}, ?_⟩
    intro h
    exact (by decide : leftDerivative p (1 : C3.{u}) 1 ≠
      leftDerivative p generator.{u} 1) (congrFun h 1)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@existsUnique_majorityHom.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority.Coherence.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority.Coherence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ⟨_, _, _, _, p, _⟩ h => leftDerivative p h) (fun x => nomatch x))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority
    definition := none
    coordinates := #[0, 1, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coherence

namespace Correction

private abbrev Params :=
  Σ G : Type u, Σ H : Type v, Σ g : Group G, Σ _ : Group H, Σ K : @Subgroup G g, G → H

private abbrev signature : Signature where
  Params := Params.{u, v}
  State P := ↥P.2.2.2.2.1
  Output _ P := P.1 → P.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ ⟨_, _, _, _, _, p⟩ h => leftDerivative p h) (fun x => nomatch x)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ ⟨_, _, _, _, _, p⟩ _ _ => p 1) (fun x => nomatch x)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R :=
    ∀ {G : Type u} {H : Type v} [g : Group G] [t : Group H] [Fintype G] [DecidableEq H]
      (K : Subgroup G) [Fintype K] (p : G → H)
      (_ : 2 * totalDisagreements p K < Fintype.card K * majorityCutoff (Fintype.card G)),
      ∃! φ : K →* H, (∀ h : K, StrictMajority univ (R.readout () ⟨G, H, g, t, K, p⟩ h)
        (φ h)) ∧ (Function.Injective p → Function.Injective φ)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  let a : C2.{v} := ⟨Multiplicative.ofAdd 1⟩
  let p : C3.{u} → C2.{v} := fun _ => a
  obtain ⟨φ, hφ, _⟩ := h top3.{u} p (by decide)
  have hi := hφ.1 1
  rw [map_one] at hi
  change StrictMajority univ p 1 at hi
  have hne : a ≠ 1 := by decide
  simp [StrictMajority, fiberCount, p, hne] at hi


def family : Registration arena.{u, v} (type_of% @majority_correction.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@majority_correction, rejected, rejected_law⟩
  sensitivity := singleSensitivity rejected_law
  dependence := by
    intro role
    cases role
    let p : C3.{u} → C3.{v} := fun x => ⟨x.down⟩
    refine ⟨⟨C3.{u}, C3.{v}, inferInstance, inferInstance, top3.{u}, p⟩,
      1, generator.{u}, ?_⟩
    intro h
    exact (by decide : leftDerivative p (1 : C3.{u}) 1 ≠
      leftDerivative p generator.{u} 1) (congrFun h 1)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@majority_correction.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority.Correction.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority.Correction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ⟨_, _, _, _, _, p⟩ h => leftDerivative p h) (fun x => nomatch x))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority
    definition := none
    coordinates := #[0, 1, 6, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Correction

end
end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SubgroupTranslationMajority
