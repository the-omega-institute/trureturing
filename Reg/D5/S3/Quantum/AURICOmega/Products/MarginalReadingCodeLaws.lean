import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
import Reg.Support.DependentFamily

/-! Source-bound audits of the flip values, fairness, rank and rigidity of code laws.

The audited observations are: the right side `if ∀ S ∈ K, Even |S ∩ A| then 1 else 0` of the
flip value of a code law, as a function of the flipped set; the cover condition
`∀ a, ∃ S ∈ K, a ∈ S`, as a function of the family; the sum `∑ S ∈ K, 4 ^ |S|`, as a function
of the family; the weight `c T` on the right of the period identity `c (S ∆ T) = c T`, as a
function of the set `T`; and the condition that the weights are the code law of a family that
contains the empty set and is closed under symmetric difference, as a function of the weights.
Each rejected law replaces the observation by a constant and fails on zero or one cell. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws

open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open _root_.D5.S3.Quantum.AURICOmega.Products.MarginalReading
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped symmDiff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false
noncomputable section

/-- The family of both sets of one cell is closed under symmetric difference. -/
private theorem closed_one :
    ∀ S ∈ ({∅, {0}} : Finset (Finset (Fin 1))), ∀ T ∈ ({∅, {0}} : Finset (Finset (Fin 1))),
      S ∆ T ∈ ({∅, {0}} : Finset (Finset (Fin 1))) := by
  decide

/-! The flip value of a code law, as a function of the flipped set. -/
namespace FlipCode

/-- The number of cells and the family. -/
abbrev Params := Σ N : ℕ, Finset (Finset (Fin N))

abbrev signature : Signature where
  Params := Params
  State p := Finset (Fin p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p A => if ∀ S ∈ p.2, Even (S ∩ A).card then 1 else 0)
    (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {K : Finset (Finset (Fin N))}, ∅ ∈ K → (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) →
    ∀ A : Finset (Fin N), mixture (codeLaw K) 1 (signFlip A) = r.readout () ⟨N, K⟩ A

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := h (N := 1) (K := {∅, {0}}) (by decide) closed_one ∅
  rw [mixture_one_flip_codeLaw (by decide) closed_one] at h0
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, {∅, {0}}⟩, ∅, {0}, fun h => ?_⟩
  have h' : (if ∀ S ∈ ({∅, {0}} : Finset (Finset (Fin 1))), Even (S ∩ ∅).card then (1 : ℝ)
      else 0) = if ∀ S ∈ ({∅, {0}} : Finset (Finset (Fin 1))), Even (S ∩ {0}).card then 1
      else 0 := h
  split_ifs at h' with h1 h2
  · exact absurd h2 (by decide)
  · norm_num at h'
  · exact h1 (by decide)
  · exact h1 (by decide)

def source_registration : Registration arena (type_of% @mixture_one_flip_codeLaw) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mixture_one_flip_codeLaw, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FlipCode

def mixture_one_flip_codeLaw_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mixture_one_flip_codeLaw) (Realization FlipCode.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.mixture_one_flip_codeLaw_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.FlipCode.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FlipCode.arena⟩
  objectArena := .source ⟨FlipCode.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FlipCode.arena ⟨FlipCode.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FlipCode.signature (fun _ p A => if ∀ S ∈ p.2, Even (S ∩ A).card then 1 else 0)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The cover condition, as a function of the family. -/
namespace FairCode

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Finset (Fin N))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ K => ∀ a, ∃ S ∈ K, a ∈ S) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {K : Finset (Finset (Fin N))}, (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) →
    (IsFairLaw (codeLaw K) ↔ r.readout () N K)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hc := (h (N := 1) (K := ∅) (by simp)).2 trivial
  have h0 := hc.sum_mem 0
  simp [codeLaw] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, {∅, {0}}, ∅, fun h => ?_⟩
  have h' : (∀ a : Fin 1, ∃ S ∈ ({∅, {0}} : Finset (Finset (Fin 1))), a ∈ S) =
      ∀ a : Fin 1, ∃ S ∈ (∅ : Finset (Finset (Fin 1))), a ∈ S := h
  have h0 := cast h' (by decide) 0
  simp at h0

def source_registration : Registration arena (type_of% @isFairLaw_codeLaw_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isFairLaw_codeLaw_iff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FairCode

def isFairLaw_codeLaw_iff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@isFairLaw_codeLaw_iff) (Realization FairCode.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.isFairLaw_codeLaw_iff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.FairCode.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FairCode.arena⟩
  objectArena := .source ⟨FairCode.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FairCode.arena ⟨FairCode.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FairCode.signature (fun _ _ K => ∀ a, ∃ S ∈ K, a ∈ S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The sum `∑ S ∈ K, 4 ^ |S|`, as a function of the family. -/
namespace RankCode

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Finset (Fin N))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ K => ∑ S ∈ K, 4 ^ S.card) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (K : Finset (Finset (Fin N))),
    ∑ S with 0 < codeLaw K S, 4 ^ S.card = r.readout () N K

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 := (rank_codeLaw (N := 0) {∅}).symm.trans (h {∅})
  change _ = 0 at h0
  simp at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, {∅}, ∅, fun h => ?_⟩
  have h' : ∑ S ∈ ({∅} : Finset (Finset (Fin 0))), 4 ^ S.card =
      ∑ S ∈ (∅ : Finset (Finset (Fin 0))), 4 ^ S.card := h
  simp at h'

def source_registration : Registration arena (type_of% @rank_codeLaw) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_codeLaw, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end RankCode

def rank_codeLaw_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rank_codeLaw) (Realization RankCode.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.rank_codeLaw_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.RankCode.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨RankCode.arena⟩
  objectArena := .source ⟨RankCode.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source RankCode.arena ⟨RankCode.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RankCode.signature (fun _ _ K => ∑ S ∈ K, 4 ^ S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The weight `c T` in the period identity, as a function of the set `T`. -/
namespace PeriodCode

/-- The number of cells and the weights. -/
abbrev Params := Σ N : ℕ, (Finset (Fin N) → ℝ)

abbrev signature : Signature where
  Params := Params
  State p := Finset (Fin p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p T => p.2 T) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
    ∀ {S : Finset (Fin N)}, c S = c ∅ → ∀ T : Finset (Fin N), c (S ∆ T) = r.readout () ⟨N, c⟩ T

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hf : ∀ A, 0 ≤ mixture (fun _ : Finset (Fin 0) => (1 : ℝ)) 1 (signFlip A) := by
    intro A
    rw [mixture_one_flip, Fintype.sum_subsingleton _ ∅]
    simp
  have h0 := h hf (S := ∅) rfl ∅
  norm_num [constant, realize] at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, fun S => if S = ∅ then 1 else 0⟩, ∅, {0}, ?_⟩
  change (if (∅ : Finset (Fin 1)) = ∅ then (1 : ℝ) else 0) ≠ if ({0} : Finset (Fin 1)) = ∅ then 1 else 0
  simp

def source_registration : Registration arena (type_of% @apply_symmDiff_of_eq_empty) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@apply_symmDiff_of_eq_empty, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end PeriodCode

def apply_symmDiff_of_eq_empty_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@apply_symmDiff_of_eq_empty) (Realization PeriodCode.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.apply_symmDiff_of_eq_empty_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.PeriodCode.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨PeriodCode.arena⟩
  objectArena := .source ⟨PeriodCode.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source PeriodCode.arena ⟨PeriodCode.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize PeriodCode.signature (fun _ p T => p.2 T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The condition of being a code law, as a function of the weights. -/
namespace FlatCode

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Fin N) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ N c => ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧
    (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧ c = codeLaw K) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ S, 0 ≤ c S) → ∑ S, c S = 1 →
    (∀ A, 0 ≤ mixture c 1 (signFlip A)) → ((∀ S, 0 < c S → c S = c ∅) ↔ r.readout () N c)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hne : ({0} : Finset (Fin 1)) ≠ ∅ := by decide
  have hc0 : ∀ S : Finset (Fin 1), 0 ≤ (if S = ∅ then (3 / 4 : ℝ) else 1 / 4) := by
    intro S
    split_ifs <;> norm_num
  have htot : ∑ S : Finset (Fin 1), (if S = ∅ then (3 / 4 : ℝ) else 1 / 4) = 1 := by
    rw [huniv]
    simp [hne]
    norm_num
  have hf : ∀ A, 0 ≤ mixture (fun S : Finset (Fin 1) => if S = ∅ then (3 / 4 : ℝ) else 1 / 4) 1
      (signFlip A) := by
    intro A
    have hA : A ∈ ({∅, {0}} : Finset (Finset (Fin 1))) := huniv ▸ Finset.mem_univ A
    rw [mixture_one_flip, huniv]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl <;> simp [hne] <;> norm_num
  have hflat := (h hc0 htot hf).2 trivial {0} (by simp [hne])
  simp [hne] at hflat
  norm_num at hflat

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ => 1, fun _ => 0, fun h => ?_⟩
  have h' : (∃ K : Finset (Finset (Fin 0)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      (fun _ => (1 : ℝ)) = codeLaw K) = ∃ K : Finset (Finset (Fin 0)), ∅ ∈ K ∧
      (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧ (fun _ => (0 : ℝ)) = codeLaw K := h
  have h1 : ∃ K : Finset (Finset (Fin 0)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      (fun _ => (1 : ℝ)) = codeLaw K := by
    refine ⟨{∅}, by decide, by decide, funext fun S => ?_⟩
    rw [Subsingleton.elim S ∅]
    simp [codeLaw]
  obtain ⟨K, hK0, -, hK⟩ := cast h' h1
  have h0 := congrFun hK ∅
  have hpos : (0 : ℝ) < K.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, hK0⟩)
  simp only [codeLaw, hK0, ↓reduceIte] at h0
  rw [eq_div_iff hpos.ne', zero_mul] at h0
  exact zero_ne_one h0

def source_registration : Registration arena (type_of% @eq_empty_of_pos_iff_exists_codeLaw) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eq_empty_of_pos_iff_exists_codeLaw, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end FlatCode

def eq_empty_of_pos_iff_exists_codeLaw_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@eq_empty_of_pos_iff_exists_codeLaw) (Realization FlatCode.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.eq_empty_of_pos_iff_exists_codeLaw_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.FlatCode.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨FlatCode.arena⟩
  objectArena := .source ⟨FlatCode.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source FlatCode.arena ⟨FlatCode.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize FlatCode.signature (fun _ N c => ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧
    (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧ c = codeLaw K) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
