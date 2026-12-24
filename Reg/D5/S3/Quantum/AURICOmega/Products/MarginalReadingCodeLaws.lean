import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
import Reg.Support.DependentFamily

/-! Source-bound audits of the signs of linear codes and of the flip values, fairness, rank and
rigidity of code laws.

The audited observations are: the product `(-1) ^ |S ∩ A| * (-1) ^ |T ∩ A|` and the right side
`if ∀ S ∈ K, Even |S ∩ A| then |K| else 0` of the signed sum over a linear code, both as a
function of the set `A`; the right side `if ∀ S ∈ K, Even |S ∩ A| then 1 else 0` of the
flip value of a code law, as a function of the flipped set; the code law that is tested for
fairness, as a function of the family; the sum `∑ S ∈ K, 4 ^ |S|`, as a function of the family;
the weight `c T` on the right of the period identity `c (S ∆ T) = c T`, as a function of the set
`T`; and the weight `c ∅` in the flatness condition `∀ S, 0 < c S → c S = c ∅`, as a function of
the weights.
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

/-! The product of the signs of two sets, as a function of the set they are met with. -/
namespace SignProduct

abbrev signature : Signature where
  Params := Σ N : ℕ, Σ _ : Finset (Fin N), Finset (Fin N)
  State p := Finset (Fin p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p A => (-1) ^ (p.2.1 ∩ A).card * (-1) ^ (p.2.2 ∩ A).card) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} (S T A : Finset (Fin N)),
    (-1 : ℝ) ^ ((S ∆ T) ∩ A).card = r.readout () ⟨N, S, T⟩ A

theorem rejected : ¬ arena.Law constant := by
  intro h
  exact pow_ne_zero _ (by norm_num) (h (N := 0) ∅ ∅ ∅)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, {0}, ∅⟩, ∅, {0}, ?_⟩
  change (-1 : ℝ) ^ (({0} : Finset (Fin 1)) ∩ ∅).card * (-1) ^ ((∅ : Finset (Fin 1)) ∩ ∅).card ≠
    (-1) ^ (({0} : Finset (Fin 1)) ∩ {0}).card * (-1) ^ ((∅ : Finset (Fin 1)) ∩ {0}).card
  norm_num

def source_registration : Registration arena (type_of% @neg_one_pow_symmDiff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@neg_one_pow_symmDiff, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SignProduct

def neg_one_pow_symmDiff_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@neg_one_pow_symmDiff) (Realization SignProduct.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.neg_one_pow_symmDiff_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.SignProduct.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨SignProduct.arena⟩
  objectArena := .source ⟨SignProduct.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source SignProduct.arena ⟨SignProduct.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SignProduct.signature (fun _ p A => (-1) ^ (p.2.1 ∩ A).card * (-1) ^ (p.2.2 ∩ A).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! The signed sum over a family, as a function of the set the members are met with. -/
namespace SignSum

abbrev signature : Signature where
  Params := Σ N : ℕ, Finset (Finset (Fin N))
  State p := Finset (Fin p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p A => if ∀ S ∈ p.2, Even (S ∩ A).card then (p.2.card : ℝ) else 0) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {K : Finset (Finset (Fin N))}, (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) →
    ∀ A : Finset (Fin N), ∑ S ∈ K, (-1 : ℝ) ^ (S ∩ A).card = r.readout () ⟨N, K⟩ A

theorem rejected : ¬ arena.Law constant := by
  intro h
  have h0 : ∑ S ∈ ({∅, {0}} : Finset (Finset (Fin 1))), (-1 : ℝ) ^ (S ∩ ∅).card = 0 := h closed_one ∅
  simp at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, {{0}}⟩, ∅, {0}, ?_⟩
  change (if ∀ S ∈ ({{0}} : Finset (Finset (Fin 1))), Even (S ∩ ∅).card then
      ((({{0}} : Finset (Finset (Fin 1))).card : ℕ) : ℝ) else 0) ≠
    if ∀ S ∈ ({{0}} : Finset (Finset (Fin 1))), Even (S ∩ {0}).card then
      ((({{0}} : Finset (Finset (Fin 1))).card : ℕ) : ℝ) else 0
  rw [ite_eq_left (by decide), ite_eq_right (by decide)]
  norm_num

def source_registration : Registration arena (type_of% @sum_sign) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sum_sign, constant, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constant, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected⟩
    · intro e
      exact nomatch e
  dependence := dependence

end SignSum

def sum_sign_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sum_sign) (Realization SignSum.signature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.sum_sign_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws.SignSum.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨SignSum.arena⟩
  objectArena := .source ⟨SignSum.arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source SignSum.arena ⟨SignSum.source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SignSum.signature (fun _ p A => if ∀ S ∈ p.2, Even (S ∩ A).card then (p.2.card : ℝ) else 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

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

/-! The code law that is tested for fairness, as a function of the family. -/
namespace FairCode

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Finset (Fin N))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ N := Finset (Fin N) → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ K => codeLaw K) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {K : Finset (Finset (Fin N))}, (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) →
    (IsFairLaw (r.readout () N K) ↔ ∀ a, ∃ S ∈ K, a ∈ S)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hc : IsFairLaw (fun _ : Finset (Fin 1) => (0 : ℝ)) :=
    (h closed_one).2 (by decide)
  have h0 := hc.sum_mem 0
  simp at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, {∅}, ∅, fun h => ?_⟩
  have h0 := congrFun h ∅
  change codeLaw ({∅} : Finset (Finset (Fin 0))) ∅ = codeLaw (∅ : Finset (Finset (Fin 0))) ∅ at h0
  simp [codeLaw] at h0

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
  readout := some (realize FairCode.signature (fun _ _ K => codeLaw K) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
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

/-! The weight of the empty set in the flatness condition, as a function of the weights. -/
namespace FlatCode

abbrev signature : Signature where
  Params := ℕ
  State N := Finset (Fin N) → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ c => c ∅) (fun e => nomatch e)

def constant : Realization signature :=
  realize signature (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {c : Finset (Fin N) → ℝ}, (∀ S, 0 ≤ c S) → ∑ S, c S = 1 →
    (∀ A, 0 ≤ mixture c 1 (signFlip A)) →
      ((∀ S, 0 < c S → c S = r.readout () N c) ↔ ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧
        (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧ c = codeLaw K)

theorem rejected : ¬ arena.Law constant := by
  intro h
  have hc : (fun _ : Finset (Fin 0) => (1 : ℝ)) = codeLaw {∅} := by
    funext S
    rw [Subsingleton.elim S ∅]
    simp [codeLaw]
  have hf : ∀ A, 0 ≤ mixture (fun _ : Finset (Fin 0) => (1 : ℝ)) 1 (signFlip A) := by
    intro A
    rw [mixture_one_flip, Fintype.sum_subsingleton _ ∅]
    simp
  have h0 : (1 : ℝ) = -1 := (h (fun _ => zero_le_one) (by rw [Fintype.sum_subsingleton _ ∅]) hf).2
    ⟨{∅}, by decide, by decide, hc⟩ ∅ one_pos
  norm_num at h0

theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨0, fun _ => 1, fun _ => 0, ?_⟩
  change (1 : ℝ) ≠ 0
  norm_num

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
  readout := some (realize FlatCode.signature (fun _ _ c => c ∅) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
