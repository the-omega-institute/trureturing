import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.MeeussenHermite.IdealCount

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.MeeussenHermite
open Finset
noncomputable section

theorem zero_axes_count (m : ℕ) :
    idealCount 0 m = (0 : ℕ).choose m := by
  have hs : skeletons (α := Fin 0) m = {∅} := by
    ext K
    rw [mem_skeletons, Finset.mem_singleton]
    constructor
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hcard := (h.1.1 x hx).1
      have hx0 : x = 0 := Multiset.eq_zero_of_forall_notMem fun i => Fin.elim0 i
      simp [hx0] at hcard
    · rintro rfl
      simp [IsSkeleton, IsExtraIdeal, skeleton]
  rw [idealCount_sum, hs, Finset.sum_singleton, Finset.sdiff_empty, card_quadratics]
  simp

namespace card_quadraticsAudit

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := ∀ r : ℕ, R.readout () () r = (r + 1).choose 2

def actual : Realization signature :=
  realize signature (fun _ _ r => (quadratics (α := Fin r)).card) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₁ := h 1
  norm_num [rejected, realize] at h₁

def familyRegistration : Registration arena (type_of% (@card_quadratics)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨card_quadratics, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (quadratics (α := Fin 0)).card ≠ (quadratics (α := Fin 1)).card
    norm_num [card_quadratics]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@card_quadratics) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.card_quadratics.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount.card_quadraticsAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => (quadratics (α := Fin r)).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.IdealCount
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

end card_quadraticsAudit

namespace idealCount_sumAudit

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := ∀ r m : ℕ, R.readout () r m =
    ∑ K ∈ skeletons (α := Fin r) m, ((quadratics \ K).card).choose (m - K.card)

def actual : Realization signature :=
  realize signature (fun _ r m => idealCount r m) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₀ := (idealCount_sum 0 0).trans (h 0 0).symm
  change idealCount 0 0 = 0 at h₀
  simp [zero_axes_count] at h₀

def familyRegistration : Registration arena (type_of% (@idealCount_sum)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨idealCount_sum, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨0, 0, 1, ?_⟩
    change idealCount 0 0 ≠ idealCount 0 1
    simp [zero_axes_count]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@idealCount_sum) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.idealCount_sum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount.idealCount_sumAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r m => idealCount r m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.IdealCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end idealCount_sumAudit

universe u

private def triple : Multiset (ULift.{u} Unit) :=
  ULift.up () ::ₘ ULift.up () ::ₘ ULift.up () ::ₘ 0

private def pair : Multiset (ULift.{u} Unit) :=
  ULift.up () ::ₘ ULift.up () ::ₘ 0

private theorem card_pair : pair.{u}.card = 2 := rfl
private theorem card_triple : triple.{u}.card = 3 := rfl

private theorem empty_skeleton {α : Type u} [DecidableEq α] :
    IsSkeleton (∅ : Finset (Multiset α)) := by
  simp [IsSkeleton, IsExtraIdeal, skeleton]

namespace mem_skeletonAudit

abbrev signature : Signature where
  Params := Σ α : Type u, DecidableEq α
  State p := Finset (Multiset p.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset (Multiset p.1)
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {α : Type u} [inst : DecidableEq α] {I : Finset (Multiset α)} {x : Multiset α},
      x ∈ R.readout () ⟨α, inst⟩ I ↔ x ∈ I ∧ ∃ y ∈ I, 3 ≤ y.card ∧ x ≤ y

def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ p I => @skeleton p.1 p.2 I) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ p _ => {0}) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h₀ := @h (ULift.{u} Unit) inferInstance ∅ 0
  have hz := h₀.mp (by change (0 : Multiset (ULift.{u} Unit)) ∈ {0}; simp)
  simp at hz

def familyRegistration : Registration arena.{u} (type_of% (@mem_skeleton.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_skeleton, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} Unit, inferInstance⟩, ∅, {triple}, ?_⟩
    change skeleton ∅ ≠ skeleton {triple.{u}}
    have h₃ : triple.{u} ∈ skeleton {triple.{u}} :=
      mem_skeleton.mpr ⟨by simp, triple, by simp, by simp [card_triple], le_rfl⟩
    intro he
    rw [← he] at h₃
    simpa [skeleton] using h₃

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mem_skeleton.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.mem_skeleton.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount.mem_skeletonAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p I => @skeleton p.1 p.2 I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.IdealCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end mem_skeletonAudit

namespace mem_quadraticsAudit

abbrev signature : Signature where
  Params := Type u
  State p := Multiset p
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {α : Type u} [DecidableEq α] [Fintype α] {x : Multiset α},
      x ∈ quadratics ↔ R.readout () α x = 2

def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ x => x.card) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => 2) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h₀ := @h (ULift.{u} Unit) inferInstance inferInstance 0
  have hz := mem_quadratics.mp (h₀.mpr rfl)
  simp at hz

def familyRegistration : Registration arena.{u} (type_of% (@mem_quadratics.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_quadratics, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, 0, pair, ?_⟩
    change (0 : Multiset (ULift.{u} Unit)).card ≠ pair.{u}.card
    simp [card_pair]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mem_quadratics.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.mem_quadratics.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount.mem_quadraticsAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ x => x.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.IdealCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end mem_quadraticsAudit

namespace nodeOrderIso_degreeAudit

abbrev signature : Signature where
  Params := Type u
  State p := Multiset p
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {α : Type u} [DecidableEq α] [Fintype α] (x : Multiset α),
      (∑ i, nodeOrderIso x i) = R.readout () α x

def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ x => x.card) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hₚ := h pair.{u}
  rw [nodeOrderIso_degree, card_pair] at hₚ
  exact (by decide : (2 : ℕ) ≠ 0) hₚ

def familyRegistration : Registration arena.{u} (type_of% (@nodeOrderIso_degree.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nodeOrderIso_degree, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, 0, pair, ?_⟩
    change (0 : Multiset (ULift.{u} Unit)).card ≠ pair.{u}.card
    simp [card_pair]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@nodeOrderIso_degree.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.nodeOrderIso_degree.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount.nodeOrderIso_degreeAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ x => x.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.IdealCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end nodeOrderIso_degreeAudit

namespace degree_boundAudit

abbrev signature : Signature where
  Params := Type u
  State p := Multiset p
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {α : Type u} [DecidableEq α] {I : Finset (Multiset α)}, IsExtraIdeal I →
      ∀ {x : Multiset α}, x ∈ I → R.readout () α x ≤ I.card + 1

def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ x => x.card) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => 3) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hI : IsExtraIdeal ({pair.{u}} : Finset (Multiset (ULift.{u} Unit))) := by
    intro x hx
    have he : x = pair.{u} := by simpa using hx
    subst x
    refine ⟨card_pair.ge, fun y hy hy₂ => ?_⟩
    have he := Multiset.eq_of_le_of_card_le hy (by simpa [card_pair] using hy₂)
    simpa using he
  have hₚ := h hI (x := pair.{u}) (Finset.mem_singleton_self _)
  change 3 ≤ ({pair.{u}} : Finset (Multiset (ULift.{u} Unit))).card + 1 at hₚ
  simp at hₚ

def familyRegistration : Registration arena.{u} (type_of% (@degree_bound.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@degree_bound, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, 0, pair, ?_⟩
    change (0 : Multiset (ULift.{u} Unit)).card ≠ pair.{u}.card
    simp [card_pair]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@degree_bound.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.degree_bound.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount.degree_boundAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ x => x.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.IdealCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end degree_boundAudit

namespace mem_skeletonsAudit

abbrev signature : Signature where
  Params := Type u
  State p := Finset (Multiset p)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {α : Type u} [DecidableEq α] [Fintype α] (m : ℕ) (K : Finset (Multiset α)),
      K ∈ skeletons m ↔ IsSkeleton K ∧ R.readout () α K ≤ m

def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ K => K.card) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have he : (∅ : Finset (Multiset (ULift.{u} Unit))) ∈ skeletons 0 :=
    (mem_skeletons 0 _).mpr ⟨empty_skeleton, by simp⟩
  have h₀ := (h 0 _).mp he
  exact (by decide : ¬ (1 : ℕ) ≤ 0) h₀.2

def familyRegistration : Registration arena.{u} (type_of% (@mem_skeletons.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_skeletons, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨ULift.{u} Unit, ∅, {pair}, ?_⟩
    change (∅ : Finset (Multiset (ULift.{u} Unit))).card ≠ ({pair} : Finset _).card
    simp

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mem_skeletons.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.mem_skeletons.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount.mem_skeletonsAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ K => K.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.IdealCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end mem_skeletonsAudit

namespace skeletonFiber_cardAudit

abbrev signature : Signature where
  Params := Σ α : Type u, Finset (Multiset α)
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {α : Type u} [DecidableEq α] [Fintype α] (m : ℕ) (K : Finset (Multiset α)),
      IsSkeleton K → K.card ≤ m →
      Nat.card {I : Finset (Multiset α) // IsExtraIdeal I ∧ I.card = m ∧ skeleton I = K} =
        ((quadratics \ K).card).choose (R.readout () ⟨α, K⟩ m)

def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ p m => m - p.2.card) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let K : Finset (Multiset (ULift.{u} Empty)) := ∅
  have hk : IsSkeleton K := empty_skeleton
  have hp : K.card ≤ 0 := by simp [K]
  have h₀ := (skeletonFiber_card 0 K hk hp).symm.trans (h 0 K hk hp)
  have hq : (quadratics (α := ULift.{u} Empty)).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have hc := mem_quadratics.mp hx
      have hx₀ : x = 0 := Multiset.eq_zero_of_forall_notMem fun i => nomatch i.down
      simp [hx₀] at hc)
  change ((quadratics \ K).card).choose (0 - K.card) =
    ((quadratics \ K).card).choose 1 at h₀
  simp [K, hq] at h₀

def familyRegistration : Registration arena.{u} (type_of% (@skeletonFiber_card.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@skeletonFiber_card, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} Unit, ∅⟩, 0, 1, ?_⟩
    change 0 - (∅ : Finset (Multiset (ULift.{u} Unit))).card ≠
      1 - (∅ : Finset (Multiset (ULift.{u} Unit))).card
    simp

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@skeletonFiber_card.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.skeletonFiber_card.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount.skeletonFiber_cardAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p m => m - p.2.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.IdealCount
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some (#["fn", "arg"])
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end skeletonFiber_cardAudit

namespace finite_idealCountAudit

abbrev signature : Signature where
  Params := ℕ
  State r := Finset (Fin r → ℕ)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ r := Finset (Fin r → ℕ)
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := ∀ r m : ℕ, Finite {I : Finset (Fin r → ℕ) // IsLabelledIdeal r m (R.readout () r I)}

def actual : Realization signature :=
  realize signature (fun _ _ I => I) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => {fun _ => 0, fun _ => 1}) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hf := h 1 0
  let B : Finset (Fin 1 → ℕ) := {fun _ => 0, fun _ => 1}
  have mem_B (x : Fin 1 → ℕ) : x ∈ B ↔ x 0 ≤ 1 := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> decide
    · intro h
      have hc : x 0 = 0 ∨ x 0 = 1 := by omega
      exact hc.imp (fun he => funext fun j => show x j = 0 by rwa [show j = 0 from Subsingleton.elim _ _])
        (fun he => funext fun j => show x j = 1 by rwa [show j = 0 from Subsingleton.elim _ _])
  have hB : IsLabelledIdeal 1 0 B := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y hyx hx
      exact (mem_B y).mpr ((hyx 0).trans ((mem_B x).mp hx))
    · intro x hx
      exact (mem_B x).mpr (by simpa [Fin.sum_univ_one] using hx)
    · apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hx
      have hb := (mem_B x).mp hm
      simp [Fin.sum_univ_one] at hd
      omega
  let f : ℕ → {I : Finset (Fin 1 → ℕ) // IsLabelledIdeal 1 0 (rejected.readout () 1 I)} :=
    fun n => ⟨{fun _ => n}, hB⟩
  have hn : Finite ℕ := Finite.of_injective f fun m n hmn => by
    have he : ({fun _ : Fin 1 => m} : Finset (Fin 1 → ℕ)) = {fun _ => n} := congrArg Subtype.val hmn
    exact congrFun (Finset.singleton_inj.mp he) 0
  exact not_finite ℕ

def familyRegistration : Registration arena (type_of% (@finite_idealCount)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨finite_idealCount, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let z : Fin 0 → ℕ := fun j => Fin.elim0 j
    refine ⟨0, ∅, {z}, ?_⟩
    change (∅ : Finset (Fin 0 → ℕ)) ≠ {z}
    simp

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@finite_idealCount) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.MeeussenHermite.finite_idealCount.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount.finite_idealCountAudit.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ I => I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.MeeussenHermite.IdealCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end finite_idealCountAudit

end

end Reg.D5.S3.Combinatorics.MeeussenHermite.IdealCount
