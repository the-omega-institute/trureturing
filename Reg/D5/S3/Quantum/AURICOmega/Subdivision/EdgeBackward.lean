import D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Ring.InjSurj

/-! Source-realized audits of the backward reading on an edge. The first registration reads the
equation `(edgeBack lam)^[n] t = 1` of the hypothesis of the hitting criterion; the rejected
target `0` fails for the constant `1`, since the slope `0` is not a vertex. The other three read
the comparison `0 < lam` of the hypothesis; the rejected reading that is always true fails for
the constant `0`, whose vertex `0` is fixed by the backward step. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev Q := ULift.{u} ℚ
private instance : IsStrictOrderedRing Q.{u} := Function.Injective.isStrictOrderedRing (R := ℚ)
  ULift.down rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

/-- Parameters: a field with a linear order. The state is a slope or a constant. -/
private abbrev signFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature ((F : Type u) × (_ : Field F) × LinearOrder F)
    (fun p => p.1) (fun _ => Bool)

/-- For the constant `0` the slope `0` is a vertex: it is the left child of `1`. -/
private theorem vertex_zero : EdgeVertex (0 : Q.{u}) 0 := by
  have := EdgeVertex.left (lam := (0 : Q.{u})) EdgeVertex.root
  simpa using this

/-- For the constant `0` the backward step fixes `0`. -/
private theorem edgeBack_zero : edgeBack (0 : Q.{u}) 0 = 0 := by
  simp [edgeBack]

/-! ### `edgeVertex_of_iterate_edgeBack`: the target value of the iterate -/

namespace Hit
def actual : Realization signFamily.{u} :=
  realize signFamily (fun _ p s => letI := p.2.1; letI := p.2.2; decide (s = 1))
    (fun e => nomatch e)

private def rejected : Realization signFamily.{u} :=
  realize signFamily (fun _ p s => letI := p.2.1; letI := p.2.2; decide (s = 0))
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signFamily.{u}
  Law r := ∀ {F : Type u} [field : Field F] [order : LinearOrder F] [IsStrictOrderedRing F]
    {lam t : F} {n : ℕ}, r.readout () ⟨F, field, order⟩ ((edgeBack lam)^[n] t) = true →
      EdgeVertex lam t

/-- With target `0`, the constant `1`, the slope `0` and `n = 0` satisfy the premise, while `0`
is not a vertex. -/
private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hv := h (F := Q.{u}) (lam := 1) (t := 0) (n := 0) (by simp [rejected, realize])
  exact lt_irrefl _ (pos_of_edgeVertex one_pos hv)

private theorem dependence : ObservationalDependence signFamily.{u} actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, inferInstance⟩, 1, 0, ?_⟩
  change decide ((1 : Q.{u}) = 1) ≠ decide ((0 : Q.{u}) = 1)
  simp

def source : Registration arena.{u} (type_of% @edgeVertex_of_iterate_edgeBack.{u}) where
  actual := actual
  bridge := by simp only [actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq] using
    @edgeVertex_of_iterate_edgeBack.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeVertex_of_iterate_edgeBack.{u}) (Realization signFamily.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward.edgeVertex_of_iterate_edgeBack.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward.Hit.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signFamily.{u}
    (fun _ p s => letI := p.2.1; letI := p.2.2; decide (s = 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Hit

/-! ### The comparison `0 < lam` of the hypothesis

The observation `decide (0 < lam)` is the frozen observation `Positive.actual` of the edge
subdivision registration, read here at the constant instead of the slope. -/

private def posRejected : Realization signFamily.{u} :=
  realize signFamily (fun _ _ _ => true) (fun e => nomatch e)

private theorem posDependence :
    ObservationalDependence signFamily.{u} EdgeSubdivision.Positive.actual.{u} := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, inferInstance⟩, 1, 0, ?_⟩
  change decide ((0 : Q.{u}) < 1) ≠ decide ((0 : Q.{u}) < 0)
  simp

namespace Iff

private abbrev arena : Arena where
  signature := signFamily.{u}
  Law r := ∀ {F : Type u} [field : Field F] [order : LinearOrder F] [IsStrictOrderedRing F]
    {lam : F}, r.readout () ⟨F, field, order⟩ lam = true →
      ∀ t : F, EdgeVertex lam t ↔ ∃ n : ℕ, (edgeBack lam)^[n] t = 1

/-- For the constant `0` the slope `0` is a vertex and its backward reading stays at `0`. -/
private theorem rejected_law : ¬ arena.{u}.Law posRejected.{u} := by
  intro h
  obtain ⟨n, hn⟩ := (h (F := Q.{u}) (lam := 0) rfl 0).1 vertex_zero
  rw [Function.iterate_fixed edgeBack_zero] at hn
  exact zero_ne_one hn

def source : Registration arena.{u} (type_of% @edgeVertex_iff_exists_iterate.{u}) where
  actual := EdgeSubdivision.Positive.actual
  bridge := by simp only [EdgeSubdivision.Positive.actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, EdgeSubdivision.Positive.actual, realize,
      decide_eq_true_eq] using @edgeVertex_iff_exists_iterate.{u}, posRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    EdgeSubdivision.Positive.actual posRejected rejected_law
  dependence := posDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeVertex_iff_exists_iterate.{u}) (Realization signFamily.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward.edgeVertex_iff_exists_iterate.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward.Iff.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signFamily.{u}
    (fun _ p t => letI := p.2.1; letI := p.2.2; decide (0 < t)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Iff

namespace Invariant

private abbrev arena : Arena where
  signature := signFamily.{u}
  Law r := ∀ {F : Type u} [field : Field F] [order : LinearOrder F] [IsStrictOrderedRing F]
    {lam : F}, r.readout () ⟨F, field, order⟩ lam = true → ∀ {S : Set F},
      (∀ t ∈ S, edgeBack lam t ∈ S) → (1 : F) ∉ S → ∀ {t : F}, t ∈ S → ¬ EdgeVertex lam t

/-- For the constant `0` the set `{0}` is closed under the backward step, misses `1` and
contains the vertex `0`. -/
private theorem rejected_law : ¬ arena.{u}.Law posRejected.{u} := by
  intro h
  refine h (F := Q.{u}) (lam := 0) rfl (S := {0}) ?_ (by simp) rfl vertex_zero
  intro t ht
  rw [Set.mem_singleton_iff] at ht ⊢
  rw [ht, edgeBack_zero]

def source : Registration arena.{u} (type_of% @not_edgeVertex_of_invariant.{u}) where
  actual := EdgeSubdivision.Positive.actual
  bridge := by simp only [EdgeSubdivision.Positive.actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, EdgeSubdivision.Positive.actual, realize,
      decide_eq_true_eq] using @not_edgeVertex_of_invariant.{u}, posRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    EdgeSubdivision.Positive.actual posRejected rejected_law
  dependence := posDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@not_edgeVertex_of_invariant.{u}) (Realization signFamily.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward.not_edgeVertex_of_invariant.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward.Invariant.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signFamily.{u}
    (fun _ p t => letI := p.2.1; letI := p.2.2; decide (0 < t)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Invariant

namespace Cycle

private abbrev arena : Arena where
  signature := signFamily.{u}
  Law r := ∀ {F : Type u} [field : Field F] [order : LinearOrder F] [IsStrictOrderedRing F]
    {lam : F}, r.readout () ⟨F, field, order⟩ lam = true → ∀ (m : ℕ),
      lam ^ m * (1 + lam ^ 2) = 1 → ∀ {t : F},
      (t = 2 ∨ t = lam ∨ ∃ k ≤ m + 1, t * (1 - lam) = lam ^ k * (1 + lam) - lam) →
      ¬ EdgeVertex lam t

/-- For the constant `0` and `m = 0` the relation `0 ^ 0 * (1 + 0 ^ 2) = 1` holds and the
orbit point `t = lam = 0` is a vertex. -/
private theorem rejected_law : ¬ arena.{u}.Law posRejected.{u} := by
  intro h
  exact h (F := Q.{u}) (lam := 0) rfl 0 (by simp) (t := 0) (Or.inr (Or.inl rfl)) vertex_zero

def source : Registration arena.{u} (type_of% @not_edgeVertex_of_cycle.{u}) where
  actual := EdgeSubdivision.Positive.actual
  bridge := by simp only [EdgeSubdivision.Positive.actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, EdgeSubdivision.Positive.actual, realize,
      decide_eq_true_eq] using @not_edgeVertex_of_cycle.{u}, posRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    EdgeSubdivision.Positive.actual posRejected rejected_law
  dependence := posDependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@not_edgeVertex_of_cycle.{u}) (Realization signFamily.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward.not_edgeVertex_of_cycle.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward.Cycle.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signFamily.{u}
    (fun _ p t => letI := p.2.1; letI := p.2.2; decide (0 < t)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Cycle

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
