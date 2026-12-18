import D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Source-realized audits of the backward reading on an edge. The first registration reads the
equation `(edgeBack lam)^[n] t = 1` in the disjunctive hypothesis of the hitting criterion; the
rejected target `0` fails for the constant `0`, whose backward step sends the slope `2`, which is
not a vertex, to the vertex `0`. The other four read the comparison `0 < lam` of the hypothesis,
and the rejected reading that is always true fails for the constant `0`: for the characterization
the vertex `0` never reads `1`; for the invariant-set exclusion the set `{0}` is closed under the
backward step, misses `1` and contains the vertex `0`; for the cycle exclusion with `m = 0` the
vertex `0` equals `lam`; for the test at any step the slope `2`, which is not a vertex, reads in
one step to the vertex `0`. The field `Q`, the signature `signFamily`, the observation
`EdgeSubdivision.Positive.actual` and its dependence are those of the edge subdivision
registration. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

open Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision (Q signFamily)

/-- For the constant `0` the slope `0` is a vertex: it is the left child of `1`. -/
private theorem vertex_zero : EdgeVertex (0 : Q.{u}) 0 := by
  have := EdgeVertex.left (lam := (0 : Q.{u})) EdgeVertex.root
  simpa using this

/-- For the constant `0` the vertices are `1` and `0`. -/
private theorem vertex_zero_cases {t : Q.{u}} (h : EdgeVertex (0 : Q.{u}) t) : t = 1 ∨ t = 0 := by
  induction h with
  | root => exact Or.inl rfl
  | left _ _ => exact Or.inr (by simp)
  | right _ _ => exact Or.inl (by simp)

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
  Law r := ∀ {F : Type u} [field : Field F] [order : LinearOrder F]
    {lam t : F} {n : ℕ}, EdgeVertex lam ((edgeBack lam)^[n] t) →
      (r.readout () ⟨F, field, order⟩ ((edgeBack lam)^[n] t) = true ∨ lam ≠ 0) →
      EdgeVertex lam t

/-- With target `0`, the constant `0`, the slope `2` and `n = 1` satisfy both premises: the
backward step sends `2` to `0 * (2 - 1) = 0`, a vertex. The slope `2` is not a vertex, since for
the constant `0` the vertices are `1` and `0`. -/
private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have he : (edgeBack (0 : Q.{u}))^[1] 2 = 0 := by
    change edgeBack (0 : Q.{u}) 2 = 0
    simp [edgeBack]
  have hv := h (F := Q.{u}) (lam := 0) (t := 2) (n := 1) (by rw [he]; exact vertex_zero)
    (Or.inl (by rw [he]; simp [rejected, realize]))
  rcases vertex_zero_cases hv with h2 | h2
  · exact absurd (congrArg ULift.down h2) (by norm_num)
  · exact absurd (congrArg ULift.down h2) (by norm_num)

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
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Hit

/-! ### The comparison `0 < lam` of the hypothesis

The observation `decide (0 < lam)` is the observation `Positive.actual` of the edge subdivision
registration, read here at the constant instead of the slope. -/

private def posRejected : Realization signFamily.{u} :=
  realize signFamily (fun _ _ _ => true) (fun e => nomatch e)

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
  dependence := EdgeSubdivision.Positive.dependence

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
  dependence := EdgeSubdivision.Positive.dependence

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
      (∃ n, ((edgeBack lam)^[n] t = 2 ∨ (edgeBack lam)^[n] t = lam ∨
        ∃ k, (edgeBack lam)^[n] t * (1 - lam) = lam ^ k * (1 + lam) - lam)) →
      ¬ EdgeVertex lam t

/-- For the constant `0` and `m = 0` the relation `0 ^ 0 * (1 + 0 ^ 2) = 1` holds, and the
slope `t = lam = 0` reaches the orbit point `lam` with `n = 0` and is a vertex. -/
private theorem rejected_law : ¬ arena.{u}.Law posRejected.{u} := by
  intro h
  exact h (F := Q.{u}) (lam := 0) rfl 0 (by simp) (t := 0) ⟨0, Or.inr (Or.inl rfl)⟩ vertex_zero

def source : Registration arena.{u} (type_of% @not_edgeVertex_of_cycle.{u}) where
  actual := EdgeSubdivision.Positive.actual
  bridge := by simp only [EdgeSubdivision.Positive.actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, EdgeSubdivision.Positive.actual, realize,
      decide_eq_true_eq] using @not_edgeVertex_of_cycle.{u}, posRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    EdgeSubdivision.Positive.actual posRejected rejected_law
  dependence := EdgeSubdivision.Positive.dependence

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

namespace Step

private abbrev arena : Arena where
  signature := signFamily.{u}
  Law r := ∀ {F : Type u} [field : Field F] [order : LinearOrder F] [IsStrictOrderedRing F]
    {lam : F}, r.readout () ⟨F, field, order⟩ lam = true → ∀ (t : F) (n : ℕ),
      EdgeVertex lam t ↔
        EdgeVertex lam ((edgeBack lam)^[n] t) ∨
          ((edgeBack lam)^[n] t = 0 ∧ ∃ j < n, (edgeBack lam)^[j] t = 1)

/-- For the constant `0`, the slope `2` and `n = 1`, the first reading `0 * (2 - 1) = 0` is a
vertex, so the right side holds, while `2` is not a vertex, since for the constant `0` the
vertices are `1` and `0`. -/
private theorem rejected_law : ¬ arena.{u}.Law posRejected.{u} := by
  intro h
  have he : (edgeBack (0 : Q.{u}))^[1] 2 = 0 := by
    change edgeBack (0 : Q.{u}) 2 = 0
    simp [edgeBack]
  have hv := (h (F := Q.{u}) (lam := 0) rfl 2 1).2 (Or.inl (by rw [he]; exact vertex_zero))
  rcases vertex_zero_cases hv with h2 | h2
  · exact absurd (congrArg ULift.down h2) (by norm_num)
  · exact absurd (congrArg ULift.down h2) (by norm_num)

def source : Registration arena.{u} (type_of% @edgeVertex_iff_iterate_edgeBack.{u}) where
  actual := EdgeSubdivision.Positive.actual
  bridge := by simp only [EdgeSubdivision.Positive.actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, EdgeSubdivision.Positive.actual, realize,
      decide_eq_true_eq] using @edgeVertex_iff_iterate_edgeBack.{u}, posRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    EdgeSubdivision.Positive.actual posRejected rejected_law
  dependence := EdgeSubdivision.Positive.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@edgeVertex_iff_iterate_edgeBack.{u}) (Realization signFamily.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward.edgeVertex_iff_iterate_edgeBack.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward.Step.source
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
end Step

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.EdgeBackward
