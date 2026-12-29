import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Read the exceptional membership bit in the absolute pair minima. -/

set_option autoImplicit false

open Finset LeanInformationAudit
open _root_.D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open GroupedRounding.OneExceptionOptima GroupedRounding.SixAxisAbsolutePairOptima
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima

private abbrev Parameters := Σ m : ℕ, Σ M : Finset (Finset (Fin 6)),
  Σ _ : Fin (m + 1) → ↥M, ↥(groups M)

private abbrev signature := Reg.Support.SingleDependentReadout.signature Parameters
  (fun p => Fin (p.1 + 1)) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ p i => groupMember p.2.2.1 i p.2.2.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private def cover : Finset (Finset (Fin 6)) := {∅, {0}}

private def rows : Fin 2 → ↥cover := ![⟨∅, by decide⟩, ⟨{0}, by decide⟩]

private def exception : ↥(groups cover) := ⟨mask cover 0, mem_image_of_mem _ (mem_univ _)⟩

private theorem regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2 := by
  decide +kernel

private theorem varies : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception := by
  decide +kernel

private theorem complete : Function.Surjective rows := by decide +kernel

private theorem dependence : ∀ j, ∃ p i k, actual.readout j p i ≠ actual.readout j p k := by
  intro j
  refine ⟨⟨1, cover, rows, exception⟩, 0, 1, ?_⟩
  change groupMember rows 0 exception ≠ groupMember rows 1 exception
  decide +kernel

private abbrev realArena : Arena where
  signature := signature
  Law V := ∀ {m : ℕ} (M : Finset (Finset (Fin 6))) (order : Fin (m+1) → ↥M)
    (r : ℕ) (_ : r % 2 = 1) (ex : ↥(groups M))
    (_ : ∀ g, g ≠ ex → (changes (groupMember order) g).card ≤ 2)
    (_ : ∃ i, groupMember order i ex ≠ groupMember order 0 ex),
    let price (i j : Fin (m+1)) : ℝ := regularPrice M order r ex i j
    let member (i : Fin (m+1)) := V.readout () ⟨m, M, order, ex⟩ i
    let size : ℝ := (axesAt M ex.val).card
    ∃ l n h : ℝ, IsLeast (pairCostsWithBits price member false false) l ∧
      IsLeast (pairCostsWithBits price member false true) n ∧
      IsLeast (pairCostsWithBits price member true true) h ∧
      IsGreatest (realScores M r order) (absoluteClip l n h size (size*r))

private theorem erased_real_fails : ¬ realArena.Law erased := by
  intro law
  obtain ⟨_, _, _, _, ⟨⟨_, _, _, impossible, _⟩, _⟩, _⟩ :=
    law cover rows 1 (by decide) exception regular varies
  exact Bool.noConfusion impossible

def realFamily : Registration realArena (type_of% @root_free_real_optimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@root_free_real_optimum, erased, erased_real_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ erased_real_fails
  dependence := dependence

private abbrev integerArena : Arena where
  signature := signature
  Law V := ∀ {m : ℕ} (M : Finset (Finset (Fin 6))) (order : Fin (m+1) → ↥M)
    (r : ℕ) (_ : r % 2 = 1) (_ : Function.Surjective order) (ex : ↥(groups M))
    (_ : ∀ g, g ≠ ex → (changes (groupMember order) g).card ≤ 2)
    (_ : ∃ i, groupMember order i ex ≠ groupMember order 0 ex),
    let price (e : Fin 2) (i j : Fin (m+1)) : ℝ := gridPrice M order r ex (e.val : ℤ) i j
    let member (i : Fin (m+1)) := V.readout () ⟨m, M, order, ex⟩ i
    let size : ℤ := (axesAt M ex.val).card
    ∃ l n h : Fin 2 → ℤ,
      (∀ e, IsLeast (pairCostsWithBits (price e) member false false) (l e : ℝ) ∧
        IsLeast (pairCostsWithBits (price e) member false true) (n e : ℝ) ∧
        IsLeast (pairCostsWithBits (price e) member true true) (h e : ℝ)) ∧
      groupedBest M r order =
        some (2 * max (intAbsolute (l 0) (n 0) (h 0) size (groupCapacity r ex))
          (intAbsolute (l 1) (n 1) (h 1) size (groupCapacity r ex)))

private theorem erased_integer_fails : ¬ integerArena.Law erased := by
  intro law
  obtain ⟨_, _, _, minima, _⟩ := law cover rows 1 (by decide) complete exception regular varies
  obtain ⟨_, _, _, impossible, _⟩ := (minima 0).2.1.1
  exact Bool.noConfusion impossible

def integerFamily : Registration integerArena (type_of% @root_free_integer_optimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@root_free_integer_optimum, erased, erased_integer_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ erased_integer_fails
  dependence := dependence

def realAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@root_free_real_optimum) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima.root_free_real_optimum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima.realFamily
  realizationSource := none
  generated := false
  arena := .source ⟨realArena⟩
  objectArena := .source ⟨realArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source realArena ⟨realFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => groupMember p.2.2.1 i p.2.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima
    definition := none
    coordinates := #[0, 1, 2, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "value", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def integerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@root_free_integer_optimum) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima.root_free_integer_optimum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima.integerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨integerArena⟩
  objectArena := .source ⟨integerArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source integerArena ⟨integerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => groupMember p.2.2.1 i p.2.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima
    definition := none
    coordinates := #[0, 1, 2, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima
