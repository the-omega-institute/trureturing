import D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionSubcoverOrder
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the old exceptional bit in the transported column. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionSubcoverOrder

open Finset LeanInformationAudit
open _root_.D5.S3.Combinatorics.Polycubes.IntervalRowFiber
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionSubcoverOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev Parameters :=
  Σ k : ℕ, Σ m : ℕ, Σ M : Finset (Finset (Fin k)),
    Σ _ : Fin (m + 1) → ↥M, ↥(groups M)

private abbrev signature := Reg.Support.SingleDependentReadout.signature Parameters
  (fun p => Fin (p.2.1 + 1)) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ p i => groupMember p.2.2.2.1 i p.2.2.2.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k m n : ℕ}
    {M N : Finset (Finset (Fin k))}
    (rows : Fin (m + 1) → ↥M) (retained : Fin (n + 1) → ↥N)
    (pick : Fin (n + 1) ↪o Fin (m + 1))
    (_subset : N ⊆ M)
    (_row_eq : ∀ i, (retained i).val = (rows (pick i)).val)
    (exception : ↥(groups M))
    (_regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2),
    (∃ image : ↥(groups N),
      (∀ i, groupMember retained i image = R.readout () ⟨k, m, M, rows, exception⟩ (pick i)) ∧
      (∀ g, g ≠ image → (changes (groupMember retained) g).card ≤ 2) ∧
      ((∀ i, groupMember retained i image = groupMember retained 0 image) →
        ∀ g, (changes (groupMember retained) g).card ≤ 2)) ∧
    ((∃ i, retained i ≠ retained 0) →
      ∃ e : ↥(groups N), (∃ i, groupMember retained i e ≠ groupMember retained 0 e) ∧
        ∀ g, g ≠ e → (changes (groupMember retained) g).card ≤ 2)

private def cover : Finset (Finset (Fin 1)) := {∅, {0}}

private def rows : Fin 2 → ↥cover :=
  ![⟨∅, by decide⟩, ⟨{0}, by decide⟩]

private def exception : ↥(groups cover) :=
  ⟨mask cover 0, mem_image_of_mem _ (mem_univ _)⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2 := by
    decide +kernel
  obtain ⟨image, bits, _⟩ :=
    (law rows rows (OrderEmbedding.ofStrictMono id strictMono_id) (fun _ h => h) (fun _ => rfl) exception regular).1
  have member : ∀ g, groupMember rows 1 g = true := by decide +kernel
  have impossible : groupMember rows 1 image = false := bits 1
  rw [member] at impossible
  contradiction

def membershipFamily : Registration arena (type_of% @retained_order_one_exception) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@retained_order_one_exception, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ erased_fails
  dependence := by
    intro _
    refine ⟨⟨1, 1, cover, rows, exception⟩, 0, 1, ?_⟩
    change groupMember rows 0 exception ≠ groupMember rows 1 exception
    decide +kernel

def membershipAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@retained_order_one_exception) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionSubcoverOrder.retained_order_one_exception
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionSubcoverOrder.membershipFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨membershipFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => groupMember p.2.2.2.1 i p.2.2.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionSubcoverOrder
    definition := none
    coordinates := #[0, 1, 3, 5, 10]
    readouts := #[{
      -- Pass the outer telescope, then enter the captured column equality.
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "fn", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionSubcoverOrder
