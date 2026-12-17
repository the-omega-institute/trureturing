import D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The leading overlap count in the recurrence for a prescribed overlap set. -/

namespace Reg.D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter Finset
open scoped BigOperators Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Finset ℕ) (fun _ => ℕ) (fun _ => ℕ)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (X : Finset ℕ) (hzero : 0 ∈ X) (_hone : 1 ∈ X),
    let ℓ := X.max' ⟨0, hzero⟩
    (∀ n : ℕ, ℓ ≤ n →
      R.readout () X n + (∑ j ∈ Ioo ℓ n, overlapCount X j * overlapWeight X n j) =
        overlapCount X ℓ * overlapWeight X n ℓ) ∧
    Tendsto (fun n : ℕ => (overlapCount X n : ℝ) / (n.factorial : ℝ)) atTop
      (𝓝 ((overlapCount X ℓ : ℝ) / (ℓ.factorial : ℝ)^2 -
        ∑' j : ℕ, if ℓ < j then (overlapCount X j : ℝ) / (j.factorial : ℝ)^2 else 0))

private def sample : Finset ℕ := {0, 1}

private noncomputable def rejected : Realization signature :=
  realize signature (fun _ X n =>
    if X = sample ∧ n = 2 then overlapCount X n + 1 else overlapCount X n)
    (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero : 0 ∈ sample := by decide
  have hone : 1 ∈ sample := by decide
  have hle : sample.max' ⟨0, hzero⟩ ≤ 2 := by
    apply max'_le
    intro k hk
    simp [sample] at hk
    omega
  have good := (result sample hzero hone).1 2 hle
  have bad := (h sample hzero hone).1 2 hle
  simp only [rejected, realize, true_and, ite_true] at bad
  omega

private theorem count_zero : overlapCount sample 0 = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun ⟨π, hπ⟩ => ?_⟩
  have hmem : 1 ∈ admissibleOverlaps π := hπ.symm ▸ mem_insert_of_mem (by decide : 1 ∈ sample)
  have hle : 1 ≤ 0 := mem_Iic.mp (mem_filter.mp (by simpa only [admissibleOverlaps] using hmem)).1
  omega

private theorem count_one : overlapCount sample 1 = 1 := by
  unfold overlapCount
  apply Nat.card_of_subsingleton
  refine ⟨Equiv.refl _, ?_⟩
  rw [insert_eq_of_mem (by decide : 1 ∈ sample)]
  ext k
  simp only [admissibleOverlaps, mem_filter, mem_Iic]
  constructor
  · rintro ⟨hk, _⟩
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · intro hk
    have hkCases : k = 0 ∨ k = 1 := by simpa [sample] using hk
    have hk' : k ≤ 1 := by omega
    refine ⟨hk', hk', ?_⟩
    have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.mpr hk'
    exact Subsingleton.elim _ _

private theorem dependence : ObservationalDependence signature
    (realize signature (fun _ X n => overlapCount X n) (fun e => nomatch e)) := by
  intro i
  refine ⟨sample, 0, 1, ?_⟩
  change overlapCount sample 0 ≠ overlapCount sample 1
  rw [count_zero, count_one]
  exact Nat.zero_ne_one

noncomputable def family : Registration arena (type_of% @result) where
  actual := realize signature (fun _ X n => overlapCount X n) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@result) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ X n => overlapCount X n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg",
        "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Permutation.JedinaJelinekAdmissibleOverlaps
