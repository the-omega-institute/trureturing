import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Factorization.Dedekind.RomanivSectionSixTwo
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Observe each summand's determinant in the ring-wide two-unit decomposition. -/

namespace Reg.D5.S3.Factorization.Dedekind.RomanivSectionSixTwo

open _root_.D5.S3.Factorization.Dedekind.RomanivSectionSixTwo
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

noncomputable section

abbrev signature : Signature where
  Params := Σ R : Type u, CommRing R
  State p := Mat2 p.1
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p M =>
    letI := p.2
    M.det) (fun e => nomatch e)

def erased (i : Bool) : Realization signature.{u} :=
  realize signature (fun j p M =>
    letI := p.2
    if j = i then 0 else M.det) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {R : Type u} [ring : CommRing R] [IsDomain R]
    (_hR : HasFiniteCharacter R) (_hclear : IsClearRing R) (A : Mat2 R),
    ∃ X Y : Mat2 R,
      A = X + Y ∧ IsUnit (r.readout false ⟨R, ring⟩ X) ∧ IsUnit (r.readout true ⟨R, ring⟩ Y)

private theorem field_finiteCharacter (K : Type u) [Field K] : HasFiniteCharacter K := by
  intro t ht
  refine Set.finite_empty.subset ?_
  rintro m ⟨hm, hm_t⟩
  exact (hm.ne_top (Ideal.eq_top_of_isUnit_mem m hm_t (isUnit_iff_ne_zero.mpr ht))).elim

/-- In characteristic zero the determinant of A − tI cannot vanish at each of 1, 2 and 3. -/
private theorem field_clear (K : Type u) [Field K] [CharZero K] : IsClearRing K := by
  intro A
  let H (t : K) : Mat2 K := A - t • (1 : Mat2 K)
  have hdet (t : K) :
      (H t).det = (A 0 0 - t) * (A 1 1 - t) - A 0 1 * A 1 0 := by
    simp [H, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply]
  have hexists : ∃ t : K, t ≠ 0 ∧ (H t).det ≠ 0 := by
    by_contra! h
    have h1 := h 1 (by norm_num)
    have h2 := h 2 (by norm_num)
    have h3 := h 3 (by norm_num)
    simp only [hdet] at h1 h2 h3
    have hzero : (2 : K) = 0 := by linear_combination h3 - 2 * h2 + h1
    exact (by norm_num : (2 : K) ≠ 0) hzero
  obtain ⟨t, ht, hHt⟩ := hexists
  have hU : IsUnit (t • (1 : Mat2 K)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    simpa [Matrix.det_smul] using (isUnit_iff_ne_zero.mpr ht).pow 2
  have hH : IsUnit (H t) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hHt)
  obtain ⟨V, hV⟩ := hH
  refine ⟨t • (1 : Mat2 K), H t, ?_, hU, ↑V⁻¹, V⁻¹.isUnit, ?_⟩
  · simp [H]
  · rw [← hV]
    simp

private theorem erased_law (i : Bool) : ¬ arena.{u}.Law (erased i) := by
  intro h
  let K := ULift.{u} ℚ
  let : CharZero K := ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h)⟩
  obtain ⟨X, Y, _, hX, hY⟩ := h (field_finiteCharacter K) (field_clear K) 0
  cases i
  · simp [erased, realize] at hX
  · simp [erased, realize] at hY

def sourceRegistration :
    Registration arena.{u} (type_of% @twoGoodRing_of_clearRing_of_finiteCharacter.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@twoGoodRing_of_clearRing_of_finiteCharacter.{u}, erased false, erased_law false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased i, ?_, rfl, erased_law i⟩
      intro j hj
      funext p M
      simp [actual, erased, realize, hj]
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let K := ULift.{u} ℚ
    refine ⟨⟨K, inferInstance⟩, 0, 1, ?_⟩
    change (0 : Mat2 K).det ≠ (1 : Mat2 K).det
    simp

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@twoGoodRing_of_clearRing_of_finiteCharacter.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Factorization.Dedekind.RomanivSectionSixTwo.unit
  realizationName := `Reg.D5.S3.Factorization.Dedekind.RomanivSectionSixTwo.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.Dedekind.RomanivSectionSixTwo
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body",
          "arg", "body", "arg", "body", "arg", "fn", "arg", "arg"]
        stateBinder := 6
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body",
          "arg", "body", "arg", "body", "arg", "arg", "arg"]
        stateBinder := 7
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Factorization.Dedekind.RomanivSectionSixTwo
