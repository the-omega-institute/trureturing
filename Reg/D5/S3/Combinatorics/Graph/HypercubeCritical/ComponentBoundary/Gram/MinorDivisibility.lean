import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Gram.MinorDivisibility
import Reg.Support.DependentFamily
import Mathlib.Algebra.Ring.ULift

/-! The top surviving principal-minor sum is the observed arithmetic invariant. -/

set_option autoImplicit false
set_option linter.style.longLine false

namespace Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Gram.MinorDivisibility

open _root_.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Gram.MinorDivisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators Matrix

universe u v

noncomputable section

private abbrev Params := Σ R : Type u, Σ ι : Type v, Σ _ : CommRing R,
  Σ _ : Fintype ι, Σ _ : DecidableEq ι, Matrix ι ι R

private abbrev signature : Signature where
  Params := Params.{u, v}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ p r =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    letI := p.2.2.2.2.1
    ∑ s ∈ Finset.univ.powersetCard r,
      (p.2.2.2.2.2.submatrix (Subtype.val : s → p.2.1)
        (Subtype.val : s → p.2.1)).det) Empty.elim

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ p _ => letI := p.2.2.1; 1) Empty.elim

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law a := ∀ {R : Type u} {ι : Type v} [c : CommRing R] [IsDomain R]
    [f : Fintype ι] [d : DecidableEq ι] (G : Matrix ι ι R) (q : R) (r : ℕ),
    (q ≠ 0 ∨ Fintype.card ι ≤ r) → (q • (1 : Matrix ι ι R) - G).det = 0 →
    (∀ s : Finset ι, r < s.card →
      (G.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det = 0) →
    q ∣ a.readout () ⟨R, ι, c, f, d, G⟩ r

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro law
  let I := ULift.{v} (Fin 1)
  let Z := ULift.{u} ℤ
  let : IsDomain Z := (ULift.ringEquiv : Z ≃+* ℤ).isDomain
  have hcut (s : Finset I) (hs : 1 < s.card) :
      (((2 : Z) • (1 : Matrix I I Z)).submatrix
        (Subtype.val : s → I) (Subtype.val : s → I)).det = 0 := by
    have hle := Finset.card_le_univ s
    have hcard : Fintype.card I = 1 := by simp [I]
    simp only [hcard] at hle
    omega
  have h := law (2 • (1 : Matrix I I Z)) 2 1
    (Or.inr (by simp [I])) (by simp) hcut
  change (2 : Z) ∣ 1 at h
  obtain ⟨z, hz⟩ := h
  have hz' : (1 : ℤ) = 2 * z.down := congrArg ULift.down hz
  omega

private theorem top_minor_sum {R : Type u} {ι : Type v} [CommRing R]
    [Fintype ι] [DecidableEq ι] (G : Matrix ι ι R) :
    (∑ s ∈ Finset.univ.powersetCard (Fintype.card ι),
      (G.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det) = G.det := by
  classical
  let e : (Finset.univ : Finset ι) ≃ ι :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [show Fintype.card ι = (Finset.univ : Finset ι).card by simp,
    Finset.powersetCard_self, Finset.sum_singleton]
  exact Matrix.det_submatrix_equiv_self e G

def source_registration : Registration arena.{u, v}
    (type_of% (@principal_minor_sum_dvd_of_det_sub_eq_zero.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@principal_minor_sum_dvd_of_det_sub_eq_zero.{u, v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let I := ULift.{v} (Fin 1)
    let Z := ULift.{u} ℤ
    refine ⟨⟨Z, I, inferInstance, inferInstance, inferInstance, (1 : Matrix I I Z)⟩,
      Fintype.card I, Fintype.card I + 1, ?_⟩
    change (∑ s ∈ Finset.univ.powersetCard (Fintype.card I),
        ((1 : Matrix I I Z).submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det) ≠
      ∑ s ∈ Finset.univ.powersetCard (Fintype.card I + 1),
        ((1 : Matrix I I Z).submatrix (Subtype.val : s → I) (Subtype.val : s → I)).det
    have hbig : (Finset.univ : Finset I).powersetCard (Fintype.card I + 1) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp)
    rw [top_minor_sum, hbig, Finset.sum_empty, Matrix.det_one]
    exact one_ne_zero

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@principal_minor_sum_dvd_of_det_sub_eq_zero.{u, v})
    (Realization signature.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Gram.MinorDivisibility.principal_minor_sum_dvd_of_det_sub_eq_zero.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Gram.MinorDivisibility.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Gram.MinorDivisibility
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end

end Reg.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Gram.MinorDivisibility
