import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-!
# Registration of the aligned pencil theorem

The readout is the energy of a square matrix. A quaternion block pencil realizes
every source premise and rejects a constant energy of three in the conclusion.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Matrix
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal (energy)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation
  (aligned_pencil_rigidity)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation

noncomputable section

private abbrev PencilIndex := Fin 4 ⊕ Unit
private abbrev PencilMatrix := Matrix PencilIndex PencilIndex ℝ
private abbrev V (n : ℕ) := Fin n → ℝ

private def quaternionBlock (u v w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![u, -v, -w, 0; v, u, 0, w; w, 0, u, -v; 0, -w, v, u]

private def witnessedPencil : V 5 →ₗ[ℝ] PencilMatrix where
  toFun z := fromBlocks (quaternionBlock (z 0) (z 1) (z 2)) 0 0 0
  map_add' x y := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [fromBlocks, quaternionBlock]
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' r x := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [fromBlocks, quaternionBlock]
    fin_cases i <;> fin_cases j <;> simp [mul_neg]

private def witnessedAxis : V 5 := ![1, 0, 0, 0, 0]

private def witnessedPlane : V 2 →ₗ[ℝ] V 5 where
  toFun z := ![0, z 0, z 1, 0, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private def witnessedIndex : PencilIndex ≃ Fin 5 :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

private theorem witnessedAxis_norm : witnessedAxis ⬝ᵥ witnessedAxis = 1 := by
  norm_num [witnessedAxis, dotProduct, Fin.sum_univ_succ]

private theorem witnessedAxis_slice :
    witnessedPencil witnessedAxis =
      fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 0 := by
  change fromBlocks (quaternionBlock 1 0 0) 0 0 0 = fromBlocks _ _ _ _
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [quaternionBlock, one_apply]

private theorem witnessedPlane_isometry (z w : V 2) :
    witnessedPlane z ⬝ᵥ witnessedPlane w = z ⬝ᵥ w := by
  change ![0, z 0, z 1, 0, 0] ⬝ᵥ ![0, w 0, w 1, 0, 0] = _
  simp [dotProduct, Fin.sum_univ_succ]

private theorem witnessedPlane_perp (z : V 2) : witnessedAxis ⬝ᵥ witnessedPlane z = 0 := by
  change witnessedAxis ⬝ᵥ ![0, z 0, z 1, 0, 0] = 0
  simp [witnessedAxis, dotProduct, Fin.sum_univ_succ]

private theorem witnessedPlane_corner (z : V 2) :
    witnessedPencil (witnessedPlane z) (.inr ()) (.inr ()) = 0 := rfl

private theorem witnessedPencil_norm (z : V 5) (x : PencilIndex → ℝ) :
    (witnessedPencil z *ᵥ x) ⬝ᵥ (witnessedPencil z *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x) := by
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≤ z ⬝ᵥ z := by
    simp [dotProduct, Fin.sum_univ_succ]
    nlinarith only [sq_nonneg (z 3), sq_nonneg (z 4)]
  have hx' : (∑ i : Fin 4, x (.inl i) ^ 2) ≤ x ⬝ᵥ x := by
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    simpa only [sq] using le_add_of_nonneg_right (mul_self_nonneg (x (.inr ())))
  have hn :
      (witnessedPencil z *ᵥ x) ⬝ᵥ (witnessedPencil z *ᵥ x) =
        (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) * (∑ i : Fin 4, x (.inl i) ^ 2) := by
    change (fromBlocks (quaternionBlock (z 0) (z 1) (z 2)) 0 0 0 *ᵥ x) ⬝ᵥ _ = _
    simp [witnessedPencil, LinearMap.coe_mk, AddHom.coe_mk, quaternionBlock, mulVec,
      dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ, fromBlocks]
    ring
  rw [hn]
  exact (mul_le_mul_of_nonneg_left hx' (by positivity)).trans (mul_le_mul_of_nonneg_right hz hx)

private theorem witnessedPencil_transpose (z : V 5) :
    (witnessedPencil z)ᵀ = witnessedPencil ![z 0, -z 1, -z 2, z 3, z 4] := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [witnessedPencil, transpose_apply, fromBlocks, quaternionBlock]
  fin_cases i <;> fin_cases j <;> simp

private theorem witnessedPencil_transpose_norm (z : V 5) (x : PencilIndex → ℝ) :
    ((witnessedPencil z)ᵀ *ᵥ x) ⬝ᵥ ((witnessedPencil z)ᵀ *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x) := by
  rw [witnessedPencil_transpose]
  have hn : ![z 0, -z 1, -z 2, z 3, z 4] ⬝ᵥ ![z 0, -z 1, -z 2, z 3, z 4] = z ⬝ᵥ z := by
    simp [dotProduct, Fin.sum_univ_succ]
  rw [← hn]
  exact witnessedPencil_norm _ x

private theorem witnessedPlane_energy (e : PencilIndex ≃ Fin 5) (z : V 2)
    (hz : z ⬝ᵥ z = 1) : 4 ≤ energy (reindex e e (witnessedPencil (witnessedPlane z))) := by
  have changeIndex (B : PencilMatrix) :
      energy (reindex e e B) = ∑ i : PencilIndex, ∑ j : PencilIndex, B i j ^ 2 := by
    unfold energy
    simp only [reindex_apply, submatrix_apply]
    calc
      _ = ∑ i : Fin 5, ∑ j : PencilIndex, B (e.symm i) j ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        exact Equiv.sum_comp e.symm (fun j : PencilIndex => B (e.symm i) j ^ 2)
      _ = _ := Equiv.sum_comp e.symm (fun i : PencilIndex => ∑ j : PencilIndex, B i j ^ 2)
  rw [changeIndex]
  change 4 ≤ ∑ i : PencilIndex, ∑ j : PencilIndex,
    (fromBlocks (quaternionBlock 0 (z 0) (z 1)) 0 0 0 : PencilMatrix) i j ^ 2
  simp [dotProduct, Fin.sum_univ_succ] at hz
  simp [quaternionBlock, Fintype.sum_sum_type, Fin.sum_univ_succ, fromBlocks]
  nlinarith only [hz]

private abbrev pencilSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Matrix (Fin 5) (Fin 5) ℝ) (fun _ => ℝ)

private def pencilActual : Realization pencilSignature :=
  realize pencilSignature (fun _ _ B => energy B) (fun e => nomatch e)

private def pencilRejected : Realization pencilSignature :=
  realize pencilSignature (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev pencilArena : Arena where
  signature := pencilSignature
  Law R := ∀ (e : (Fin 4 ⊕ Unit) ≃ Fin 5)
    (A : (Fin 5 → ℝ) →ₗ[ℝ] Matrix (Fin 4 ⊕ Unit) (Fin 4 ⊕ Unit) ℝ),
    (∀ z x, (A z *ᵥ x) ⬝ᵥ (A z *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x)) →
    (∀ z x, ((A z)ᵀ *ᵥ x) ⬝ᵥ ((A z)ᵀ *ᵥ x) ≤ (z ⬝ᵥ z) * (x ⬝ᵥ x)) →
    ∀ (a : Fin 5 → ℝ), a ⬝ᵥ a = 1 → A a = fromBlocks 1 0 0 0 →
    ∀ (p : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)),
      (∀ z w, p z ⬝ᵥ p w = z ⬝ᵥ w) → (∀ z, a ⬝ᵥ p z = 0) →
      (∀ z, A (p z) (.inr ()) (.inr ()) = 0) →
      (∀ z, z ⬝ᵥ z = 1 → 4 ≤ energy (reindex e e (A (p z)))) →
      ∃ z : Fin 5 → ℝ, z ⬝ᵥ z = 1 ∧ (A z).toBlocks₁₁ = 0 ∧ R.readout () ()
        (reindex e e (A z)) ≤ 2

private theorem pencilRejected_not_law : ¬ pencilArena.Law pencilRejected := by
  intro h
  obtain ⟨_, _, _, bad⟩ := h witnessedIndex witnessedPencil witnessedPencil_norm
    witnessedPencil_transpose_norm witnessedAxis witnessedAxis_norm witnessedAxis_slice
    witnessedPlane witnessedPlane_isometry witnessedPlane_perp witnessedPlane_corner
    (witnessedPlane_energy witnessedIndex)
  exact (by norm_num : ¬ (3 : ℝ) ≤ 2) bad

/-- The source energy observation in the complete aligned-pencil statement. -/
def pencilSource : Registration pencilArena (type_of% @aligned_pencil_rigidity) where
  actual := pencilActual
  bridge := Iff.rfl
  variation := ⟨@aligned_pencil_rigidity, pencilRejected, pencilRejected_not_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    pencilArena.Law pencilActual pencilRejected pencilRejected_not_law
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change energy 0 ≠ energy 1
    norm_num [energy, one_apply]

set_option linter.style.longLine false in
/-- Source-bound audit of the aligned pencil rigidity theorem. -/
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@aligned_pencil_rigidity) (Realization pencilSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation.aligned_pencil_rigidity.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation.pencilSource
  realizationSource := none
  generated := false
  arena := .source ⟨pencilArena⟩
  objectArena := .source ⟨pencilArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pencilArena ⟨pencilSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pencilSignature (fun _ _ B => energy B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRigidityCancellation
