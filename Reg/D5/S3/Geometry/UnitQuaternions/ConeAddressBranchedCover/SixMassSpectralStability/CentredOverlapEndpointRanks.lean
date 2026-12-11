import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredOverlapEndpointRanks
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredOverlapEndpointRanks

open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability
open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Corner)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Matrix

noncomputable section

abbrev Readings := Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ

private abbrev xCoord (p : Readings) : ℝ := p.1
private abbrev yCoord (p : Readings) : ℝ := p.2.1
private abbrev zCoord (p : Readings) : ℝ := p.2.2.1
private abbrev alphaCoord (p : Readings) : ℝ := p.2.2.2.1
private abbrev betaCoord (p : Readings) : ℝ := p.2.2.2.2.1
private abbrev gammaCoord (p : Readings) : ℝ := p.2.2.2.2.2

private abbrev rankSignature := signature Readings (fun _ => ℕ) (fun _ => Bool)

private def possibleRank (p : Readings) : ℕ → Prop :=
  RealizesReadoutRank (xCoord p) (yCoord p) (zCoord p) (alphaCoord p) (betaCoord p) (gammaCoord p)

private def actual : Realization rankSignature :=
  realize rankSignature
    (fun _ p d => @decide (possibleRank p d) (Classical.propDecidable _))
    (fun e => nomatch e)

private def erased : Realization rankSignature :=
  realize rankSignature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := rankSignature
  Law R := ∀ (x y z α β γ : ℝ),
    0 < x → 0 < y → z = 2 * Real.sqrt (x*y) →
    (γ-1/4)^2 = (α-1/4)*(β-1/4) →
    (∃ d, RealizesReadoutRank x y z α β γ d) →
    ((min α β = 1/4 ∨ α ≠ β) → ∀ d, RealizesReadoutRank x y z α β γ d ↔ d = 1) ∧
    ((α = β ∧ 1/4 < α ∧ γ = α) →
      ∀ d, R.readout () ⟨x,y,z,α,β,γ⟩ d = true ↔ 1 ≤ d ∧ d ≤ 4) ∧
    ((α = β ∧ 1/4 < α ∧ γ = 1/2-α) →
      ∀ d, RealizesReadoutRank x y z α β γ d ↔ d = 1 ∨ d = 2)

private def reference : Readings := ⟨1/4,1/4,1/2,1,1,1⟩

private theorem reference_boundary :
    (zCoord reference) = 2 * Real.sqrt ((xCoord reference)*(yCoord reference)) := by
  norm_num [reference, show Real.sqrt (1/16 : ℝ) = 1/4 by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]

private theorem reference_attainable : possibleRank reference 1 := by
  let U : Matrix Corner (Fin 1) ℝ := fun i _ => if i = (0,0) then 1 else 0
  let p : Fin 1 → ℝ := fun _ => 1
  have gram : Uᵀ*U = diagonal p := by
    ext i j
    have ei : i = 0 := Subsingleton.elim _ _
    have ej : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    rw [Matrix.mul_apply]
    simp only [transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [U, p]
  have read : (∑ i, ((U*Uᵀ) i i)^2) / ∑ k, p k ^ 2 = 1 := by
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_one]
    norm_num [U, p, Fintype.sum_prod_type, Fin.sum_univ_two]
  obtain ⟨ρ,pos,tr,rank,l,r,c,a,b,g⟩ :=
    GramReadings.actual_density_from_real_diagonal_frames U U p 1 1 1 1 1
      (by norm_num) (by norm_num) (by norm_num [p]) gram gram read read read
  have rankOne : (diagonal p).rank = 1 := by
    change (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = 1
    rw [Matrix.rank_one, Fintype.card_fin]
  rw [rankOne] at rank
  norm_num at l r c
  exact ⟨ρ,pos,tr,rank,l,r,c,a,b,g⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have result := h (xCoord reference) (yCoord reference) (zCoord reference) (alphaCoord reference) (betaCoord reference) (gammaCoord reference)
    (by norm_num [reference]) (by norm_num [reference]) reference_boundary (by norm_num [reference])
    ⟨1,reference_attainable⟩
  have impossible := (result.2.1 (by norm_num [reference]) 1).2 (by norm_num)
  cases impossible

private theorem reference_rank_five_impossible : ¬ possibleRank reference 5 := by
  intro evidence
  have result := centred_overlap_endpoint_density_ranks (xCoord reference) (yCoord reference) (zCoord reference)
    (alphaCoord reference) (betaCoord reference) (gammaCoord reference) (by norm_num [reference]) (by norm_num [reference])
    reference_boundary (by norm_num [reference]) ⟨1,reference_attainable⟩
  have tooHigh := ((result.2.1 (by norm_num [reference]) 5).1 evidence).2
  omega

private theorem source_bridge :
    (type_of% @centred_overlap_endpoint_density_ranks) ↔ arena.Law actual := by
  have readback (p : Readings) (d : ℕ) : actual.readout () p d = true ↔ possibleRank p d := by
    change @decide (possibleRank p d) (Classical.propDecidable _) = true ↔ possibleRank p d
    exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
      fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
  constructor <;> intro law x y z α β γ hx hy boundary endpoint physical
  · obtain ⟨short, upper, lower⟩ := law x y z α β γ hx hy boundary endpoint physical
    exact ⟨short, fun h d => (readback ⟨x,y,z,α,β,γ⟩ d).trans (upper h d), lower⟩
  · obtain ⟨short, upper, lower⟩ := law x y z α β γ hx hy boundary endpoint physical
    exact ⟨short, fun h d => (readback ⟨x,y,z,α,β,γ⟩ d).symm.trans (upper h d), lower⟩

def family : Registration arena (type_of% @centred_overlap_endpoint_density_ranks) where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp @centred_overlap_endpoint_density_ranks, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro role
    refine ⟨reference, 1, 5, ?_⟩
    change @decide _ (Classical.propDecidable (possibleRank reference 1)) ≠
      @decide _ (Classical.propDecidable (possibleRank reference 5))
    simp [reference_attainable, reference_rank_five_impossible]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centred_overlap_endpoint_density_ranks) (Realization rankSignature) Type Unit where
  unitName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredOverlapEndpointRanks.auditUnit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredOverlapEndpointRanks.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature
    (fun _ p d => @decide (possibleRank p d) (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredOverlapEndpointRanks
    definition := none
    coordinates := #[0,1,2,3,4,5]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body",
        "arg","fn","arg","body","body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.CentredOverlapEndpointRanks
