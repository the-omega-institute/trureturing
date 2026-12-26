import D5.S3.Entropy.Forgetting.LowBitResetEntropy
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Entropy.Forgetting.LowBitResetEntropy

open scoped BigOperators

open _root_.D5.S3.Entropy.MaxEntropy (shannonEntropy)
open _root_.D5.S3.Entropy.Forgetting.CapacityMonotone (pushforward)
open _root_.D5.S3.Entropy.Forgetting.LowBitResetEntropy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev Word (n : ℕ) := Fin (n * 2)
private abbrev signature := _root_.Reg.Support.SingleDependentReadout.signature ℕ Word Word

private def actual : Realization signature :=
  realize signature (fun _ n => lowBitReset (n := n)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ => id) (fun e => nomatch e)

private theorem dependence_witness : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨2, 0, 2, by decide⟩

private theorem id_pushforward {X : Type} [Fintype X] (p : X → ℝ) : pushforward id p = p := by
  classical
  funext x
  simp [pushforward]

private abbrev fiberArena : Arena where
  signature := signature
  Law R := ∀ n : ℕ,
    let erase := R.readout () n
    Nat.card (Set.range erase) = n ∧
      ∀ y ∈ Set.range erase, Nat.card {x // erase x = y} = 2

private theorem fiber_erased_fails : ¬ fiberArena.Law erased := by
  intro law
  have h := (law 1).1
  change Nat.card (Set.range (id : Fin 2 → Fin 2)) = 1 at h
  rw [Set.range_id] at h
  have hcard : Nat.card ↥(Set.univ : Set (Fin 2)) = 2 := by
    rw [Nat.card_congr (Equiv.Set.univ (Fin 2)), Nat.card_fin]
  exact (by decide : (2 : Nat) ≠ 1) (hcard.symm.trans h)

def fiberFamily : Registration fiberArena (type_of% reset_carrier_and_fibers) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨reset_carrier_and_fibers, erased, fiber_erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased fiber_erased_fails
  dependence := dependence_witness

private abbrev uniformArena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (_hn : 0 < n),
    let erase := R.readout () n
    let mass : Word n → ℝ := fun _ => ((n * 2 : ℕ) : ℝ)⁻¹
    (shannonEntropy mass - shannonEntropy (pushforward erase mass)) / Real.log 2 = 1

private theorem uniform_erased_fails : ¬ uniformArena.Law erased := by
  intro law
  have h := law 1 (by decide)
  change (shannonEntropy (fun _ : Fin 2 => (2 : ℝ)⁻¹) -
    shannonEntropy (pushforward id (fun _ : Fin 2 => (2 : ℝ)⁻¹))) / Real.log 2 = 1 at h
  simp [id_pushforward] at h

def uniformFamily : Registration uniformArena (type_of% uniform_reset_shannon_bit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨uniform_reset_shannon_bit, erased, uniform_erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased uniform_erased_fails
  dependence := dependence_witness

private abbrev preserveArena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (p : Word n → ℝ)
      (_hp : (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1),
    let erase := R.readout () n
    shannonEntropy (pushforward erase p) = shannonEntropy p ↔
      ∀ i : Fin n, p (finProdFinEquiv (i, (0 : Fin 2))) = 0 ∨
        p (finProdFinEquiv (i, (1 : Fin 2))) = 0

private theorem preserve_erased_fails : ¬ preserveArena.Law erased := by
  intro law
  let p : Fin 2 → ℝ := fun _ => 1 / 2
  have hp : (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 := ⟨fun _ => by norm_num [p], by norm_num [p]⟩
  have h := law (n := 1) p hp
  change shannonEntropy (pushforward id p) = shannonEntropy p ↔ _ at h
  have he := (h.1 (by rw [id_pushforward])) 0
  norm_num [p] at he

def preserveFamily : Registration preserveArena (type_of% @reset_preserves_entropy_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨reset_preserves_entropy_iff, erased, preserve_erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ actual erased preserve_erased_fails
  dependence := dependence_witness

noncomputable def fiberAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      @reset_carrier_and_fibers (Realization signature) Unit Unit where
  unitName := `D5.S3.Entropy.Forgetting.LowBitResetEntropy.reset_carrier_and_fibers.__information_unit
  realizationName := `Reg.D5.S3.Entropy.Forgetting.LowBitResetEntropy.fiberFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fiberArena⟩
  objectArena := .source ⟨fiberArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source fiberArena ⟨fiberFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Entropy.Forgetting.LowBitResetEntropy
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

noncomputable def uniformAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      @uniform_reset_shannon_bit (Realization signature) Unit Unit where
  unitName := `D5.S3.Entropy.Forgetting.LowBitResetEntropy.uniform_reset_shannon_bit.__information_unit
  realizationName := `Reg.D5.S3.Entropy.Forgetting.LowBitResetEntropy.uniformFamily
  realizationSource := none
  generated := false
  arena := .source ⟨uniformArena⟩
  objectArena := .source ⟨uniformArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source uniformArena ⟨uniformFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Entropy.Forgetting.LowBitResetEntropy
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

noncomputable def preserveAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      @reset_preserves_entropy_iff (Realization signature) Unit Unit where
  unitName := `D5.S3.Entropy.Forgetting.LowBitResetEntropy.reset_preserves_entropy_iff.__information_unit
  realizationName := `Reg.D5.S3.Entropy.Forgetting.LowBitResetEntropy.preserveFamily
  realizationSource := none
  generated := false
  arena := .source ⟨preserveArena⟩
  objectArena := .source ⟨preserveArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source preserveArena ⟨preserveFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Entropy.Forgetting.LowBitResetEntropy
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Entropy.Forgetting.LowBitResetEntropy
