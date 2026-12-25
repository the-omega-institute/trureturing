import D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The zero-loss branch reads the original grid score. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.FourRowEvenRadius

open Finset
open _root_.D5.S3.Combinatorics.Polycubes.ConvexFillRate
open _root_.D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open _root_.D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
open _root_.D5.S3.Combinatorics.Polycubes.FourRowParityFill
open _root_.D5.S3.Combinatorics.Polycubes.MembershipParityFill
open _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open _root_.D5.S3.Combinatorics.Polycubes.ParityScoreRounding
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section


private abbrev scoreSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℤ) (fun _ => ℝ)

private def actual : Realization scoreSignature :=
  realize scoreSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e)

private def shifted : Realization scoreSignature :=
  realize scoreSignature (fun _ _ n => (n : ℝ) - 3) (fun e => nomatch e)

private abbrev scoreArena : Arena where
  signature := scoreSignature
  Law T := ∀ {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k)))
    (_ : M.Nonempty) (_ : M.card ≤ 4) (_ : r % 2 = 0),
    let F := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℤ := coefficient S.val W.val
    let c (S : M) : ℤ := ∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W
    let lo (W : mixed M) : ℝ := low M r W.val
    let hi (W : mixed M) : ℝ := high M r W.val
    let K := boundedScore lo hi (fun j i => a j i) (fun j => c j)
    ∃ hS : (signFamily L R D).Nonempty,
      (∃ x ∈ K.extremePoints ℝ, ∀ y ∈ K, y none ≤ x none) ∧
      ∀ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) →
        let I := interiorAxes lo hi x
        let P := gridLevel (signFamily L R D) hS r
        ∃ z : mixed M → ℤ, (∀ i, x (some i) = z i) ∧
          ((x none = T.readout () () P ∧ ∀ i, z i % 2 = 0) ∨
            (x none = (P : ℝ) + 1 ∧ Fintype.card I = 3 ∧
              (∀ i : I, z i.val % 2 = 1) ∧
              ∀ i : mixed M, x (some i) ∉ Set.Ioo (lo i) (hi i) →
                z i % 2 = 0))

private def margins : Fin 2 → ℕ := fun _ => 1

private def axes : Fin 2 ≃ Axis margins margins where
  toFun i := ⟨i, by fin_cases i <;> decide⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private def cover : Finset (Finset (Fin 2)) := {∅, {0}, {1}, Finset.univ}

private def feasibleSets : Finset (Finset (Fin 2)) :=
  (thresholdSigns (marginGap margins margins ∘ axes)
    (2 * (2 : ℤ) - baseCapacity margins margins)).image posSet

private theorem shifted_rejected : ¬ scoreArena.Law shifted := by
  intro h
  have he : cover = feasibleSets := by decide
  have hsub : cover ⊆ feasibleSets := he ▸ Finset.Subset.rfl
  have hgen : ∀ S ∈ feasibleSets, ∃ U ∈ cover, U ⊆ S := by decide
  have hn : cover.Nonempty := by decide
  have hc : cover.card ≤ 4 := by decide
  obtain ⟨hs, ⟨x, hx, hopt⟩, hclass⟩ :=
    h margins margins 2 0 axes cover hn hc (by decide) hsub hgen
  obtain ⟨ht, y, hy, hyopt, hlo, hhi⟩ :=
    four_group_rounding margins margins 2 0 axes cover hn hc hsub hgen
  have heq : x none = y none := le_antisymm
    (hyopt x (mem_extremePoints_iff_left.mp hx).1)
    (hopt y (mem_extremePoints_iff_left.mp hy).1)
  have hupper : y none ≤ gridLevel (signFamily margins margins 2) ht 0 := by
    simpa using hhi
  have hscore : x none = gridLevel (signFamily margins margins 2) hs 0 := by
    rw [heq]
    exact le_antisymm hupper hlo
  obtain ⟨_, _, ⟨hzero, _⟩ | ⟨hone, _, _, _⟩⟩ := hclass x hx hopt
  · norm_num [shifted, scoreSignature, realize] at hzero
    linarith
  · linarith

def scoreFamily : Registration scoreArena (type_of% @rectangle_even_radius) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rectangle_even_radius, shifted, shifted_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ shifted_rejected
  dependence := fun _ => ⟨(), 0, 1, by simp [actual, scoreSignature, realize]⟩

def scoreRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rectangle_even_radius) (Realization scoreSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Polycubes.FourRowEvenRadius.rectangle_even_radius.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.FourRowEvenRadius.scoreFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scoreArena⟩
  objectArena := .source ⟨scoreArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scoreArena ⟨scoreFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature (fun _ _ n => (n : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
