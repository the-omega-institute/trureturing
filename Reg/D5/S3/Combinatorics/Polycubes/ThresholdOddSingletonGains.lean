import Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows
import D5.S3.Combinatorics.Polycubes.ThresholdOddSingletonGains
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Column-change observations for the covering exclusions. -/

set_option autoImplicit false

open Finset
open D5.S3.Combinatorics.Polycubes
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Polycubes.ThresholdOddSingletonGains

open _root_.D5.S3.Combinatorics.Polycubes.ThresholdOddSingletonGains

noncomputable section

open Reg.D5.S3.Combinatorics.Polycubes.ThresholdTwoGainPrivateRows.Fixtures

namespace SingletonPrivate

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Finset (Fin n)) (fun _ => ℕ)

private def actualReadout : Realization signature :=
  realize signature (fun _ _ indices => indices.card) (fun e => nomatch e)

private def relaxedReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law T := ∀ {k n g r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (_ : ∀ j, T.readout () n (changes (fun i c => decide (c ∈ rows i)) j) ≤ 2)
    {A B C D K L : Finset (Fin k)}
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (core : B ∩ D = K) (cover : B ∪ D = univ)
    (meet : A ∩ C = L) (lSize : L.card = K.card + g) (common : K ⊆ L) (width : k = K.card + (r + 1) * g + 2) (enoughGains : 2 ≤ g) (radius : 3 ≤ r) (odd : r % 2 = 1)
    (total : A.card + C.card = 2 * (K.card + g + 1))
    (bOdd : B.card % 2 ≠ A.card % 2) (dOdd : D.card % 2 ≠ A.card % 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → k + r * K.card ≤ carrierCost r U V), False

/-! Three heavy axes give a fourteen-axis instance with one private axis per witness. -/

private def w : Fin 14 → ℕ := ![8,8,8,1,3,3,3,3,3,3,3,3,3,2]
private def A : Finset (Fin 14) := {0,1,2,4}
private def B : Finset (Fin 14) := {0,1,2,3,13}
private def C : Finset (Fin 14) := {0,1,2,5}
private def D : Finset (Fin 14) := {4,5,6,7,8,9,10,11,12}
private theorem positive : ∀ i, 0 < w i := by decide +kernel
private theorem mA : minimalWinner w 27 A := exact_weight_minimal positive (by decide +kernel)
private theorem mB : minimalWinner w 27 B := exact_weight_minimal positive (by decide +kernel)
private theorem mC : minimalWinner w 27 C := exact_weight_minimal positive (by decide +kernel)
private theorem mD : minimalWinner w 27 D := exact_weight_minimal positive (by decide +kernel)
private theorem minimum {S T : Finset (Fin 14)} (mS : minimalWinner w 27 S)
    (mT : minimalWinner w 27 T) : 14 ≤ carrierCost 3 S T := by
  exact three_heavy_pair_cost (H := {0,1,2}) (by decide) positive
    (by decide +kernel) (by decide +kernel) mS.1 mT.1

private theorem observation_matches_source
    (T : Realization signature)
    (observe : ∀ (n : ℕ) (indices : Finset (Fin n)), T.readout () n indices = indices.card) :
    arena.Law T ↔ (type_of% @covering_gains_with_singleton_private_parts_odd_radius_excluded) := by
  simp only [observe]

private theorem rejects_relaxed_readout : ¬ arena.Law relaxedReadout := by
  intro law
  obtain ⟨n, rows, complete⟩ := list_winners mA
  apply law (r := 3) (K := ∅) (g := 3) (L := {0,1,2})
    rows complete (fun _ => Nat.zero_le _) mA mB mC mD
  all_goals first
    | exact fun _ _ mS mT => by simpa using minimum mS mT
    | decide +kernel

def columnChanges : Registration arena (type_of% @covering_gains_with_singleton_private_parts_odd_radius_excluded) where
  actual := actualReadout
  bridge := (observation_matches_source actualReadout (fun _ _ => rfl)).symm
  variation := ⟨(observation_matches_source actualReadout (fun _ _ => rfl)).mpr
    (@covering_gains_with_singleton_private_parts_odd_radius_excluded), relaxedReadout, rejects_relaxed_readout⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejects_relaxed_readout
  dependence := by
    intro _
    refine ⟨1, ∅, {0}, ?_⟩
    change (0 : ℕ) ≠ 1
    exact Nat.zero_ne_one

def changeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@covering_gains_with_singleton_private_parts_odd_radius_excluded) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.ThresholdOddSingletonGains.covering_gains_with_singleton_private_parts_odd_radius_excluded
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.ThresholdOddSingletonGains.SingletonPrivate.columnChanges
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨columnChanges⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actualReadout
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.ThresholdOddSingletonGains
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SingletonPrivate

end
end Reg.D5.S3.Combinatorics.Polycubes.ThresholdOddSingletonGains
