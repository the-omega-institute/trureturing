import D5.S3.Combinatorics.Games.CapitelliSommaParityLimits
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Combinatorics.Games.CapitelliSommaParityLimits

open Filter Topology LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence (legalMoves winProb)
open _root_.D5.S3.Combinatorics.Games.CapitelliSommaParityLimits
  (parityLimits_and_rational_prefix signedPrefixMean signedPrefixMeanRat)

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Finset ℕ) (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ S k => winProb S k) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature
    (fun _ S k => if S = {1} ∧ 2 ∣ k then 1 else winProb S k)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {S : Finset ℕ} (_hpos : ∀ s ∈ S, 0 < s) (_hOdd : ∀ s ∈ S, Odd s)
      (_hgcd : S.gcd id = 1) (_hS : S.Nonempty),
    (Tendsto (fun n : ℕ => R.readout () S (2 * n)) atTop (𝓝 ((1 - signedPrefixMean S) / 2)) ∧
      Tendsto (fun n : ℕ => winProb S (2 * n + 1)) atTop (𝓝 ((1 + signedPrefixMean S) / 2))) ∧
      (signedPrefixMeanRat S : ℝ) = signedPrefixMean S

abbrev sourceStatement := type_of% (@parityLimits_and_rational_prefix)

private theorem bridge : sourceStatement ↔ arena.Law actual := Iff.rfl

private theorem winProb_of_no_moves {S : Finset ℕ} {n : ℕ} (h : legalMoves S n = ∅) :
    winProb S n = 0 := by
  rw [winProb]
  simp [h]

private theorem winProb_zero (S : Finset ℕ) : winProb S 0 = 0 := by
  apply winProb_of_no_moves
  apply Finset.filter_false_of_mem
  intro s _
  omega

private theorem singleton_prefix_mean : signedPrefixMean ({1} : Finset ℕ) = 1 := by
  unfold signedPrefixMean
  simp only [Finset.sum_singleton, Finset.sum_range_one, Nat.cast_one, div_one]
  change (-1 : ℝ) ^ (0 : ℕ) * (1 - 2 * winProb {1} 0) = 1
  norm_num [winProb_zero]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have heven := (h (S := {1}) (by simp) (by simp) (by simp) (by simp)).1.1
  simp [rejected, realize, singleton_prefix_mean] at heven

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨{3, 5}, 0, 4, ?_⟩
  change winProb {3, 5} 0 ≠ winProb {3, 5} 4
  have hterminal : winProb {3, 5} 1 = 0 := winProb_of_no_moves (by decide)
  have hlegal : legalMoves ({3, 5} : Finset ℕ) 4 = {3} := by decide
  have hwin : winProb {3, 5} 4 = 1 := by
    rw [winProb]
    split_ifs with h
    · rw [Finset.sum_attach (legalMoves {3, 5} 4) (fun s : ℕ => winProb {3, 5} (4 - s)),
        hlegal]
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one,
        show (4 : ℕ) - 3 = 1 by decide, hterminal, sub_zero]
    · simp [hlegal] at h
  simp [winProb_zero, hwin]

def family : Registration arena sourceStatement where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp @parityLimits_and_rational_prefix, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@parityLimits_and_rational_prefix) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Games.CapitelliSommaParityLimits.parityLimits_and_rational_prefix.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Games.CapitelliSommaParityLimits.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ S k => winProb S k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Games.CapitelliSommaParityLimits
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg",
        "fn", "fn", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end
end Reg.D5.S3.Combinatorics.Games.CapitelliSommaParityLimits
