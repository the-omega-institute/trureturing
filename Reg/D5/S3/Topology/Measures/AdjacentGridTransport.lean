import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Algebra.BigOperators.Fin
import D5.S3.Topology.Measures.AdjacentGridTransport

/-! The absolute central imbalance is read on real states. Erasing it changes the distance
for the equal mixture on sites zero and two with the central target at site one. -/

noncomputable section
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.Measures.AdjacentGridTransport

namespace Reg.D5.S3.Topology.Measures.AdjacentGridTransport

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ y => |y|) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (k : Fin n), k.val + 1 < n →
    ∀ (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
    ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → (∑ i, (i.val : ℝ) * p i = (k.val : ℝ) + t) →
    let a := ∑ i, ((k.val - i.val : ℕ) : ℝ) * p i
    let b := ∑ i, ((i.val - k.val - 1 : ℕ) : ℝ) * p i
    let d := ∑ j, |cumulative p j - adjacentCut k j t|
    d = a + b + R.readout () () (a - b) ∧
      d ≤ ∑ i, (((i.val : ℝ) - (k.val : ℝ)) * ((i.val : ℝ) - (k.val : ℝ) - 1)) * p i

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  let p (i : Fin 3) : ℝ := if i = 1 then 0 else 1 / 2
  have nonneg (i) : 0 ≤ p i := by dsimp [p]; split <;> norm_num
  have mass : ∑ i, p i = 1 := by norm_num [p, Fin.sum_univ_three]
  have mean : ∑ i, (i.val : ℝ) * p i = ((1 : Fin 3).val : ℝ) + 0 := by
    norm_num [p, Fin.sum_univ_three]
  have wrong := (@h 3 1 (by decide) p nonneg mass 0 (by constructor <;> norm_num) mean).1
  change (∑ j, |cumulative p j - adjacentCut (1 : Fin 3) j 0|) =
    (∑ i, (((1 : Fin 3).val - i.val : ℕ) : ℝ) * p i) +
    (∑ i, ((i.val - (1 : Fin 3).val - 1 : ℕ) : ℝ) * p i) + 0 at wrong
  norm_num [p, cumulative, adjacentCut, Fin.sum_univ_three] at wrong

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change |(0 : ℝ)| ≠ |1|
  norm_num

def source : Registration arena (type_of% (@cut_distance_eq_and_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cut_distance_eq_and_le, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@cut_distance_eq_and_le) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Topology.Measures.AdjacentGridTransport.unit
  realizationName := `Reg.D5.S3.Topology.Measures.AdjacentGridTransport.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => |y|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.AdjacentGridTransport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Tail

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (k : Fin n),
    ∀ (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
    ∀ (t : ℝ), (∑ i, (i.val : ℝ) * p i = (k.val : ℝ) + t) →
    let a := ∑ i, ((k.val - i.val : ℕ) : ℝ) * p i
    let b := ∑ i, ((i.val - k.val - 1 : ℕ) : ℝ) * p i
    let d := ∑ j, |cumulative p j - adjacentCut k j t|
    let q := ∑ i, (((i.val : ℝ) - (k.val : ℝ)) * ((i.val : ℝ) - (k.val : ℝ) - 1)) * p i
    let s (i : Fin n) := k.val - i.val + (i.val - k.val - 1)
    d = a + b + R.readout () () (a-b) ∧ d ≤ 2*(a+b) ∧ 2*(a+b) ≤ q ∧
      q = 2*(a+b) + ∑ i, (s i : ℝ)*((s i : ℝ)-1)*p i

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  apply Reg.D5.S3.Topology.Measures.AdjacentGridTransport.erased_fails
  intro n k _ p hp hm t _ hmean
  have law := h k p hp hm t hmean
  exact ⟨law.1, law.2.1.trans law.2.2.1⟩

def source : Registration arena (type_of% (@cut_distance_tail_remainder)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cut_distance_tail_remainder, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@cut_distance_tail_remainder) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Topology.Measures.AdjacentGridTransport.Tail.unit
  realizationName := `Reg.D5.S3.Topology.Measures.AdjacentGridTransport.Tail.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => |y|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.AdjacentGridTransport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Tail

end Reg.D5.S3.Topology.Measures.AdjacentGridTransport
