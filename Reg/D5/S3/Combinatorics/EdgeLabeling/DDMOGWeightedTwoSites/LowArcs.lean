import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.LowArcs
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the internal arc count of a two-site weighted ornament. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.LowArcs

open LeanInformationAudit Finset
open _root_.D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.LowArcs
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Params := Σ V : Type, Fintype V

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params (fun p => Digraph p.1) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p D => @edgeCount p.1 p.2 D) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open Classical in
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {V : Type} [Fintype V] (D : Digraph V) (f : V → ℤ) (n a b : ℤ)
    (hor : Std.Asymm D.Adj) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (han : a ≤ n) (hbn : b ≤ n) (hf : ∀ v, n < f v) (hinj : Function.Injective f)
    (hw : ∀ v, weight D f v = 0 ∨
      (weight D f v = a ∨ weight D f v = -a) ∨ (weight D f v = b ∨ weight D f v = -b))
    (hoccA : ∃ v, weight D f v = a ∨ weight D f v = -a)
    (hoccB : ∃ v, weight D f v = b ∨ weight D f v = -b)
    (hbalA : (∑ v with weight D f v = a, f v) = ∑ v with weight D f v = -a, f v)
    (hbalB : (∑ v with weight D f v = b, f v) = ∑ v with weight D f v = -b, f v),
    let count := R.readout () ⟨V, inferInstance⟩ D
    count ≤ 7 →
    count = 7 ∧ (univ.filter (fun v => weight D f v ≠ 0)).card = 7 ∧
      (∀ v, weight D f v = 0 → ∀ u, ¬ D.Adj v u ∧ ¬ D.Adj u v) ∧
      (∀ v, weight D f v ≠ 0 → (∃! u, D.Adj u v) ∧ (∃! u, D.Adj v u)) ∧
      (∃ σ : Equiv.Perm {v : V // weight D f v ≠ 0},
        (∀ u v : {v : V // weight D f v ≠ 0}, D.Adj u.val v.val ↔ σ u = v) ∧
          (σ.cycleType = {7} ∨ σ.cycleType = {3, 4})) ∧
      (∃ (c d : ℤ) (s : Bool), ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) ∧ c = 2 * d ∧
        (univ.filter (fun v => weight D f v = (if s then -c else c))).card = 2 ∧
        (univ.filter (fun v => weight D f v = -(if s then -c else c))).card = 1 ∧
        (univ.filter (fun v => weight D f v = (if s then -d else d))).card = 1 ∧
        (univ.filter (fun v => weight D f v = -(if s then -d else d))).card = 3)

private def witnessArcs : Finset (Fin 8 × Fin 8) :=
  {(0, 3), (1, 7), (2, 0), (2, 3), (3, 7), (5, 1), (5, 2), (7, 5)}

private def witness : Digraph (Fin 8) := ⟨fun u v => (u, v) ∈ witnessArcs⟩

private instance : DecidableRel witness.Adj :=
  fun u v => inferInstanceAs (Decidable ((u, v) ∈ witnessArcs))

private def label (v : Fin 8) : ℤ := (v.val : ℤ) + 3

private def value : Fin 8 → ℤ := ![-1, -2, -1, -2, 0, 1, 0, 2]

private theorem witness_weight (v : Fin 8) : weight witness label v = value v := by
  classical
  fin_cases v <;>
    norm_num [weight, witness, label, value, witnessArcs, Fin.sum_univ_succ]

private theorem witness_count : edgeCount witness = 8 := by
  classical
  unfold edgeCount
  rw [Fintype.card_of_subtype witnessArcs]
  · decide +kernel
  · intro e
    rfl

private theorem zero_rejected : ¬ arena.Law zero := by
  intro h
  have hor : Std.Asymm witness.Adj := by
    refine ⟨?_⟩
    decide +kernel
  have hhigh (v : Fin 8) : 2 < label v := by
    unfold label
    omega
  have hinj : Function.Injective label := by
    intro u v h
    apply Fin.ext
    dsimp only [label] at h
    omega
  have hw (v : Fin 8) : weight witness label v = 0 ∨
      (weight witness label v = 1 ∨ weight witness label v = -1) ∨
        (weight witness label v = 2 ∨ weight witness label v = -2) := by
    rw [witness_weight]
    fin_cases v <;> decide +kernel
  have ha : ∃ v, weight witness label v = 1 ∨ weight witness label v = -1 :=
    ⟨5, Or.inl (witness_weight _)⟩
  have hb : ∃ v, weight witness label v = 2 ∨ weight witness label v = -2 :=
    ⟨7, Or.inl (witness_weight _)⟩
  classical
  have hbalA : (∑ v with weight witness label v = 1, label v) =
      ∑ v with weight witness label v = -1, label v := by
    simp only [sum_filter, witness_weight]
    decide +kernel
  have hbalB : (∑ v with weight witness label v = 2, label v) =
      ∑ v with weight witness label v = -2, label v := by
    simp only [sum_filter, witness_weight]
    decide +kernel
  have hbad := (h witness label 2 1 2 hor (by decide) (by decide) (by decide) (by decide)
    (by decide) hhigh hinj hw ha hb hbalA hbalB (by change 0 ≤ 7; decide)).1
  exact (by decide : (0 : ℕ) ≠ 7) hbad

private theorem actual_dependence : ObservationalDependence signature actual := by
  classical
  intro i
  cases i
  refine ⟨⟨Fin 8, inferInstance⟩, witness, ⊥, ?_⟩
  change edgeCount witness ≠ edgeCount (⊥ : Digraph (Fin 8))
  have hz : edgeCount (⊥ : Digraph (Fin 8)) = 0 := by
    unfold edgeCount
    rw [Fintype.card_subtype]
    simp
  rw [witness_count, hz]
  decide

def family : Registration arena (type_of% @seven_support_of_edgeCount_le_seven) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seven_support_of_edgeCount_le_seven, zero, zero_rejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law
    actual zero zero_rejected
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@seven_support_of_edgeCount_le_seven) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.LowArcs.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.LowArcs.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p D => @edgeCount p.1 p.2 D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.LowArcs
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.LowArcs
