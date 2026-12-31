import D5.S3.StatisticalMechanics.OneBitRefresh
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source registrations for the public results of `OneBitRefresh`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S3.StatisticalMechanics.OneBitRefresh.ExistsRefreshTail

open _root_.D5.S3.StatisticalMechanics.OneBitRefresh
open _root_.D5.S3.StatisticalMechanics.OneBitImprovement
open _root_.D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators Matrix.Norms.Operator

universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ η => η) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law A := ∀ {B : Type u} [Fintype B] [DecidableEq B] [Nonempty B]
    (π : B → ℝ) (hπ : ∀ b, 0 < π b) (hs : ∑ b, π b = 1)
    (η : ℝ) (hη : 0 < η),
    ∃ (n : ℕ) (T : ℝ) (H : Fin n → Generator (B × Fin 1)),
      0 < n ∧ 0 ≤ T ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R]
        (P : Fin (n+1) → B × R → B × R → ℝ)
        (E : Fin (n+1) → B × R → ℝ),
        (∀ i : Fin n, ∀ x y, 0 ≤ P i.succ x y) →
        (∀ i : Fin n, ∀ z, E i.succ z = (H i).energy (z.1, 0)) →
        (∀ i : Fin n, ∀ x u y v, P i.succ (x,u) (y,v) =
          if u = v then
            NormedSpace.exp (T • (H i).rates) (x, 0) (y, 0)
          else 0) →
        ∀ φ : R → ℝ, ∀ z : B × R,
          Real.log (Fintype.card B : ℝ) + Real.log (π z.1) -
            A.readout () () η - φ z.2 ≤
            (List.ofFn (fun i : Fin n => i.succ)).foldr
              (beforeStage P E) (fun w => -φ w.2) z

private theorem singleton_fold_zero
    {X S : Type*} [Fintype X] [Subsingleton X]
    (P : S → X → X → ℝ) (E : S → X → ℝ)
    (rs : List S) :
    rs.foldr (beforeStage P E) (fun _ => 0) =
      (fun _ => (0 : ℝ)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldr_cons, ih]
    funext x
    unfold beforeStage
    apply Finset.sum_eq_zero
    intro y _
    rw [Subsingleton.elim y x]
    simp

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  let B := PUnit.{u+1}
  let π : B → ℝ := fun _ => 1
  have hπ : ∀ b, 0 < π b := fun _ => zero_lt_one
  have hs : ∑ b, π b = 1 := by
    simp [π, B, Fintype.sum_unique]
  obtain ⟨n, T, H, hn, hT, htail⟩ :=
    @h B _ _ _ π hπ hs 1 zero_lt_one
  let idx : Fin (n + 1) → Fin n :=
    Fin.cases ⟨0, hn⟩ (fun i => i)
  have hidx (i : Fin n) : idx i.succ = i := by
    simp [idx]
  let P : Fin (n + 1) → B × Fin 1 → B × Fin 1 → ℝ :=
    fun r x y => ((H (idx r)).cycle T hT).kernel x y
  let E : Fin (n + 1) → B × Fin 1 → ℝ :=
    fun r z => (H (idx r)).energy (z.1, 0)
  have hp : ∀ i : Fin n, ∀ x y, 0 ≤ P i.succ x y := by
    intro i x y
    exact (Matrix.mem_rowStochastic_iff_sum.mp
      ((H (idx i.succ)).cycle T hT).stochastic).1 x y
  have he : ∀ i : Fin n, ∀ z,
      E i.succ z = (H i).energy (z.1, 0) := by
    intro i z
    simp only [E, hidx]
  have hk : ∀ i : Fin n, ∀ x a y b,
      P i.succ (x,a) (y,b) =
        if a = b then
          NormedSpace.exp (T • (H i).rates) (x, 0) (y, 0)
        else 0 := by
    intro i x a y b
    rw [if_pos (Subsingleton.elim a b)]
    rw [Subsingleton.elim a (0 : Fin 1),
      Subsingleton.elim b (0 : Fin 1)]
    simp only [P, hidx]
    rfl
  let z : B × Fin 1 := (PUnit.unit, 0)
  have hw := htail (Fin 1) P E hp he hk (fun _ => 0) z
  change Real.log (Fintype.card B : ℝ) + Real.log (π z.1) -
      (-1 : ℝ) - 0 ≤
    (List.ofFn (fun i : Fin n => i.succ)).foldr
      (beforeStage P E) (fun _ => -(0 : ℝ)) z at hw
  simp only [neg_zero] at hw
  rw [singleton_fold_zero P E] at hw
  norm_num [π, B, Real.log_one] at hw

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 1, 2, ?_⟩
  change (1 : ℝ) ≠ 2
  norm_num

def sourceRegistration :
    Registration arena.{u} (type_of% @exists_refresh_tail.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_refresh_tail.{u}, erased, erased_fails.{u}⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual erased erased_fails.{u}
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_refresh_tail.{u}) (Realization signature) Unit Unit where
  unitName := .str ``exists_refresh_tail "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨sourceRegistration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ η => η) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitRefresh
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg",
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitRefresh.ExistsRefreshTail

end
