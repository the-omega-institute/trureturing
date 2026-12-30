import D5.S3.StatisticalMechanics.OneBitTransport
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Source registrations for the public results of `OneBitTransport`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S3.StatisticalMechanics.OneBitTransport.LiftedKernelStochastic

open _root_.D5.S3.StatisticalMechanics.OneBitTransport
open _root_.D5.S3.StatisticalMechanics.OneBitImprovement
open _root_.D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators Matrix.Norms.Operator

universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    ℕ
    (fun L => Fin L → ℝ)
    (fun L => Fin L → ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ t => t)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature
    (fun _ _ t => -t)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {B : Type u} [Fintype B] [DecidableEq B]
    [Nonempty B] {L : ℕ} (s : Fin L → ℕ)
    (_hs : ∀ r, 0 < s r)
    (g : ∀ r, Generator (B × Fin (s r)))
    (t : Fin L → ℝ) (_ht : ∀ r, 0 ≤ t r) (r : Fin L),
    Matrix.of (liftedKernel s g (R.readout () L t) r) ∈
      Matrix.rowStochastic ℝ (B × Joint s)

/-- The identity observation distinguishes two admissible time vectors. -/
private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨1, (fun _ => 0), (fun _ => 1), ?_⟩
  intro he
  have h := congrFun he (0 : Fin 1)
  change (0 : ℝ) = 1 at h
  exact zero_ne_one h

private abbrev Alphabet := ULift.{u} Bool

private abbrev Local := Alphabet.{u} × Fin 1

private def Q : Matrix Local.{u} Local.{u} ℝ :=
  Matrix.of fun x y => 1 - if x = y then 2 else 0

private def G : Generator Local.{u} where
  rates := Q
  energy := fun _ => 0
  offDiagonal_nonneg := by
    intro x y hxy
    simp [Q, hxy]
  rowSum_zero := by
    intro x
    simp [Q, Finset.sum_sub_distrib, Local, Alphabet,
      Fintype.card_prod]
  balance := by
    intro x y
    simp [Q, eq_comm]

private abbrev sizes : Fin 1 → ℕ := fun _ => 1

open NormedSpace

private theorem exponential_not_nonneg
    (x y : Local.{u}) (hxy : x ≠ y) :
    ¬ ∀ a : ℝ, 0 ≤ NormedSpace.exp (a • Q.{u}) x y := by
  intro hall

  let ev : Matrix Local.{u} Local.{u} ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => A x y
      map_add' := by
        intro A B
        rfl
      map_smul' := by
        intro c A
        rfl }

  let e : Matrix Local.{u} Local.{u} ℝ →L[ℝ] ℝ :=
    ev.toContinuousLinearMap

  let M : ℝ → Matrix Local.{u} Local.{u} ℝ :=
    fun a => NormedSpace.exp (a • Q.{u})

  let F : ℝ → ℝ := fun a => e (M a)

  have hd : HasDerivAt M Q.{u} (0 : ℝ) := by
    dsimp only [M]
    simpa only [zero_smul, NormedSpace.exp_zero,
      one_mul, mul_one] using
      (hasDerivAt_exp_smul_const Q.{u} (0 : ℝ))

  have hev : HasFDerivAt e e (M 0) :=
    e.hasFDerivAt

  have hd' : HasDerivAt F (e Q.{u}) (0 : ℝ) := by
    change HasDerivAt (e ∘ M) (e Q.{u}) (0 : ℝ)
    exact hev.comp_hasDerivAt (0 : ℝ) hd

  have hz : F 0 = 0 := by
    change NormedSpace.exp ((0 : ℝ) • Q.{u}) x y = 0
    rw [zero_smul, NormedSpace.exp_zero,
      Matrix.one_apply, if_neg hxy]

  have hm : IsLocalMin F 0 := by
    exact Filter.Eventually.of_forall
      (fun a => hz.le.trans (show 0 ≤ F a from hall a))

  have he : e Q.{u} = 0 :=
    hm.hasDerivAt_eq_zero hd'

  change Q.{u} x y = 0 at he
  norm_num [Q, hxy] at he

/-- With one memory coordinate, its inactive-coordinate condition
is vacuous, so the lifted entry is the original exponential entry. -/
private theorem entry_nonneg
    (x y : Local.{u}) (a : ℝ)
    (ha : Matrix.of
      (liftedKernel sizes (fun _ => G.{u})
        (fun _ => a) 0) ∈
      Matrix.rowStochastic ℝ (Alphabet.{u} × Joint sizes)) :
    0 ≤ NormedSpace.exp (a • Q.{u}) x y := by
  let X : Alphabet.{u} × Joint sizes :=
    (x.1, fun _ => x.2)
  let Y : Alphabet.{u} × Joint sizes :=
    (y.1, fun _ => y.2)
  have hi : ∀ j : Fin 1, j ≠ 0 → X.2 j = Y.2 j := by
    intro j hj
    exact (hj (Subsingleton.elim _ _)).elim
  have hn :=
    (Matrix.mem_rowStochastic_iff_sum.mp ha).1 X Y
  change 0 ≤ liftedKernel sizes (fun _ => G.{u})
    (fun _ => a) 0 X Y at hn
  unfold liftedKernel at hn
  rw [if_pos hi] at hn
  exact hn

/-- Reversing the observed time would force nonnegative transition
entries at every negative time as well as every positive time. -/
private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  let x : Local.{u} := (⟨false⟩, 0)
  let y : Local.{u} := (⟨true⟩, 0)
  have hxy : x ≠ y := by
    simp [x, y]
  apply exponential_not_nonneg x y hxy
  intro a
  apply entry_nonneg x y a
  rcases le_total (0 : ℝ) a with ha | ha
  · exact liftedKernel_stochastic
      (B := Alphabet.{u}) sizes
      (fun _ => Nat.zero_lt_one)
      (fun _ => G.{u})
      (fun _ => a)
      (fun _ => ha) 0
  · have hn := h (B := Alphabet.{u}) (L := 1)
      sizes
      (fun _ => Nat.zero_lt_one)
      (fun _ => G.{u})
      (fun _ => -a)
      (fun _ => neg_nonneg.mpr ha) 0
    change Matrix.of
      (liftedKernel sizes (fun _ => G.{u})
        (fun _ => - -a) 0) ∈
      Matrix.rowStochastic ℝ
        (Alphabet.{u} × Joint sizes) at hn
    simpa only [neg_neg] using hn

def sourceRegistration :
    Registration arena.{u}
      (type_of% @liftedKernel_stochastic.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@liftedKernel_stochastic.{u}, erased, erased_fails.{u}⟩
  sensitivity :=
    _root_.Reg.Support.UniverseSingleReadout.sensitivity
      arena.{u}.Law actual erased erased_fails.{u}
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@liftedKernel_stochastic.{u})
      (Realization signature) Unit Unit where
  unitName := .str ``liftedKernel_stochastic "__information_unit"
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
    (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitTransport
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitTransport.LiftedKernelStochastic

namespace Reg.D5.S3.StatisticalMechanics.OneBitTransport.BellmanLeFoldrOfFn

open _root_.D5.S3.StatisticalMechanics.OneBitImprovement
open _root_.D5.S3.StatisticalMechanics.OneBitTransport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u v

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Type u) (fun X => ℕ → X → ℝ) (fun X => X → ℝ)

private def actual : Realization signature.{u} :=
  realize signature
    (fun _ _ V => V 0)
    (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature
    (fun _ _ _ _ => (1 : ℝ))
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {X : Type u} {Stage : Type v} [Fintype X]
    {n : ℕ} (P : Stage → X → X → ℝ) (E : Stage → X → ℝ)
    (f : Fin n → Stage) (V : ℕ → X → ℝ)
    (_hp : ∀ i : Fin n, ∀ x y, 0 ≤ P (f i) x y)
    (_hV : ∀ i : Fin n, ∀ x,
      V i.val x ≤ beforeStage P E (f i) (V (i.val + 1)) x),
    R.readout () X V ≤
      (List.ofFn f).foldr (beforeStage P E) (V n)

private theorem erased_fails : ¬ arena.{u,v}.Law erased := by
  intro h
  let X := PUnit.{u+1}
  let Stage := PUnit.{v+1}
  let P : Stage → X → X → ℝ := fun _ _ _ => 1
  let E : Stage → X → ℝ := fun _ _ => 0
  let f : Fin 1 → Stage := fun _ => PUnit.unit
  let V : ℕ → X → ℝ := fun _ _ => 0
  have hp : ∀ i : Fin 1, ∀ x y, 0 ≤ P (f i) x y := by
    intro i x y
    exact zero_le_one
  have hV : ∀ i : Fin 1, ∀ x,
      V i.val x ≤ beforeStage P E (f i) (V (i.val + 1)) x := by
    intro i x
    simp [V, beforeStage, E]
  have he := @h X Stage _ 1 P E f V hp hV
  have hx := he PUnit.unit
  change (1 : ℝ) ≤
    (List.ofFn f).foldr (beforeStage P E) (V 1) PUnit.unit at hx
  simp [List.ofFn_succ, List.ofFn_zero, List.foldr_cons,
    List.foldr_nil, beforeStage, V, E] at hx
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) hx

private theorem dependence :
    ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨PUnit.{u+1},
    (fun _ _ => (0 : ℝ)), (fun _ _ => (1 : ℝ)), ?_⟩
  intro he
  have hx := congrFun he PUnit.unit
  change (0 : ℝ) = 1 at hx
  exact zero_ne_one hx

def sourceRegistration :
    Registration arena.{u,v}
      (type_of% @bellman_le_foldr_ofFn.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@bellman_le_foldr_ofFn.{u,v}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@bellman_le_foldr_ofFn.{u,v})
      (Realization signature.{u}) Unit Unit where
  unitName := .str ``bellman_le_foldr_ofFn "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceRegistration.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ V => V 0)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitTransport
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitTransport.BellmanLeFoldrOfFn

namespace Reg.D5.S3.StatisticalMechanics.OneBitTransport.WorkFromRows

open _root_.D5.S3.StatisticalMechanics.OneBitImprovement
open _root_.D5.S3.StatisticalMechanics.OneBitTransport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit
open scoped BigOperators

universe u v w

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Type u) (fun B => B → ℝ) (fun B => B → ℝ)

private def actual : Realization signature.{u} :=
  realize signature
    (fun _ _ gain => gain)
    (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature
    (fun _ _ _ => fun _ => (0 : ℝ))
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law A :=
    ∀ {B : Type u} {R : Type v} {S : Type w}
      [Fintype B] [DecidableEq B] [Fintype R]
      (P : S → B × R → B × R → ℝ) (E : S → B × R → ℝ)
      (hp : ∀ r x y, 0 ≤ P r x y)
      (hs : ∀ r x, ∑ y, P r x y = 1)
      (rs : List S) (u : R → ℝ)
      (hu : ∀ v, 0 ≤ u v) (hu' : ∑ v, u v = 1)
      (penalty : R → ℝ) (hpen : ∀ v, 0 ≤ penalty v)
      (hstart : ∑ v, u v * penalty v = 0)
      (L gain : B → ℝ)
      (hrow : ∀ b v,
        L b - penalty v + gain b ≤
          rs.foldr (beforeStage P E) (fun z => -penalty z.2) (b, v))
      {J : ℕ} (input : Fin J → B),
      (∑ j, L (input j)) +
        (∑ j, (A.readout () B gain) (input j)) ≤
          ((List.ofFn input).foldl
            (segmentStep P E rs) (u, (0 : ℝ))).2

/-- One genuine stage and one tape symbol. The backward continuation
and the work accumulated by the forward folds both evaluate to zero. -/
private theorem erased_fails : ¬ arena.{u,v,w}.Law erased := by
  intro h
  let B := PUnit.{u+1}
  let R := PUnit.{v+1}
  let S := PUnit.{w+1}
  let P : S → B × R → B × R → ℝ := fun _ _ _ => 1
  let E : S → B × R → ℝ := fun _ _ => 0
  let rs : List S := [PUnit.unit]
  let μ : R → ℝ := fun _ => 1
  let penalty : R → ℝ := fun _ => 0
  let L : B → ℝ := fun _ => 1
  let gain : B → ℝ := fun _ => -1
  let input : Fin 1 → B := fun _ => PUnit.unit

  have hp : ∀ r x y, 0 ≤ P r x y := by
    intro r x y
    exact zero_le_one

  have hs : ∀ r x, ∑ y, P r x y = 1 := by
    intro r x
    simp [P, B, R]

  have hu : ∀ v, 0 ≤ μ v := by
    intro v
    exact zero_le_one

  have hu' : ∑ v, μ v = 1 := by
    simp [μ, R]

  have hpen : ∀ v, 0 ≤ penalty v := by
    intro v
    exact le_rfl

  have hstart : ∑ v, μ v * penalty v = 0 := by
    simp [penalty]

  have hback : ∀ b v,
      rs.foldr (beforeStage P E) (fun z => -penalty z.2) (b, v) =
        (0 : ℝ) := by
    intro b v
    simp [rs, beforeStage, E, penalty]

  have hrow : ∀ b v,
      L b - penalty v + gain b ≤
        rs.foldr (beforeStage P E) (fun z => -penalty z.2) (b, v) := by
    intro b v
    rw [hback b v]
    norm_num [L, penalty, gain]

  have hstage (acc : (B × R → ℝ) × ℝ) :
      (rs.foldl (refreshStageStep P E) acc).2 = acc.2 := by
    simp [rs, refreshStageStep, E]

  have hsegment (acc : (R → ℝ) × ℝ) (b : B) :
      (segmentStep P E rs acc b).2 = acc.2 := by
    change
      (rs.foldl (refreshStageStep P E)
        ((fun z : B × R =>
          if z.1 = b then acc.1 z.2 else 0), acc.2)).2 = acc.2
    exact hstage _

  have hforward :
      ((List.ofFn input).foldl
        (segmentStep P E rs) (μ, (0 : ℝ))).2 = 0 := by
    rw [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
    exact hsegment _ _

  have he := @h B R S
    inferInstance inferInstance inferInstance
    P E hp hs rs μ hu hu' penalty hpen hstart
    L gain hrow 1 input

  change
    (∑ j : Fin 1, L (input j)) +
      (∑ _j : Fin 1, (0 : ℝ)) ≤
        ((List.ofFn input).foldl
          (segmentStep P E rs) (μ, (0 : ℝ))).2 at he
  rw [hforward] at he
  norm_num [L, Fintype.sum_unique] at he

private theorem dependence :
    ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨PUnit.{u+1},
    (fun _ => (0 : ℝ)), (fun _ => (1 : ℝ)), ?_⟩
  change
    (fun _ : PUnit.{u+1} => (0 : ℝ)) ≠
      (fun _ : PUnit.{u+1} => (1 : ℝ))
  intro he
  exact zero_ne_one (congrFun he PUnit.unit)

def sourceRegistration :
    Registration arena.{u,v,w}
      (type_of%
        @_root_.D5.S3.StatisticalMechanics.OneBitTransport.work_from_rows.{u,v,w})
    where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨
    @_root_.D5.S3.StatisticalMechanics.OneBitTransport.work_from_rows.{u,v,w},
    erased,
    erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.D5.S3.StatisticalMechanics.OneBitTransport.work_from_rows.{u,v,w})
      (Realization signature.{u}) Unit Unit where
  unitName := .str ``work_from_rows "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w}
    ⟨sourceRegistration.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ _ gain => gain) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.OneBitTransport
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Traverse all 22 binders, then select the gain function
      -- inside the second summand of the conclusion.
      path := #[
        "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body",
        "fn", "arg", "arg", "arg", "body", "fn"]
      stateBinder := 18
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.OneBitTransport.WorkFromRows

end
