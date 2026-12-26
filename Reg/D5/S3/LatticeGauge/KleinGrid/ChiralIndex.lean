import D5.S3.LatticeGauge.KleinGrid.ChiralIndex
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the data that determine the index and of the trace that computes it. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LatticeGauge.KleinGrid.ChiralIndex

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open _root_.D5.S3.LatticeGauge.KleinGrid.GaugeForm
open _root_.D5.S3.LatticeGauge.KleinGrid.ChiralIndex
open Finset

universe u v

/-- The weight with the constant real value `c` on all edges of `K_{n,m}`. -/
private def constWeight (n m : ℕ) (c : ℝ) : KleinWeight n m where
  hor _ _ := c
  ver _ _ := c
  hor_t _ _ := rfl
  ver_t _ _ := rfl
  hor_g _ _ := (Complex.conj_ofReal c).symm
  ver_g _ _ := rfl

/-- The constant function `1` on `K_{n,m}`. -/
private def constOne (n m : ℕ) : kleinSpace n m 1 1 :=
  ⟨fun _ _ => 1, fun _ _ => (one_mul 1).symm, fun _ _ => (one_mul 1).symm⟩

set_option linter.checkUnivs false in
/-- A vector space, as a parameter of the observation. -/
private abbrev SpaceData := Σ K : Type u, Σ V : Type v, Σ _ : Field K, Σ _ : AddCommGroup V,
  Module K V

private abbrev Operators (p : SpaceData.{u, v}) : Type v :=
  letI := p.2.2.1
  letI := p.2.2.2.1
  letI := p.2.2.2.2
  Module.End p.1 p.2.1

/-- The dimension of the space of vectors of parity `1`. -/
private noncomputable def evenDim (p : SpaceData.{u, v}) (P : Operators p) : ℕ :=
  letI := p.2.2.1
  letI := p.2.2.2.1
  letI := p.2.2.2.2
  Module.finrank p.1 (Module.End.eigenspace P 1)

/-- A complex inner product space with an operator. -/
private abbrev NormedOperatorData := Σ V : Type v, Σ _ : NormedAddCommGroup V,
  Σ _ : InnerProductSpace ℂ V, Module.End ℂ V

/-- The operators on the kernel. -/
private abbrev KernelOperators (p : NormedOperatorData.{v}) : Type v :=
  letI := p.2.1
  letI := p.2.2.1
  Module.End ℂ (LinearMap.ker p.2.2.2)

private noncomputable def kernelTrace (p : NormedOperatorData.{v}) (T : KernelOperators p) : ℂ :=
  letI := p.2.1
  letI := p.2.2.1
  LinearMap.trace ℂ (LinearMap.ker p.2.2.2) T

namespace IndexOddOperator

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (SpaceData.{u, v}) (fun p => Operators p) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u, v} :=
  realize signature (fun _ p P => evenDim p P) (fun e => nomatch e)

/-- The dimension of the space of vectors of parity `1` is replaced by one. -/
private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {K : Type u} {V : Type v} [i : Field K] [j : AddCommGroup V] [k : Module K V]
    [FiniteDimensional K V] (D P : Module.End K V) (h : D * P = -(P * D)),
    (plusToMinus D P h).index =
      (R.readout () ⟨K, V, i, j, k⟩ P : ℤ) - Module.finrank K (P.eigenspace (-1)) ∧
    ((2 : K) ≠ 0 → P * P = 1 →
      (∃ hN : ∀ x ∈ ⨆ j : ℕ, LinearMap.ker (D ^ j), P x ∈ ⨆ j : ℕ, LinearMap.ker (D ^ j),
        LinearMap.trace K _ (P.restrict hN) = ((plusToMinus D P h).index : K)) ∧
      (LinearMap.ker D = LinearMap.ker (D ^ 2) →
        ∃ hN : ∀ x ∈ LinearMap.ker D, P x ∈ LinearMap.ker D,
          LinearMap.trace K _ (P.restrict hN) = ((plusToMinus D P h).index : K)))

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h := (law (K := ULift.{u} ℚ) (V := PUnit.{v + 1}) 0 0 (by simp)).1
  rw [LinearMap.index_eq_of_finiteDimensional] at h
  simp [rejected, realize, Module.finrank_zero_of_subsingleton] at h

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  refine ⟨⟨ULift.{u} ℚ, ULift.{v} ℚ, inferInstance, inferInstance, inferInstance⟩,
    (1 : Module.End (ULift.{u} ℚ) (ULift.{v} ℚ)), (0 : Module.End (ULift.{u} ℚ) (ULift.{v} ℚ)), ?_⟩
  change Module.finrank (ULift.{u} ℚ)
      (Module.End.eigenspace (1 : Module.End (ULift.{u} ℚ) (ULift.{v} ℚ)) 1) ≠
    Module.finrank (ULift.{u} ℚ)
      (Module.End.eigenspace (0 : Module.End (ULift.{u} ℚ) (ULift.{v} ℚ)) 1)
  have : FiniteDimensional (ULift.{u} ℚ) (ULift.{v} ℚ) := FiniteDimensional.of_finrank_eq_succ
    (n := 0) (finrank_eq_one (ULift.up 1) (by simp [ULift.ext_iff]) fun w =>
      ⟨ULift.up w.down, by ext; simp⟩)
  have h1 : Module.End.eigenspace (1 : Module.End (ULift.{u} ℚ) (ULift.{v} ℚ)) 1 = ⊤ := by
    ext x
    simp
  have h2 : Module.End.eigenspace (0 : Module.End (ULift.{u} ℚ) (ULift.{v} ℚ)) 1 = ⊥ := by
    ext x
    rw [Module.End.mem_eigenspace_iff, LinearMap.zero_apply, one_smul, Submodule.mem_bot, eq_comm]
  rw [h1, h2, finrank_top, finrank_bot]
  exact Module.finrank_pos.ne'

noncomputable def source : Registration arena.{u, v} (type_of% @index_odd_operator.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@index_odd_operator.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@index_odd_operator.{u, v})
    (Realization signature.{u, v}) Unit Unit where
  unitName := .str ``index_odd_operator "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p P => evenDim p P) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.ChiralIndex
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IndexOddOperator

namespace IndexNormalOperator

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (NormedOperatorData.{v}) (fun p => KernelOperators p) (fun _ => ℂ)

private noncomputable def actual : Realization signature.{v} :=
  realize signature (fun _ p T => kernelTrace p T) (fun e => nomatch e)

private lemma trace_one_ne_trace_zero (W : Type v) [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W] :
    LinearMap.trace ℂ W 1 ≠ LinearMap.trace ℂ W 0 := by
  rw [LinearMap.trace_one, map_zero]
  exact_mod_cast (Module.finrank_pos (R := ℂ) (M := W)).ne'

/-- The trace on the kernel is replaced by one. -/
private def rejected : Realization signature.{v} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{v}
  Law R := ∀ {V : Type v} [i : NormedAddCommGroup V] [j : InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (D P : Module.End ℂ V)
    (_ : LinearMap.adjoint D * D = D * LinearMap.adjoint D) (_ : P * P = 1)
    (h : D * P = -(P * D)),
    ∃ hN : ∀ x ∈ LinearMap.ker D, P x ∈ LinearMap.ker D,
      R.readout () ⟨V, i, j, D⟩ (P.restrict hN) = ((plusToMinus D P h).index : ℂ)

private theorem rejected_fails : ¬ arena.{v}.Law rejected := by
  intro law
  obtain ⟨_, h⟩ := law (V := EuclideanSpace ℂ PEmpty.{v + 1}) 0 1 (by simp) (by simp) (by simp)
  rw [LinearMap.index_eq_of_finiteDimensional] at h
  simp [rejected, realize, Module.finrank_zero_of_subsingleton] at h

private theorem dependence : ObservationalDependence signature.{v} actual := by
  intro _
  refine ⟨⟨EuclideanSpace ℂ PUnit.{v + 1}, inferInstance, inferInstance, 0⟩,
    (1 : Module.End ℂ (LinearMap.ker (0 : Module.End ℂ (EuclideanSpace ℂ PUnit.{v + 1})))),
    (0 : Module.End ℂ (LinearMap.ker (0 : Module.End ℂ (EuclideanSpace ℂ PUnit.{v + 1})))), ?_⟩
  have : Nontrivial (LinearMap.ker (0 : Module.End ℂ (EuclideanSpace ℂ PUnit.{v + 1}))) := by
    rw [LinearMap.ker_zero]
    exact Submodule.topEquiv.toEquiv.nontrivial
  exact trace_one_ne_trace_zero _

noncomputable def source : Registration arena.{v} (type_of% @index_normal_operator.{v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@index_normal_operator.{v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@index_normal_operator.{v})
    (Realization signature.{v}) Unit Unit where
  unitName := .str ``index_normal_operator "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{v}⟩
  objectArena := .source ⟨arena.{v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{v} ⟨source.{v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p T => kernelTrace p T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.ChiralIndex
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IndexNormalOperator

namespace GraphIndex

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ V : Type u, Fintype V) (fun p => p.1 → Bool) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ ⟨_, _⟩ c => (univ.filter fun p => c p = true).card) (fun e => nomatch e)

/-- The number of black vertices is replaced by zero. -/
private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {E : Type v} [i : Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (c : V → Bool) (_ : ∀ e, c (src e) ≠ c (tgt e)) (w w' : E → ℂ),
    graphHop src tgt w w' * colourParity c = -(colourParity c * graphHop src tgt w w') ∧
    ∀ h : graphHop src tgt w w' * colourParity c = -(colourParity c * graphHop src tgt w w'),
      (plusToMinus _ _ h).index =
        (R.readout () ⟨V, i⟩ c : ℤ) - (univ.filter fun p => c p = false).card ∧
      4 * (plusToMinus _ _ h).index =
        (∑ p ∈ univ.filter (fun p => c p = true), (4 - (edgeDegree src tgt p : ℤ))) -
          ∑ p ∈ univ.filter (fun p => c p = false), (4 - (edgeDegree src tgt p : ℤ))

private theorem rejected_fails : ¬ arena.{u, v}.Law rejected := by
  intro law
  have h1 := graph_index (V := PUnit.{u + 1}) (E := PEmpty.{v + 1}) (fun e => e.elim)
    (fun e => e.elim) (fun _ => true) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
  have h := law (V := PUnit.{u + 1}) (E := PEmpty.{v + 1}) (fun e => e.elim) (fun e => e.elim)
    (fun _ => true) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
  have h2 := (h.2 h1.1).1.symm.trans (h1.2 h1.1).1
  simp [rejected, realize] at h2

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance⟩, fun _ => true, fun _ => false, ?_⟩
  simp [actual, realize]

noncomputable def source : Registration arena.{u, v} (type_of% @graph_index.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@graph_index.{u, v}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@graph_index.{u, v})
    (Realization signature.{u}) Unit Unit where
  unitName := .str ``graph_index "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ⟨_, _⟩ c =>
      (univ.filter fun p => c p = true).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.ChiralIndex
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "fn", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GraphIndex

namespace GridIndex

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, ℕ) (fun p => KleinWeight p.1 p.2) (fun p => Module.End ℂ (kleinSpace p.1 p.2 1 1))

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ s => s.D) (fun e => nomatch e)

/-- The first occurrence of the operator is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} [NeZero n] [NeZero m] (hn : Even n) (hm : Even m),
    (∀ s : KleinWeight n m, R.readout () ⟨n, m⟩ s * kleinParity hn hm = -(kleinParity hn hm * s.D) ∧
      ∀ h : s.D * kleinParity hn hm = -(kleinParity hn hm * s.D),
        (plusToMinus s.D (kleinParity hn hm) h).index = 0) ∧
    ∀ s : TorusWeight n m, s.D * torusParity hn hm = -(torusParity hn hm * s.D) ∧
      ∀ h : s.D * torusParity hn hm = -(torusParity hn hm * s.D),
        (plusToMinus s.D (torusParity hn hm) h).index = 0

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := ((law (n := 2) (m := 2) (by decide) (by decide)).1 (constWeight 2 2 1)).1
  have h1 := congrFun (congrFun (congrArg Subtype.val (LinearMap.congr_fun h (constOne 2 2))) 0) 0
  norm_num [rejected, realize, constWeight, constOne, kleinParity, KleinWeight.op, hop] at h1

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, 2⟩, constWeight 2 2 1, constWeight 2 2 0, fun h => ?_⟩
  have h1 := congrFun (congrFun (congrArg Subtype.val (LinearMap.congr_fun h (constOne 2 2))) 0) 0
  norm_num [actual, realize, constWeight, constOne, KleinWeight.op, hop] at h1

noncomputable def source : Registration arena (type_of% @grid_index) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@grid_index, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@grid_index)
    (Realization signature) Unit Unit where
  unitName := .str ``grid_index "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ s => s.D) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.ChiralIndex
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GridIndex

end Reg.D5.S3.LatticeGauge.KleinGrid.ChiralIndex
