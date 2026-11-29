import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel

/-! Order-discrepancy readouts of the transported kernel at the first probes and the flip. -/

namespace Reg.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel

open _root_.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

universe u v

noncomputable section

private def constantKernel (G : Type*) : G → G → ℝ := fun _ _ => 1

private theorem constant_isKernel (G : Type*) [Group G] : IsKernel (constantKernel G) where
  normalized := by simp [constantKernel]
  nonneg := by simp [constantKernel]
  symmetric := by simp [constantKernel]
  left := by simp [constantKernel]
  right := by simp [constantKernel]
  psd := by
    intro n x c
    simp only [constantKernel, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_self_nonneg _

private def deltaKernel {G : Type*} (x y : G) : ℝ := by
  classical
  exact if x = y then 1 else 0

private theorem delta_isKernel (G : Type*) [Group G] : IsKernel (@deltaKernel G) where
  normalized := by simp [deltaKernel]
  nonneg := by intro x y; by_cases h : x = y <;> simp [deltaKernel, h]
  symmetric := by
    intro x y
    by_cases h : x = y
    · subst y; simp [deltaKernel]
    · simp [deltaKernel, h, Ne.symm h]
  left := by
    intro z x y
    by_cases h : x = y
    · subst y; simp [deltaKernel]
    · have hn : z * x ≠ z * y := fun he => h (mul_left_cancel he)
      simp [deltaKernel, h, hn]
  right := by
    intro z x y
    by_cases h : x = y
    · subst y; simp [deltaKernel]
    · have hn : x * z ≠ y * z := fun he => h (mul_right_cancel he)
      simp [deltaKernel, h, hn]
  psd := by
    classical
    intro n x c
    let S := Finset.univ.image x
    let mask (a : G) (i : Fin n) := if x i = a then c i else 0
    have hterm (i j : Fin n) :
        c i * deltaKernel (x i) (x j) * c j = ∑ a ∈ S, mask a i * mask a j := by
      rw [Finset.sum_eq_single (x i)]
      · by_cases h : x i = x j
        · simp [mask, deltaKernel, h]
        · simp [mask, deltaKernel, h, Ne.symm h]
      · intro b _ hb
        simp [mask, Ne.symm hb]
      · intro hn
        exact (hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim
    calc
      _ = ∑ a ∈ S, ∑ i, ∑ j, mask a i * mask a j := by
        simp only [hterm]
        calc
          _ = ∑ i, ∑ a ∈ S, ∑ j, mask a i * mask a j :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm
      _ ≥ 0 := by
        apply Finset.sum_nonneg
        intro a _
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        exact mul_self_nonneg _

private abbrev probe (n : ℕ) : Wn n := first (Multiplicative.ofAdd (1 : ZMod n))

private theorem probes_noncommute : probe 0 * (_root_.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel.flip : W) ≠
    _root_.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel.flip * probe 0 := by
  decide

private theorem moment_dependence :
    IsKernel (constantKernel W) ∧ IsKernel (@deltaKernel W) ∧
    discrepancy (constantKernel W) (probe 0) flip ≠
      discrepancy deltaKernel (probe 0) flip := by
  refine ⟨constant_isKernel W, delta_isKernel W, ?_⟩
  norm_num [discrepancy, constantKernel, deltaKernel, probes_noncommute]

private abbrev simultaneousSignature : Signature.{u + 1, u, 0, u, 0} where
  Params := Σ A : Type u, CommGroup A
  State p := @SwapGroup p.1 p.2 → @SwapGroup p.1 p.2 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1 → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def simultaneousActual : Realization simultaneousSignature.{u} :=
  realize simultaneousSignature (fun _ p L e =>
    @discrepancy (@SwapGroup p.1 p.2) _ L (@first p.1 p.2 e) (@flip p.1 p.2))
    (fun e => nomatch e)

private def simultaneousRejected : Realization simultaneousSignature.{u} :=
  realize simultaneousSignature (fun _ _ _ _ => 2) (fun e => nomatch e)

private abbrev simultaneousArena : Arena where
  signature := simultaneousSignature.{u}
  Law R := ∀ {A : Type u} [inst : CommGroup A] {G : Type v} [Group G]
    {K : G → G → ℝ} (_hk : IsKernel K) (f : A →* G) (h : G),
    ∃ L : SwapGroup A → SwapGroup A → ℝ, IsKernel L ∧
      (RationalEntries K → RationalEntries L) ∧
      (∀ e : A, overlap L (first e) = overlap K (f e) ∧ contrast L (first e) flip = 0) ∧
      R.readout () ⟨A, inst⟩ L = (fun e : A => discrepancy K (f e) h)

private theorem simultaneous_rejected : ¬ simultaneousArena.{u, v}.Law simultaneousRejected := by
  intro h
  let f : ULift.{u} (Cyclic 0) →* ULift.{v} (Cyclic 0) := 1
  obtain ⟨L, _, _, _, hJ⟩ := h (constant_isKernel _) f 1
  have hAtOne := congrFun hJ 1
  change (2 : ℝ) = discrepancy (constantKernel _) _ _ at hAtOne
  norm_num [discrepancy, constantKernel] at hAtOne

private theorem simultaneous_dependence :
    ObservationalDependence simultaneousSignature.{u} simultaneousActual := by
  intro _
  let A := ULift.{u} (Cyclic 0)
  let e : A := ULift.up (Multiplicative.ofAdd (1 : ZMod 0))
  have hne : e ≠ 1 := by
    intro he
    have he' : (Multiplicative.ofAdd (1 : ZMod 0)) = 1 := congrArg ULift.down he
    exact (by decide : (Multiplicative.ofAdd (1 : ZMod 0)) ≠ 1) he'
  have hOrders : first e * (flip : SwapGroup A) ≠ (flip : SwapGroup A) * first e := by
    intro he
    have hLeft := congrArg (fun x : SwapGroup A => x.left.1) he
    change e * (swapAction A 1 (1 : A × A)).1 =
      1 * (swapAction A odd (e, 1)).1 at hLeft
    have hOdd : odd ≠ 1 := by decide
    exact hne (by simpa [swapAction, hOdd] using hLeft)
  refine ⟨⟨A, inferInstance⟩, constantKernel _, deltaKernel, ?_⟩
  intro hEq
  have hAtProbe := congrFun hEq e
  change discrepancy (constantKernel (SwapGroup A)) (first e) flip =
    discrepancy deltaKernel (first e) flip at hAtProbe
  norm_num [discrepancy, constantKernel, deltaKernel, hOrders] at hAtProbe

def simultaneousFamily :
    Registration simultaneousArena.{u, v} (type_of% @simultaneous_reduction.{u, v}) where
  actual := simultaneousActual
  bridge := Iff.rfl
  variation := ⟨@simultaneous_reduction.{u, v}, simultaneousRejected, simultaneous_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨simultaneousRejected, ?_, ?_, simultaneous_rejected⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := simultaneous_dependence

def simultaneousRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@simultaneous_reduction.{u, v}) (Realization simultaneousSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel.simultaneousUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel.simultaneousFamily
  realizationSource := none
  generated := false
  arena := .source ⟨simultaneousArena⟩
  objectArena := .source ⟨simultaneousArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source simultaneousArena ⟨simultaneousFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize simultaneousSignature (fun _ p L e =>
    @discrepancy (@SwapGroup p.1 p.2) _ L (@first p.1 p.2 e) (@flip p.1 p.2))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev cyclicSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => Wn n → Wn n → ℝ) (fun _ => ℝ)

private def cyclicActual : Realization cyclicSignature :=
  realize cyclicSignature (fun _ n L => discrepancy L (probe n) flip) (fun e => nomatch e)

private def cyclicRejected : Realization cyclicSignature :=
  realize cyclicSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev cyclicArena : Arena where
  signature := cyclicSignature
  Law R := ∀ {G : Type u} [Group G] {K : G → G → ℝ} (_hk : IsKernel K)
    (g h : G) (n : ℕ) (_hn : g ^ n = 1),
    ∃ L : Wn n → Wn n → ℝ, IsKernel L ∧ (RationalEntries K → RationalEntries L) ∧
      overlap L (probe n) = overlap K g ∧ contrast L (probe n) flip = 0 ∧
      R.readout () n L = discrepancy K g h

private theorem cyclic_rejected : ¬ cyclicArena.{u}.Law cyclicRejected := by
  intro h
  obtain ⟨L, hL, hrat, ht, hd, hJ⟩ := h (constant_isKernel (ULift.{u} (Multiplicative (ZMod 2))))
    1 1 0 (by simp)
  change (2 : ℝ) = discrepancy (constantKernel _) 1 1 at hJ
  norm_num [discrepancy, constantKernel] at hJ

def cyclicFamily : Registration cyclicArena.{u} (type_of% @fixed_cyclic_reduction.{u}) where
  actual := cyclicActual
  bridge := Iff.rfl
  variation := ⟨@fixed_cyclic_reduction.{u}, cyclicRejected, cyclic_rejected⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity cyclicArena.Law cyclicActual
      cyclicRejected cyclic_rejected
  dependence := fun _ => ⟨0, constantKernel W, deltaKernel, moment_dependence.2.2⟩

def cyclicRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_cyclic_reduction.{u}) (Realization cyclicSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel.cyclicUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel.cyclicFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cyclicArena⟩
  objectArena := .source ⟨cyclicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cyclicArena ⟨cyclicFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cyclicSignature (fun _ n L => discrepancy L
    (first (Multiplicative.ofAdd (1 : ZMod n))) flip) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev cyclicProjectionArena : Arena where
  signature := cyclicSignature
  Law R := ∀ (n : ℕ) (t J : ℝ),
    List.TFAE [
      ∃ (G : Type u) (_ : Group G) (K : G → G → ℝ) (g h : G),
        IsKernel K ∧ g ^ n = 1 ∧ overlap K g = t ∧ discrepancy K g h = J,
      ∃ (G : Type u) (_ : Group G) (K : G → G → ℝ) (g h : G),
        IsKernel K ∧ orderOf g = n ∧ overlap K g = t ∧ discrepancy K g h = J,
      ∃ L : Wn n → Wn n → ℝ, IsKernel L ∧ overlap L (probe n) = t ∧
        contrast L (probe n) flip = 0 ∧ R.readout () n L = J]

private theorem cyclicProjection_rejected : ¬ cyclicProjectionArena.{u}.Law cyclicRejected := by
  intro h
  have hSource : ∃ (G : Type u) (_ : Group G) (K : G → G → ℝ) (g h : G),
      IsKernel K ∧ g ^ (0 : ℕ) = 1 ∧ overlap K g = 1 ∧ discrepancy K g h = 0 := by
    refine ⟨ULift.{u} W, inferInstance, constantKernel _, 1, 1, constant_isKernel _,
      pow_zero _, rfl, ?_⟩
    norm_num [discrepancy, constantKernel]
  obtain ⟨L, _, _, _, hJ⟩ := ((h 0 1 0).out 1 3).mp hSource
  change (2 : ℝ) = 0 at hJ
  norm_num at hJ

def cyclicProjectionFamily :
    Registration cyclicProjectionArena.{u} (type_of% @attainable_cyclic_tfae.{u}) where
  actual := cyclicActual
  bridge := Iff.rfl
  variation := ⟨@attainable_cyclic_tfae.{u}, cyclicRejected, cyclicProjection_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity cyclicProjectionArena.Law
    cyclicActual cyclicRejected cyclicProjection_rejected
  dependence := fun _ => ⟨0, constantKernel W, deltaKernel, moment_dependence.2.2⟩

def cyclicProjectionRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attainable_cyclic_tfae.{u}) (Realization cyclicSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel.cyclicProjectionUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel.cyclicProjectionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cyclicProjectionArena⟩
  objectArena := .source ⟨cyclicProjectionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cyclicProjectionArena ⟨cyclicProjectionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cyclicSignature (fun _ n L => discrepancy L
    (first (Multiplicative.ofAdd (1 : ZMod n))) flip) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "fn", "arg",
        "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev fixedSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => W → W → ℝ) (fun _ => ℝ)

private def fixedActual : Realization fixedSignature :=
  realize fixedSignature (fun _ _ L => discrepancy L (probe 0) flip) (fun e => nomatch e)

private def fixedRejected : Realization fixedSignature :=
  realize fixedSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev fixedArena : Arena where
  signature := fixedSignature
  Law R := ∀ t J : ℝ, Attainable.{u} t J ↔ ∃ L : W → W → ℝ, IsKernel L ∧
      overlap L (probe 0) = t ∧ contrast L (probe 0) flip = 0 ∧ R.readout () () L = J

private theorem fixed_rejected : ¬ fixedArena.{u}.Law fixedRejected := by
  intro h
  have hSource : Attainable.{u} 1 0 := by
    refine ⟨ULift.{u} W, inferInstance, constantKernel _, 1, 1, constant_isKernel _, rfl, ?_⟩
    norm_num [discrepancy, constantKernel]
  obtain ⟨L, hL, ht, hd, hJ⟩ := (h 1 0).mp hSource
  change (2 : ℝ) = 0 at hJ
  norm_num at hJ

def fixedFamily : Registration fixedArena.{u} (type_of% @attainable_iff_fixed.{u}) where
  actual := fixedActual
  bridge := Iff.rfl
  variation := ⟨@attainable_iff_fixed.{u}, fixedRejected, fixed_rejected⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity fixedArena.Law fixedActual fixedRejected fixed_rejected
  dependence := fun _ => ⟨(), constantKernel W, deltaKernel, moment_dependence.2.2⟩

def fixedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attainable_iff_fixed.{u}) (Realization fixedSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel.fixedUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel.fixedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fixedArena⟩
  objectArena := .source ⟨fixedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fixedArena ⟨fixedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fixedSignature (fun _ _ L =>
    discrepancy L (first (Multiplicative.ofAdd (1 : ZMod 0))) flip) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel
