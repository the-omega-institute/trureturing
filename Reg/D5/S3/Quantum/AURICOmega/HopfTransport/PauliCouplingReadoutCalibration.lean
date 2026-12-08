import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration

set_option autoImplicit false
noncomputable section

open Finset Convexity
open _root_.D5.S3.TotalVariation.Pinsker (totalVariation)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration

abbrev calibrationSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def calibrationActual : Realization calibrationSignature :=
  realize calibrationSignature (fun _ _ δ => min 1 (9 / 8 * δ)) (fun e => nomatch e)

def calibrationRejected : Realization calibrationSignature :=
  realize calibrationSignature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev calibrationArena : Arena where
  signature := calibrationSignature
  Law model := ∀ (δ : ℝ) (_ : 0 ≤ δ),
    let largest := model.readout () () δ
    (∀ (p r q : Fin 4 → ℝ) (m n : JointTable), (∑ i, p i) = 1 →
      HasMarginals p r m → HasMarginals p r n →
      (∀ k, xorWeight m k = q k) → (∀ k, xorWeight n k = q k) →
      (∀ k, |coefficient m (index k) - coefficient n (index k)| ≤ δ) →
      totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) ≤ largest) ∧
    ∃ m n : JointTable,
      (∑ i, commonLaw i) = 1 ∧ HasMarginals commonLaw commonLaw m ∧
      HasMarginals commonLaw commonLaw n ∧
      (∀ k, xorWeight m k = commonLaw k) ∧ (∀ k, xorWeight n k = commonLaw k) ∧
      (∀ k, |coefficient m (index k) - coefficient n (index k)| ≤ δ) ∧
      totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) = largest

private theorem calibrationRejectedLaw : ¬ calibrationArena.Law calibrationRejected := by
  intro h
  obtain ⟨m, n, _, _, _, _, _, _, hmn⟩ := (h 0 le_rfl).2
  change totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2)
    (fun i => n i.1 i.2) = -1 at hmn
  have hnonneg : 0 ≤ totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2)
      (fun i => n i.1 i.2) := by
    unfold totalVariation
    positivity
  linarith only [hmn, hnonneg]

private theorem calibrationDependence :
    ObservationalDependence calibrationSignature calibrationActual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change min (1 : ℝ) (9 / 8 * 0) ≠ min (1 : ℝ) (9 / 8 * 1)
  norm_num [min_def]

def calibrationSource : Registration calibrationArena (type_of% @fixed_readout_sharp) where
  actual := calibrationActual
  bridge := Iff.rfl
  variation := ⟨@fixed_readout_sharp, calibrationRejected, calibrationRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity calibrationArena.Law
    calibrationActual calibrationRejected calibrationRejectedLaw
  dependence := calibrationDependence

def calibrationRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@fixed_readout_sharp) (Realization calibrationSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.calibrationUnit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.calibrationSource
  realizationSource := none
  generated := false
  arena := .source ⟨calibrationArena⟩
  objectArena := .source ⟨calibrationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source calibrationArena ⟨calibrationSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize calibrationSignature (fun _ _ δ => min 1 (9 / 8 * δ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


def cyclicActual : Realization calibrationSignature :=
  realize calibrationSignature (fun _ _ η => min 1 (2 * η)) (fun e => nomatch e)

abbrev cyclicArena : Arena where
  signature := calibrationSignature
  Law model := ∀ (reverse : Bool) (η : ℝ) (_ : 0 ≤ η),
    let largest := model.readout () () η
    (∀ (p r q : Fin 4 → ℝ) (m n : JointTable), (∑ i, p i) = 1 →
      HasMarginals p r m → HasMarginals p r n →
      (∀ k, xorWeight m k = q k) → (∀ k, xorWeight n k = q k) →
      p 3 + r 3 ≤ η →
      (∀ k, coefficient m (observedCycle reverse k) = coefficient n (observedCycle reverse k)) →
      totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2)
        (fun ij : Fin 4 × Fin 4 => n ij.1 ij.2) ≤ min largest (4 * min (p 3) (r 3))) ∧
    (∃ (p r q : Fin 4 → ℝ) (m n : JointTable),
      (∑ i, p i) = 1 ∧ HasMarginals p r m ∧ HasMarginals p r n ∧
      (∀ k, xorWeight m k = q k) ∧ (∀ k, xorWeight n k = q k) ∧
      p 3 + r 3 = largest / 2 ∧
      (∀ k, coefficient m (observedCycle reverse k) = coefficient n (observedCycle reverse k)) ∧
      totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2)
        (fun ij : Fin 4 × Fin 4 => n ij.1 ij.2) = largest)

private theorem cyclicRejectedLaw : ¬ cyclicArena.Law calibrationRejected := by
  intro h
  obtain ⟨_, _, _, m, n, _, _, _, _, _, _, _, hmn⟩ := (h false 0 le_rfl).2
  change totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2)
    (fun i => n i.1 i.2) = -1 at hmn
  have hnonneg : 0 ≤ totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2)
      (fun i => n i.1 i.2) := by
    unfold totalVariation
    positivity
  linarith only [hmn, hnonneg]

private theorem cyclicDependence : ObservationalDependence calibrationSignature cyclicActual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change min (1 : ℝ) (2 * 0) ≠ min (1 : ℝ) (2 * 1)
  norm_num [min_def]

def cyclicSource : Registration cyclicArena (type_of% @cyclic_exact_readout_sharp) where
  actual := cyclicActual
  bridge := Iff.rfl
  variation := ⟨@cyclic_exact_readout_sharp, calibrationRejected, cyclicRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity cyclicArena.Law
    cyclicActual calibrationRejected cyclicRejectedLaw
  dependence := cyclicDependence

def cyclicRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cyclic_exact_readout_sharp) (Realization calibrationSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.cyclicUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.cyclicSource
  realizationSource := none
  generated := false
  arena := .source ⟨cyclicArena⟩
  objectArena := .source ⟨cyclicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cyclicArena ⟨cyclicSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize calibrationSignature (fun _ _ η => min 1 (2 * η)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def twoExactActual : Realization calibrationSignature :=
  realize calibrationSignature (fun _ _ η => min 1 (4 * η)) (fun e => nomatch e)

abbrev twoExactArena : Arena where
  signature := calibrationSignature
  Law model := ∀ (k l : Fin 6) (η : ℝ) (_ : 0 ≤ η),
    let witnessDistance := model.readout () () η
    ∃ (p r q : Fin 4 → ℝ) (m n : JointTable),
      (∑ i, p i) = 1 ∧ HasMarginals p r m ∧ HasMarginals p r n ∧
      (∀ a, xorWeight m a = q a) ∧ (∀ a, xorWeight n a = q a) ∧
      p 3 + r 3 = witnessDistance / 4 ∧ coefficient m (index k) = coefficient n (index k) ∧
      coefficient m (index l) = coefficient n (index l) ∧
      totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2) (fun ij : Fin 4 × Fin 4 => n ij.1 ij.2) =
        witnessDistance

private theorem twoExactRejectedLaw : ¬ twoExactArena.Law calibrationRejected := by
  intro h
  obtain ⟨_, _, _, m, n, _, _, _, _, _, _, _, _, hmn⟩ := h 0 1 0 le_rfl
  change totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2)
    (fun i => n i.1 i.2) = -1 at hmn
  have hnonneg : 0 ≤ totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2)
      (fun i => n i.1 i.2) := by
    unfold totalVariation
    positivity
  linarith only [hmn, hnonneg]

private theorem twoExactDependence : ObservationalDependence calibrationSignature twoExactActual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change min (1 : ℝ) (4 * 0) ≠ min (1 : ℝ) (4 * 1)
  norm_num [min_def]

def twoExactSource : Registration twoExactArena (type_of% @two_exact_readouts_obstruction) where
  actual := twoExactActual
  bridge := Iff.rfl
  variation := ⟨@two_exact_readouts_obstruction, calibrationRejected, twoExactRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity twoExactArena.Law
    twoExactActual calibrationRejected twoExactRejectedLaw
  dependence := twoExactDependence

def twoExactRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@two_exact_readouts_obstruction) (Realization calibrationSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.twoExactUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.twoExactSource
  realizationSource := none
  generated := false
  arena := .source ⟨twoExactArena⟩
  objectArena := .source ⟨twoExactArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source twoExactArena ⟨twoExactSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize calibrationSignature (fun _ _ η => min 1 (4 * η)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev FixedLaw := StdSimplex ℝ (Fin 4)

abbrev fixedLawSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => FixedLaw × FixedLaw × FixedLaw) (fun _ => ℝ)

def fixedLawActual : Realization fixedLawSignature :=
  realize fixedLawSignature (fun _ _ laws => fixedLawCycleDiameter laws) (fun e => nomatch e)

def fixedLawRejected : Realization fixedLawSignature :=
  realize fixedLawSignature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev fixedLawArena : Arena where
  signature := fixedLawSignature
  Law model := ∀ (reverse : Bool) (laws : FixedLaw × FixedLaw × FixedLaw)
      (_ : ∃ a, HasMarginals laws.1.weights laws.2.1.weights a ∧
        ∀ k, xorWeight a k = laws.2.2.weights k),
    let diameter := model.readout () () laws
    let (p, r, q) := laws
    IsGreatest {T : ℝ | ∃ m n, HasMarginals p.weights r.weights m ∧
      HasMarginals p.weights r.weights n ∧
      (∀ k, xorWeight m k = q.weights k) ∧ (∀ k, xorWeight n k = q.weights k) ∧
      (∀ k, coefficient m (observedCycle reverse k) = coefficient n (observedCycle reverse k)) ∧
      totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2)
        (fun ij : Fin 4 × Fin 4 => n ij.1 ij.2) = T} diameter

private def fixedLawPoint : FixedLaw := StdSimplex.single 0

private theorem fixedLawPointFeasible :
    ∃ m, HasMarginals fixedLawPoint.weights fixedLawPoint.weights m ∧
      ∀ k, xorWeight m k = fixedLawPoint.weights k := by
  let m : JointTable := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨m, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    change 0 ≤ (if i = 0 ∧ j = 0 then 1 else 0 : ℝ)
    split <;> norm_num
  · intro i
    fin_cases i <;>
      norm_num [m, fixedLawPoint, StdSimplex.single, Finsupp.single_apply, Fin.sum_univ_four]
  · intro j
    fin_cases j <;>
      norm_num [m, fixedLawPoint, StdSimplex.single, Finsupp.single_apply, Fin.sum_univ_four]
  · intro k
    fin_cases k <;>
      norm_num [xorWeight, m, fixedLawPoint, StdSimplex.single, Finsupp.single_apply,
        Fin.sum_univ_four]

private theorem fixedLawRejectedLaw : ¬ fixedLawArena.Law fixedLawRejected := by
  intro h
  obtain ⟨m, n, _, _, _, _, _, hmn⟩ :=
    (h false (fixedLawPoint, fixedLawPoint, fixedLawPoint) fixedLawPointFeasible).1
  change totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2)
    (fun ij : Fin 4 × Fin 4 => n ij.1 ij.2) = -1 at hmn
  exact (show ¬ (0 : ℝ) ≤ -1 by norm_num)
    (hmn ▸ _root_.D5.S3.TotalVariation.Metric.total_variation_nonneg
      (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2) (fun ij : Fin 4 × Fin 4 => n ij.1 ij.2))

private theorem fixedLawPointDiameter_le_zero :
    fixedLawCycleDiameter (fixedLawPoint, fixedLawPoint, fixedLawPoint) ≤ 0 := by
  obtain ⟨m, n, hm, hn, hmq, hnq, hread, htv⟩ :=
    (cyclic_exact_fixed_law_diameter false (fixedLawPoint, fixedLawPoint, fixedLawPoint)
      fixedLawPointFeasible).1
  have hp3 : fixedLawPoint.weights 3 = 0 := by
    norm_num [fixedLawPoint, StdSimplex.single, Finsupp.single_apply]
  have bound := (cyclic_exact_readout_sharp false 0 le_rfl).1
    (fun i => fixedLawPoint.weights i) (fun i => fixedLawPoint.weights i)
    (fun i => fixedLawPoint.weights i) m n fixedLawPoint.total_of_fintype
    hm hn hmq hnq (by simp [hp3]) hread
  rw [htv] at bound
  simpa [hp3] using bound

private def fixedLawOfWeights (weights : Fin 4 → ℝ) (nonneg : ∀ i, 0 ≤ weights i)
    (total : ∑ i, weights i = 1) : FixedLaw where
  weights := Finsupp.equivFunOnFinite.symm weights
  nonneg := nonneg
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact total

private theorem fixedLawOneDiameter :
    ∃ laws : FixedLaw × FixedLaw × FixedLaw, 1 ≤ fixedLawCycleDiameter laws := by
  obtain ⟨p, r, q, m, n, hp, hm, hn, hmq, hnq, _, hread, htv⟩ :=
    (cyclic_exact_readout_sharp false (1/2) (by norm_num)).2
  have hr : ∑ j, r j = 1 := by
    simp_rw [← hm.2.2]
    rw [sum_comm]
    simpa only [hm.2.1] using hp
  have hq : ∑ k, q k = 1 := by
    have xor_involutive : ∀ i k : Fin 4, i ^^^ (i ^^^ k) = k := by decide
    have xor_sum (i : Fin 4) : (∑ k, m i (i ^^^ k)) = ∑ j, m i j := by
      exact Equiv.sum_comp (Function.Involutive.toPerm (fun k => i ^^^ k) (xor_involutive i)) (m i)
    simp_rw [← hmq, xorWeight]
    rw [sum_comm]
    simpa only [xor_sum, hm.2.1] using hp
  let P := fixedLawOfWeights p (fun i => (hm.2.1 i) ▸ sum_nonneg (fun j _ => hm.1 i j)) hp
  let R := fixedLawOfWeights r (fun j => (hm.2.2 j) ▸ sum_nonneg (fun i _ => hm.1 i j)) hr
  let Q := fixedLawOfWeights q (fun k => (hmq k) ▸ sum_nonneg (fun i _ => hm.1 i (i ^^^ k))) hq
  refine ⟨(P, R, Q), (cyclic_exact_fixed_law_diameter false (P, R, Q) ⟨m, hm, hmq⟩).2 ?_⟩
  exact ⟨m, n, hm, hn, hmq, hnq, hread, by simpa using htv⟩

private theorem fixedLawDependence : ObservationalDependence fixedLawSignature fixedLawActual := by
  intro role
  obtain ⟨laws, hdiam⟩ := fixedLawOneDiameter
  refine ⟨(), (fixedLawPoint, fixedLawPoint, fixedLawPoint), laws, ?_⟩
  change fixedLawCycleDiameter (fixedLawPoint, fixedLawPoint, fixedLawPoint) ≠
    fixedLawCycleDiameter laws
  exact ne_of_lt (lt_of_le_of_lt fixedLawPointDiameter_le_zero
    (lt_of_lt_of_le zero_lt_one hdiam))

def fixedLawSource : Registration fixedLawArena (type_of% @cyclic_exact_fixed_law_diameter) where
  actual := fixedLawActual
  bridge := Iff.rfl
  variation := ⟨@cyclic_exact_fixed_law_diameter, fixedLawRejected, fixedLawRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity fixedLawArena.Law
    fixedLawActual fixedLawRejected fixedLawRejectedLaw
  dependence := fixedLawDependence

def fixedLawRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cyclic_exact_fixed_law_diameter) (Realization fixedLawSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.fixedLawUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.fixedLawSource
  realizationSource := none
  generated := false
  arena := .source ⟨fixedLawArena⟩
  objectArena := .source ⟨fixedLawArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fixedLawArena ⟨fixedLawSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize fixedLawSignature (fun _ _ laws => fixedLawCycleDiameter laws)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev blockSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Bool)
    (fun _ => Fin 4 → Fin 4 → Fin 4)

private def blockActual : Realization blockSignature :=
  realize blockSignature (fun _ _ rev => cycleBlockIndex rev) (fun e => nomatch e)

private def blockRejected : Realization blockSignature :=
  realize blockSignature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

abbrev kernelArena : Arena where
  signature := blockSignature
  Law R := ∀ (rev : Bool) (d : JointTable),
    ((∀ i, ∑ j, d i j = 0) ∧ (∀ j, ∑ i, d i j = 0) ∧
      (∀ k, xorWeight d k = 0) ∧ (∀ k, coefficient d (observedCycle rev k) = 0)) ↔
    ∃ x : Fin 4 → ℝ, (∑ s, x s) = 0 ∧ ∀ i j, d i j = x (R.readout () () rev i j)

private theorem kernelRejectedLaw : ¬ kernelArena.Law blockRejected := by
  intro h
  let x : Fin 4 → ℝ := ![1, -1, 0, 0]
  let d : JointTable := fun i j => x (cycleBlockIndex false i j)
  have hx : ∑ s, x s = 0 := by norm_num [x, Fin.sum_univ_four]
  have hd := (cyclic_readout_kernel_iff false d).2 ⟨x, hx, fun _ _ => rfl⟩
  obtain ⟨y, _, hy⟩ := (h false d).1 hd
  have h₀ := hy 3 0
  have h₁ := hy 3 1
  change (1 : ℝ) = y 0 at h₀
  change (-1 : ℝ) = y 0 at h₁
  linarith

def kernelSource : Registration kernelArena (type_of% @cyclic_readout_kernel_iff) where
  actual := blockActual
  bridge := Iff.rfl
  variation := ⟨@cyclic_readout_kernel_iff, blockRejected, kernelRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity kernelArena.Law
    blockActual blockRejected kernelRejectedLaw
  dependence := fun _ => ⟨(), false, true, by
    intro h
    have hcell := congrFun (congrFun h (0 : Fin 4)) (0 : Fin 4)
    change (2 : Fin 4) = 1 at hcell
    exact (by decide : (2 : Fin 4) ≠ 1) hcell⟩

def kernelRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cyclic_readout_kernel_iff) (Realization blockSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.kernelUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.kernelSource
  realizationSource := none
  generated := false
  arena := .source ⟨kernelArena⟩
  objectArena := .source ⟨kernelArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source kernelArena ⟨kernelSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize blockSignature (fun _ _ rev => cycleBlockIndex rev) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "body", "body",
        "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev coefficientSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => JointTable)
    (fun _ => (Fin 4 × Fin 4) → ℝ)

private def coefficientActual : Realization coefficientSignature :=
  realize coefficientSignature (fun _ _ m => coefficient m) (fun e => nomatch e)

private def coefficientRejected : Realization coefficientSignature :=
  realize coefficientSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev coefficientSubArena : Arena where
  signature := coefficientSignature
  Law R := ∀ (m n : JointTable) (a : Fin 4 × Fin 4),
    coefficient (fun i j => m i j - n i j) a = R.readout () () m a - coefficient n a

private def coefficientPoint : JointTable := fun i j => if i = 0 ∧ j = 0 then 1 else 0

private theorem coefficient_point_identity : coefficient coefficientPoint (0, 0) = 1 := by
  norm_num [coefficient, Fintype.sum_prod_type, Fin.sum_univ_four, coefficientPoint]
  decide

private theorem coefficientSubRejectedLaw : ¬ coefficientSubArena.Law coefficientRejected := by
  intro h
  have hp := h coefficientPoint coefficientPoint (0, 0)
  change coefficient (fun i j => coefficientPoint i j - coefficientPoint i j) (0, 0) =
    0 - coefficient coefficientPoint (0, 0) at hp
  rw [coefficient_sub, coefficient_point_identity] at hp
  norm_num at hp

def coefficientSubSource : Registration coefficientSubArena (type_of% @coefficient_sub) where
  actual := coefficientActual
  bridge := Iff.rfl
  variation := ⟨@coefficient_sub, coefficientRejected, coefficientSubRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity coefficientSubArena.Law
    coefficientActual coefficientRejected coefficientSubRejectedLaw
  dependence := fun _ => ⟨(), (fun _ _ => 0), coefficientPoint, by
    intro h
    have he := congrFun h (0, 0)
    change coefficient (fun _ _ => 0) (0, 0) = coefficient coefficientPoint (0, 0) at he
    rw [coefficient_point_identity] at he
    simp [coefficient] at he⟩

def coefficientSubRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@coefficient_sub) (Realization coefficientSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.coefficientSubUnit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.coefficientSubSource
  realizationSource := none
  generated := false
  arena := .source ⟨coefficientSubArena⟩
  objectArena := .source ⟨coefficientSubArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coefficientSubArena ⟨coefficientSubSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coefficientSignature (fun _ _ m => coefficient m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev xorTableSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 4)
    (fun _ => Fin 4 → Fin 4)

private def xorTableActual : Realization xorTableSignature :=
  realize xorTableSignature (fun _ _ i => xorTable i) (fun e => nomatch e)

private def xorTableRejected : Realization xorTableSignature :=
  realize xorTableSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev xorTableArena : Arena where
  signature := xorTableSignature
  Law R := ∀ i j : Fin 4, i ^^^ j = R.readout () () i j

private theorem xorTableRejectedLaw : ¬ xorTableArena.Law xorTableRejected := by
  intro h
  have h₁ := h 1 0
  change (1 : Fin 4) = 0 at h₁
  exact (by decide : (1 : Fin 4) ≠ 0) h₁

def xorTableSource : Registration xorTableArena (type_of% @xor_table) where
  actual := xorTableActual
  bridge := Iff.rfl
  variation := ⟨@xor_table, xorTableRejected, xorTableRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity xorTableArena.Law
    xorTableActual xorTableRejected xorTableRejectedLaw
  dependence := fun _ => ⟨(), 0, 1, by
    intro h
    have h₀ := congrFun h (0 : Fin 4)
    change (0 : Fin 4) = 1 at h₀
    exact (by decide : (0 : Fin 4) ≠ 1) h₀⟩

def xorTableRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@xor_table) (Realization xorTableSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.xorTableUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.xorTableSource
  realizationSource := none
  generated := false
  arena := .source ⟨xorTableArena⟩
  objectArena := .source ⟨xorTableArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source xorTableArena ⟨xorTableSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize xorTableSignature (fun _ _ i => xorTable i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
