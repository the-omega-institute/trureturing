import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance

namespace Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance
open _root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence
open _root_.D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Function
noncomputable section

namespace allUp_of_iterate_mem

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℕ) (fun _ => Prop)

def actual : Realization signature :=
  realize signature (fun _ _ n => n ∈ allUp) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (j : ℕ) {n : ℕ}, 0 < n → U^[j] n ∈ allUp → R.readout () () n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 0 (n := 1) (by decide) ⟨0, rfl⟩

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.allUp_of_iterate_mem)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.allUp_of_iterate_mem, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 1, 0, ?_⟩
    change ((1 : ℕ) ∈ allUp) ≠ ((0 : ℕ) ∈ allUp)
    intro heq
    have hm : (1 : ℕ) ∈ allUp := ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := (heq ▸ hm : (0 : ℕ) ∈ allUp)
    have hg := _root_.D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation.up_iterate_ge (x := 1) (by decide) i
    change U^[i] 1 = 0 at hi
    omega

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.allUp_of_iterate_mem) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.allUp_of_iterate_mem.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance.allUp_of_iterate_mem.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n ∈ allUp) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end allUp_of_iterate_mem

namespace allUp_unique_of_ratio

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℕ) (fun _ => Prop)

def actual : Realization signature :=
  realize signature (fun _ _ x => x ∈ allUp) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {l h : ℝ}, h < upFactor * l → ∀ {x y : ℕ}, R.readout () () x → y ∈ allUp →
    l ≤ (x : ℝ) → (x : ℝ) ≤ h → l ≤ (y : ℝ) → (y : ℝ) ≤ h → x = y

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hm : (5 : ℕ) ∈ allUp := ⟨3, rfl⟩
  have he := h (l := 4) (h := 5) (by norm_num [upFactor])
    (x := 4) (y := 5) trivial hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (by decide : (4 : ℕ) ≠ 5) he

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.allUp_unique_of_ratio)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.allUp_unique_of_ratio, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 1, 0, ?_⟩
    change ((1 : ℕ) ∈ allUp) ≠ ((0 : ℕ) ∈ allUp)
    intro heq
    have hm : (1 : ℕ) ∈ allUp := ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := (heq ▸ hm : (0 : ℕ) ∈ allUp)
    have hg := _root_.D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation.up_iterate_ge (x := 1) (by decide) i
    change U^[i] 1 = 0 at hi
    omega

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.allUp_unique_of_ratio) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.allUp_unique_of_ratio.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance.allUp_unique_of_ratio.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x ∈ allUp) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end allUp_unique_of_ratio

namespace preregistered_numeric_margin

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ δ => (1001 / 1000 : ℝ) * (1 / 100 + 2 * δ) / (27 / 25 - δ) + 7 * δ) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 1000000 → R.readout () () δ < 15 / 1600

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (δ := 1 / 1000000) (by norm_num) (by norm_num)
  norm_num [rejected, realize] at hbad

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.preregistered_numeric_margin)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.preregistered_numeric_margin, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 0, 1, ?_⟩
    dsimp [actual, realize]
    norm_num

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.preregistered_numeric_margin) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.preregistered_numeric_margin.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance.preregistered_numeric_margin.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ δ => (1001 / 1000 : ℝ) * (1 / 100 + 2 * δ) / (27 / 25 - δ) + 7 * δ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end preregistered_numeric_margin

namespace moving_logarithmic_window

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ i => (U^[i] 1 : ℕ)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {L H : ℝ}, 0 < H → L ≤ H → H < upFactor * (L - 1) →
    ∃ i₀ : ℕ,
      let Y : ℝ := R.readout () () i₀
      let l := Real.log ((L - 1) / (Y + 1)) / Real.log upFactor
      let h := Real.log (H / Y) / Real.log upFactor
      L - 1 < Y ∧ (∀ j < i₀, (U^[j] 1 : ℝ) ≤ L - 1) ∧
      l ≤ h ∧ (h - l) * Real.log upFactor ≤ (H - L + 2) / (L - 1) ∧
      ∀ (i k n : ℕ), L ≤ (n : ℝ) → (n : ℝ) ≤ H → D^[k] (U^[i] 1) = n →
        i₀ ≤ i ∧ (2 : ℝ) ^ k * (L - 1) < (U^[i] 1 : ℝ) ∧
        (U^[i] 1 : ℝ) ≤ (2 : ℝ) ^ k * H ∧
        l ≤ ((i - i₀ : ℕ) : ℝ) - (k : ℝ) * rotationTheta ∧
        ((i - i₀ : ℕ) : ℝ) - (k : ℝ) * rotationTheta ≤ h

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨i, hi, _⟩ := h (L := 10) (H := 10) (by norm_num) (by norm_num) (by norm_num [upFactor])
  norm_num [rejected, realize] at hi

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.moving_logarithmic_window)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.moving_logarithmic_window, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 0, 1, ?_⟩
    change ((U^[0] 1 : ℕ) : ℝ) ≠ ((U^[1] 1 : ℕ) : ℝ)
    norm_num [U]

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.moving_logarithmic_window) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.moving_logarithmic_window.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance.moving_logarithmic_window.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ i => (U^[i] 1 : ℕ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "value"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end moving_logarithmic_window

namespace eligible_survives

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℤ) (fun _ => Prop)

def actual : Realization signature :=
  realize signature (fun _ p x => x ∈ eligibleStarts p.1 p.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {L H θ l h : ℝ} {r s u v : ℤ},
    L ≤ H → 0 < s → u * r + v * s = 1 → l ≤ h → 0 ≤ (s : ℝ) * θ - r →
    (s : ℝ) * (h - l) + (s : ℝ) * ((s : ℝ) * θ - r) + 5 <
      (15 / 16 : ℝ) * (H - L) →
    ∀ (upBad downBad : ℤ → Prop),
    (∀ x ∈ eligibleStarts L H, ∀ y ∈ eligibleStarts L H, upBad x → upBad y → x = y) →
    ∀ (charges : ℤ → ℤ → Prop),
    (∀ x ∈ eligibleStarts L H, downBad x → ∃ k ∈ insert s (rotationHits s θ l h), charges x k) →
    (∀ x ∈ eligibleStarts L H, ∀ y ∈ eligibleStarts L H,
      ∀ k, charges x k → charges y k → x = y) →
    ∃ x : ℤ, R.readout () ⟨L, H⟩ x ∧ ¬ upBad x ∧ ¬ downBad x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨x, hx, _⟩ := h (L := 1) (H := 17) (θ := 0) (l := 0) (h := 0)
    (r := 0) (s := 1) (u := 0) (v := 1) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => False) (fun _ => False)
    (fun _ _ _ _ hfalse => hfalse.elim) (fun _ _ => False)
    (fun _ _ hfalse => hfalse.elim) (fun _ _ _ _ _ hfalse => hfalse.elim)
  exact hx

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.eligible_survives)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.eligible_survives, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, 1⟩, 1, 0, ?_⟩
    change ((1 : ℤ) ∈ eligibleStarts 1 1) ≠ ((0 : ℤ) ∈ eligibleStarts 1 1)
    intro he
    have hin : (1 : ℤ) ∈ eligibleStarts 1 1 := mem_eligibleStarts.mpr (by norm_num)
    have hl := (mem_eligibleStarts.mp (he ▸ hin : (0 : ℤ) ∈ eligibleStarts 1 1)).1
    norm_num at hl

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.eligible_survives) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.eligible_survives.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance.eligible_survives.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => x ∈ eligibleStarts p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 21
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end eligible_survives

namespace down_charge_unique

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ k x => D^[k] x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 9) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {L H : ℝ}, H < upFactor * (L - 1) → ∀ {k n m : ℕ},
    0 < n → 0 < m → L ≤ (n : ℝ) → (n : ℝ) ≤ H → L ≤ (m : ℝ) → (m : ℝ) ≤ H →
    (∃ x ∈ allUp, R.readout () k x = n) → (∃ y ∈ allUp, D^[k] y = m) → n = m

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h (L := 8) (H := 9) (by norm_num [upFactor]) (k := 0) (n := 9) (m := 8)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨1, ⟨0, rfl⟩, rfl⟩ ⟨8, ⟨4, rfl⟩, rfl⟩
  exact (by decide : (9 : ℕ) ≠ 8) he

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.down_charge_unique)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.down_charge_unique, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨0, 0, 1, ?_⟩
    decide

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.down_charge_unique) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.down_charge_unique.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance.down_charge_unique.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k x => D^[k] x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "domain", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end down_charge_unique

end
end Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Avoidance
