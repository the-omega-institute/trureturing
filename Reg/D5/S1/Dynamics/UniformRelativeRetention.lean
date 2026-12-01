import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S1.Dynamics.UniformRelativeRetention
import Mathlib.Tactic.NormNum

/-!
# Height observations for admissible real-sequence orbits

The source family retains every parameter, every original orbit hypothesis and
every natural observation time. The readout is the actual height, rather than
the truth value of a bound that holds for all admissible observations.
-/

noncomputable section

namespace Reg.D5.S1.Dynamics.UniformRelativeRetention

open _root_.D5.S1.Dynamics.UniformRelativeRetention
open _root_.D5.S3.ConceptDynamics.InformationEscape

structure Inputs where
  a : ℝ
  h : ℝ
  q : ℝ
  tau : ℝ
  K : ℝ
  m : ℝ
  M : ℕ
  ha : 0 < a
  ha1 : a ≤ 1
  hh : 0 < h
  hh1 : h ≤ 1
  hq : 0 ≤ q
  hq1 : q < 1
  htau : tau ≤ 1
  hK : 0 ≤ K
  hMm : 1 < (M : ℝ) * m

def coefficient (P : Inputs) : ℝ :=
  P.a ^ (P.M + 1) * P.h *
    Real.exp (-P.K * Real.sqrt (1 - P.tau) / (P.a * (1 - Real.sqrt P.q)))

structure Orbit (P : Inputs) where
  H : ℕ → ℝ
  t : ℕ → ℝ
  initialPositive : 0 < H 0
  initialBound : H 0 ≤ 1
  step : ∀ n, P.a * H n ≤ H (n + 1) ∧ H (n + 1) ≤ H n
  nonnegative : ∀ n, H n ≤ P.h → 0 ≤ t n
  progress : ∀ n, H n ≤ P.h → t n < P.tau → t n + P.m ≤ t (n + 1)
  contraction : ∀ n, H n ≤ P.h → P.tau ≤ t n →
    1 - t (n + 1) ≤ P.q * (1 - t n)
  loss : ∀ n, H n ≤ P.h → P.tau ≤ t n →
    H n - H (n + 1) ≤ P.K * Real.sqrt (1 - t n) * H n

structure State (P : Inputs) where
  orbit : Orbit P
  time : ℕ

def height (P : Inputs) (s : State P) : ℝ := s.orbit.H s.time

def signature : DependentFamily.Signature where
  Params := Inputs
  State := State
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ P s => height P s) (fun a => Empty.elim a)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun r => ∀ P : Inputs,
    0 < coefficient P ∧ coefficient P ≤ 1 ∧
      ∀ s : State P, coefficient P * s.orbit.H 0 ≤ r.readout () P s

abbrev sourceScope := type_of% (@uniform_relative_retention)

theorem source_bridge : sourceScope ↔ arena.Law actual := by
  constructor
  · intro h P
    rcases h P.a P.h P.q P.tau P.K P.m P.M
      P.ha P.ha1 P.hh P.hh1 P.hq P.hq1 P.htau P.hK P.hMm with ⟨hC, hC1, hret⟩
    refine ⟨hC, hC1, fun s => ?_⟩
    exact hret s.orbit.H s.orbit.t s.orbit.initialPositive s.orbit.initialBound
      s.orbit.step s.orbit.nonnegative s.orbit.progress s.orbit.contraction s.orbit.loss s.time
  · intro h a heightBound q tau K m M ha ha1 hh hh1 hq hq1 htau hK hMm
    let P : Inputs := ⟨a, heightBound, q, tau, K, m, M,
      ha, ha1, hh, hh1, hq, hq1, htau, hK, hMm⟩
    rcases h P with ⟨hC, hC1, hret⟩
    refine ⟨hC, hC1, ?_⟩
    intro H t hH0 hH01 hstep hnonnegative hprogress hcontraction hloss n
    let O : Orbit P := ⟨H, t, hH0, hH01, hstep, hnonnegative, hprogress, hcontraction, hloss⟩
    exact hret ⟨O, n⟩

theorem actual_positive : arena.Law actual := source_bridge.mp (@uniform_relative_retention)

def sample : Inputs where
  a := 1
  h := 1
  q := 0
  tau := 1
  K := 0
  m := 2
  M := 1
  ha := by norm_num
  ha1 := by norm_num
  hh := by norm_num
  hh1 := by norm_num
  hq := by norm_num
  hq1 := by norm_num
  htau := by norm_num
  hK := by norm_num
  hMm := by norm_num

def constantOrbit (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) : Orbit sample where
  H := fun _ => x
  t := fun _ => 1
  initialPositive := hx
  initialBound := hx1
  step := by intro n; simp [sample]
  nonnegative := by intro n hn; norm_num
  progress := by intro n hn ht; norm_num [sample] at ht
  contraction := by intro n hn ht; norm_num [sample]
  loss := by intro n hn ht; simp [sample]

def firstState : State sample := ⟨constantOrbit 1 (by norm_num) (by norm_num), 0⟩

def secondState : State sample := ⟨constantOrbit (1 / 2) (by norm_num) (by norm_num), 0⟩

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun a => Empty.elim a)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := (h sample).2.2 firstState
  change coefficient sample * 1 ≤ (0 : ℝ) at hb
  norm_num [coefficient, sample] at hb

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_positive, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact False.elim (hji (@Subsingleton.elim Unit _ j i))
    · intro a
      exact Empty.elim a
  dependence := by
    intro i
    cases i
    refine ⟨sample, firstState, secondState, ?_⟩
    change (1 : ℝ) ≠ 1 / 2
    norm_num

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@uniform_relative_retention)
      (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S1.Dynamics.UniformRelativeRetention.uniform_relative_retention.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.UniformRelativeRetention.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature
    (fun _ P s => height P s) (fun a => Empty.elim a))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Dynamics.UniformRelativeRetention
