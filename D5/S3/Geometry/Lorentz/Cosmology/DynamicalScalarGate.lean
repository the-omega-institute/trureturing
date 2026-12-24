/- GID: D5/S3/Geometry/Lorentz/Cosmology/DynamicalScalarGate
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/Cosmology/DynamicalScalarGate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A dynamical scalar gate produces a fourth-order pointer and a seventh-order Hubble response. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Rational formal Taylor coefficients for an autonomous scalar gate in flat FLRW. -/

public section

open scoped BigOperators

namespace DynamicalScalarGate

/-- Position, velocity, and Hubble-rate coefficient at one degree. -/
structure State where
  switch : ℚ
  donor : ℚ
  pointer : ℚ
  switchRate : ℚ
  donorRate : ℚ
  pointerRate : ℚ
  hubble : ℚ
  deriving DecidableEq

/-- Common Cauchy data with vanishing pointer. -/
def initial : State := ⟨0, 1, 0, 1, 0, 0, 1⟩

/-- The three settings use a fixed pointer orientation. -/
inductive Setting where
  | minus
  | off
  | plus
  deriving DecidableEq

def Setting.sign : Setting → ℚ
  | .minus => -1
  | .off => 0
  | .plus => 1

private def conv (f g : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

private theorem conv_congr {f g f' g' : ℕ → ℚ} {n : ℕ}
    (hf : ∀ i ≤ n, f i = f' i) (hg : ∀ i ≤ n, g i = g' i) :
    conv f g n = conv f' g' n := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [hf i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), hg _ (Nat.sub_le ..)]

/-- Coefficients of the polynomial vector field divided by the derivative factor n+1.
The potential is one half of the sum of the squares of the residual and the pointer. -/
def step (sign : ℚ) (u : ℕ → State) (n : ℕ) : State :=
  let s := fun i => (u i).switch
  let x := fun i => (u i).donor
  let p := fun i => (u i).pointer
  let vs := fun i => (u i).switchRate
  let vx := fun i => (u i).donorRate
  let vp := fun i => (u i).pointerRate
  let h := fun i => (u i).hubble
  let s2 := conv s s
  let residual := fun i => x i - sign * conv s2 p i
  let divisor := (n : ℚ) + 1
  ⟨vs n / divisor, vx n / divisor, vp n / divisor,
   (-3 * conv h vs n + 2 * sign * conv (conv s p) residual n) / divisor,
   (-3 * conv h vx n - residual n) / divisor,
   (-3 * conv h vp n + sign * conv s2 residual n - p n) / divisor,
   (-(3 / 2) * (conv vs vs n + conv vx vx n + conv vp vp n)) / divisor⟩

private theorem step_congr (sign : ℚ) {u v : ℕ → State} {n : ℕ}
    (heq : ∀ i ≤ n, u i = v i) : step sign u n = step sign v n := by
  have hc (f g : State → ℚ) (i : ℕ) (hi : i ≤ n) :
      conv (fun k => f (u k)) (fun k => g (u k)) i =
      conv (fun k => f (v k)) (fun k => g (v k)) i :=
    conv_congr (fun k hk => congrArg f (heq k (hk.trans hi)))
      (fun k hk => congrArg g (heq k (hk.trans hi)))
  have hr (i : ℕ) (hi : i ≤ n) :
      (u i).donor - sign * conv (conv (fun k => (u k).switch) (fun k => (u k).switch))
        (fun k => (u k).pointer) i =
      (v i).donor - sign * conv (conv (fun k => (v k).switch) (fun k => (v k).switch))
        (fun k => (v k).pointer) i := by
    rw [heq i hi, conv_congr (fun k hk => hc State.switch State.switch k (hk.trans hi))
      (fun k hk => congrArg State.pointer (heq k (hk.trans hi)))]
  have hsr (f : State → ℚ) :
      conv (conv (fun k => (u k).switch) (fun k => f (u k)))
        (fun i => (u i).donor - sign * conv
          (conv (fun k => (u k).switch) (fun k => (u k).switch)) (fun k => (u k).pointer) i) n =
      conv (conv (fun k => (v k).switch) (fun k => f (v k)))
        (fun i => (v i).donor - sign * conv
          (conv (fun k => (v k).switch) (fun k => (v k).switch)) (fun k => (v k).pointer) i) n :=
    conv_congr (hc State.switch f) hr
  simp only [step]
  rw [hsr State.pointer, hsr State.switch, hr n le_rfl,
    hc State.hubble State.switchRate n le_rfl, hc State.hubble State.donorRate n le_rfl,
    hc State.hubble State.pointerRate n le_rfl, hc State.switchRate State.switchRate n le_rfl,
    hc State.donorRate State.donorRate n le_rfl, hc State.pointerRate State.pointerRate n le_rfl,
    heq n le_rfl]

/-- A stream begins at the prescribed initial point and obeys every formal coefficient equation. -/
def Solves (setting : Setting) (u : ℕ → State) : Prop :=
  u 0 = initial ∧ ∀ n, u (n + 1) = step setting.sign u n

private def partialJet (sign : ℚ) : ℕ → ℕ → State
  | 0 => fun _ => initial
  | n + 1 => fun k =>
      if k = n + 1 then step sign (partialJet sign n) n else partialJet sign n k

private theorem partialJet_stable (sign : ℚ) (m : ℕ) {n : ℕ} (hn : n ≤ m)
    {i : ℕ} (hi : i ≤ n) : partialJet sign m i = partialJet sign n i := by
  induction m with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hn]
  | succ m ih =>
    by_cases h : n = m + 1
    · rw [h]
    · have him : i ≠ m + 1 := by omega
      simp only [partialJet, ite_eq_right him]
      exact ih (by omega)

/-- Canonical stream obtained by recursively solving the coefficient equations. -/
def coefficients (setting : Setting) (i : ℕ) : State :=
  partialJet setting.sign i i

private theorem coefficients_solve (setting : Setting) : Solves setting (coefficients setting) := by
  refine ⟨rfl, fun n => ?_⟩
  change partialJet setting.sign (n + 1) (n + 1) = step setting.sign (coefficients setting) n
  simp only [partialJet, ite_true]
  exact step_congr _ (fun i hi => partialJet_stable _ n hi le_rfl)

private theorem partialJet_eq {setting : Setting} {u : ℕ → State} (hu : Solves setting u)
    (m i : ℕ) (hi : i ≤ m) : u i = partialJet setting.sign m i := by
  induction m generalizing i with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hi, hu.1]
    rfl
  | succ m ih =>
    by_cases e : i = m + 1
    · subst i
      simp only [hu.2 m, partialJet, ite_true]
      exact step_congr _ ih
    · simp only [partialJet, ite_eq_right e]
      exact ih i (by omega)

/-- For either nonzero setting, the pointer first appears in degree four and the
Hubble-rate difference from zero coupling first appears in degree seven. -/
theorem scalar_gate_leading_coefficients (setting : Setting) :
    let response := -(setting.sign ^ 2) / 28
    Solves setting (coefficients setting) ∧
    ∀ (u reference : ℕ → State), Solves setting u → Solves .off reference →
      (∀ j : Fin 4, (u j).pointer = 0) ∧
      (u 4).pointer = setting.sign / 12 ∧
      (∀ j : Fin 7, (u j).hubble = (reference j).hubble) ∧
      (u 7).hubble - (reference 7).hubble = response := by
  refine ⟨coefficients_solve setting, ?_⟩
  intro u reference hu href
  have up (j : ℕ) (h : j ≤ 7) := partialJet_eq hu 7 j h
  have ref (j : ℕ) (h : j ≤ 7) := partialJet_eq href 7 j h
  have check (s : Setting) :
      (∀ j : Fin 4, (partialJet s.sign 7 j).pointer = 0) ∧
      (partialJet s.sign 7 4).pointer = s.sign / 12 ∧
      (∀ j : Fin 7, (partialJet s.sign 7 j).hubble = (partialJet 0 7 j).hubble) ∧
      (partialJet s.sign 7 7).hubble - (partialJet 0 7 7).hubble = -(s.sign ^ 2) / 28 := by
    cases s <;> decide +kernel
  obtain ⟨h₁, h₂, h₃, h₄⟩ := check setting
  refine ⟨fun j => ?_, ?_, fun j => ?_, ?_⟩
  · rw [up j (by omega)]
    exact h₁ j
  · rw [up 4 (by omega)]
    exact h₂
  · rw [up j (by omega), ref j (by omega)]
    exact h₃ j
  · rw [up 7 le_rfl, ref 7 le_rfl]
    exact h₄

end DynamicalScalarGate
