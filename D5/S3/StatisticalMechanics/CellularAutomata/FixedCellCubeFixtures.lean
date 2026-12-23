/- GID: D5/S3/StatisticalMechanics/CellularAutomata/FixedCellCubeFixtures
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/FixedCellCubeFixtures
   mirror-E: none(waiver:finite-exact-book-fixtures)
   anchors: []
   utility: none
   digest: The H64 target fiber and the exact history-recovery boundary on the eight-site cube. -/

import D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction
import D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FixedCellCubeFixtures

open FixedCellReconstruction
open D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion

private abbrev Site := Fin 8
private abbrev Cube := World Site
private abbrev Schedule := Nat → Site → Control

private def decode (word : BitVec 12) : Cell :=
  (word.extractLsb' 0 3, word.extractLsb' 3 3, word.extractLsb' 6 6)

private def rotateDigit (digit : BitVec 2) : BitVec 2 :=
  let shifted := digit ^^^ 2
  (if shifted = 0 then 0 else if shifted = 1 then 2 else if shifted = 2 then 3 else 1) ^^^ 2

private def rotate (u : Control) : Control :=
  (rotateDigit (u.extractLsb' 4 2) ++ rotateDigit (u.extractLsb' 2 2)) ++
    rotateDigit (u.extractLsb' 0 2)

private theorem rotate_period : ∀ u : Control, rotate (rotate (rotate u)) = u := by
  decide +kernel

private def phase : Control ≃ Control where
  toFun := rotate
  invFun u := rotate (rotate u)
  left_inv := rotate_period
  right_inv := rotate_period

private def target (h : Cell) (δ : Control) : Frame :=
  current (cellStep phase 0 0 (cellStep phase 0 δ h))

/-- At code 64 and zero boundary fields, twelve commands reach frame 7. The
minimum-cost command is zero, and the vacuum's command 42 reaches frame 4. -/
theorem h64_target_seven :
    Nat.card {δ : Control // target (decode 64) δ = 7} = 12 ∧
    compileIntent phase 0 0 (decode 64) 7 = some 0 ∧
    target (decode 64) 0 = 7 ∧ target (decode 64) 42 = 4 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  change Nat.card {δ : Control //
    current (cellStep phase 0 0 (cellStep phase 0 δ (decode 64))) = 7} = 12
  rw [nextTarget_fiber_card]
  decide +kernel

private def neighbor (i : Site) (axis : Nat) : Site := Fin.ofNat 8 (i.val ^^^ axis)

private def mix (read : Site → Frame) (i : Site) : Frame :=
  let x := read (neighbor i 1)
  let y := read (neighbor i 2)
  let z := read (neighbor i 4)
  (bits (x.getLsbD 1) (x.getLsbD 0) (x.getLsbD 2) ^^^
    bits (y.getLsbD 0) (y.getLsbD 2) (y.getLsbD 1)) ^^^
    bits (z.getLsbD 2) (z.getLsbD 0) (z.getLsbD 1)

private def field (w : Cube) (i : Site) : Frame := mix (fun j => current (w j)) i

private def run (δ : Schedule) (initial : Cube) : Nat → Cube
  | 0 => initial
  | t + 1 => worldStep phase mix (δ t) (run δ initial t)

private def vacuum : Cell := decode 2688

private def initialAtZero (h : Cell) : Cube := fun i => if i = 0 then h else vacuum

private def scheduleAtZero (source : Nat → Control) : Schedule :=
  fun t i => if i = 0 then source t else 0

private abbrev Scenario := Cell × (Nat → Control)

private def visibleHistory (scenario : Scenario) : Nat → Frame :=
  fun t => current (run (scheduleAtZero scenario.2) (initialAtZero scenario.1) t 0)

private def fieldHistory (scenario : Scenario) : Nat → Frame :=
  fun t => field (run (scheduleAtZero scenario.2) (initialAtZero scenario.1) t) 0

private def driven (input : Nat → Frame) : Nat → Cube
  | 0 => fun _ => vacuum
  | t + 1 => fun i =>
    cellStep phase
      (mix (fun j => if j = 0 then input t else current (driven input t j)) i)
      0 (driven input t i)

private theorem driven_correct (scenario : Scenario) (t : Nat) (i : Site) (hi : i ≠ 0) :
    driven (visibleHistory scenario) t i =
      run (scheduleAtZero scenario.2) (initialAtZero scenario.1) t i := by
  induction t generalizing i with
  | zero => simp [driven, run, initialAtZero, hi]
  | succ t ih =>
    have readings :
        (fun j => if j = 0 then visibleHistory scenario t
          else current (driven (visibleHistory scenario) t j)) =
        fun j => current (run (scheduleAtZero scenario.2) (initialAtZero scenario.1) t j) := by
      funext j
      by_cases hj : j = 0
      · subst j
        simp [visibleHistory]
      · simp only [hj, ite_false, ih j hj]
    simp only [driven, readings, ih i hi, run, worldStep, scheduleAtZero, hi, ite_false]

private def reconstruct (input : Nat → Frame) : Nat → Frame :=
  fun t => field (driven input t) 0

private theorem reconstruct_exact (scenario : Scenario) :
    reconstruct (visibleHistory scenario) = fieldHistory scenario := by
  funext t
  have mix_zero (read : Site → Frame) :
      mix read 0 =
        (bits ((read 1).getLsbD 1) ((read 1).getLsbD 0) ((read 1).getLsbD 2) ^^^
          bits ((read 2).getLsbD 0) ((read 2).getLsbD 2) ((read 2).getLsbD 1)) ^^^
          bits ((read 4).getLsbD 2) ((read 4).getLsbD 0) ((read 4).getLsbD 1) := rfl
  unfold reconstruct fieldHistory field
  simp only [mix_zero, driven_correct scenario t 1 (by decide),
    driven_correct scenario t 2 (by decide), driven_correct scenario t 4 (by decide)]

private theorem reconstruct_causal (f g : Nat → Frame) (t : Nat)
    (agrees : ∀ s < t, f s = g s) : reconstruct f t = reconstruct g t := by
  have driven_same : ∀ k ≤ t, driven f k = driven g k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [driven, ih (Nat.le_of_succ_le hk), agrees k (Nat.lt_of_succ_le hk)]
  exact congrArg (fun w => field w 0) (driven_same t (Nat.le_refl t))

/-- With other sites initially at vacuum and their controls zero, the current
history at site zero determines its field at tick t using only ticks below t. -/
theorem known_neighbors_causal :
    ∃ decodeField : (Nat → Frame) → Nat → Frame,
      fieldHistory = decodeField ∘ visibleHistory ∧
      ∀ f g t, (∀ s < t, f s = g s) → decodeField f t = decodeField g t := by
  exact ⟨reconstruct, funext fun s => (reconstruct_exact s).symm, reconstruct_causal⟩

private def quiet : Cube := fun _ => vacuum
private def unknownNeighbor : Cube := fun i => if i = 1 then decode 2689 else vacuum
private def zeroSchedule : Schedule := fun _ _ => 0

private def twoFrames (w : Cube) : Frame × Frame :=
  (current (w 0), current (run zeroSchedule w 1 0))

private def nextAfterTwo (w : Cube) : Frame := current (run zeroSchedule w 2 0)
private def fieldAtOne (w : Cube) : Frame := field (run zeroSchedule w 1) 0

/-- An unknown initial neighboring archive invalidates two-frame prediction.
The examples also agree on every initial current frame and on the observed
site's complete cells through tick one. -/
theorem unknown_neighbor_nonrecovery :
    (∀ i, current (quiet i) = current (unknownNeighbor i)) ∧
    quiet 0 = unknownNeighbor 0 ∧
    run zeroSchedule quiet 1 0 = run zeroSchedule unknownNeighbor 1 0 ∧
    twoFrames quiet = (0, 0) ∧ twoFrames unknownNeighbor = (0, 0) ∧
    fieldAtOne quiet = 0 ∧ fieldAtOne unknownNeighbor = 2 ∧
    nextAfterTwo quiet = 0 ∧ nextAfterTwo unknownNeighbor = 2 ∧
    ¬∃ predict : Frame × Frame → Frame, nextAfterTwo = predict ∘ twoFrames := by
  have readQuiet : twoFrames quiet = (0, 0) := by decide +kernel
  have readUnknown : twoFrames unknownNeighbor = (0, 0) := by decide +kernel
  have nextQuiet : nextAfterTwo quiet = 0 := by decide +kernel
  have nextUnknown : nextAfterTwo unknownNeighbor = 2 := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, readQuiet, readUnknown,
    by decide +kernel, by decide +kernel, nextQuiet, nextUnknown, ?_⟩
  intro recovery
  have same := (target_recovery_criterion twoFrames nextAfterTwo).1.mp recovery
    (readQuiet.trans readUnknown.symm)
  rw [nextQuiet, nextUnknown] at same
  exact (by decide : (0 : Frame) ≠ 2) same

end FixedCellCubeFixtures
