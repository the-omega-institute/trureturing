/- GID: D5/S3/StatisticalMechanics/CellularAutomata/FixedCellCubeFixtures
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/FixedCellCubeFixtures
   mirror-E: none(waiver:causal-cube-reconstruction)
   anchors: []
   utility: none
   digest: Causal field reconstruction and archive-sensitive prediction on the eight-site cube. -/

import D5.S3.StatisticalMechanics.CellularAutomata.FixedCellReconstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FixedCellCubeFixtures

open FixedCellReconstruction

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

private def replaceArchive (w : Cube) (archive : Frame) : Cube :=
  fun i => if i = 1 then (archive, current (w i), control (w i)) else w i

private def swapXY (x : Frame) : Frame := bits (x.getLsbD 1) (x.getLsbD 0) (x.getLsbD 2)

private theorem swapXY_cancel (x : Frame) : swapXY (swapXY x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl <;>
    simp only [swapXY, bits, BitVec.getLsbD_append, BitVec.getLsbD_ofBool] <;> rfl

private theorem current_replaceArchive (w : Cube) (archive : Frame) (i : Site) :
    current (replaceArchive w archive i) = current (w i) := by
  by_cases hi : i = 1 <;> simp [replaceArchive, hi, current]

private theorem field_replaceArchive (w : Cube) (archive : Frame) (i : Site) :
    field (replaceArchive w archive) i = field w i := by
  unfold field
  congr 1
  exact funext (current_replaceArchive w archive)

private theorem first_elsewhere (w : Cube) (archive : Frame) (δ : Site → Control)
    (i : Site) (hi : i ≠ 1) :
    worldStep phase mix δ (replaceArchive w archive) i = worldStep phase mix δ w i := by
  change cellStep phase (field (replaceArchive w archive) i) (δ i)
      (replaceArchive w archive i) = cellStep phase (field w i) (δ i) (w i)
  rw [field_replaceArchive]
  simp [replaceArchive, hi]

private theorem first_neighbor_distinct (w : Cube) (archive : Frame) (δ : Site → Control)
    (changed : archive ≠ past (w 1)) :
    current (worldStep phase mix δ (replaceArchive w archive) 1) ≠
      current (worldStep phase mix δ w 1) := by
  intro eq
  change current (cellStep phase (field (replaceArchive w archive) 1)
      (δ 1) (replaceArchive w archive 1)) =
    current (cellStep phase (field w 1) (δ 1) (w 1)) at eq
  rw [field_replaceArchive] at eq
  simp only [replaceArchive, cellStep, past, current, FixedCellReconstruction.control] at eq
  exact changed ((BitVec.xor_left_inj _).mp ((BitVec.xor_left_inj _).mp eq))

private theorem field_neighbor_distinct (w : Cube) (archive : Frame) (δ : Site → Control)
    (changed : archive ≠ past (w 1)) :
    field (worldStep phase mix δ (replaceArchive w archive)) 0 ≠
      field (worldStep phase mix δ w) 0 := by
  intro eq
  have h2 := first_elsewhere w archive δ 2 (by decide)
  have h4 := first_elsewhere w archive δ 4 (by decide)
  have mixer (a : Cube) : field a 0 =
      (swapXY (current (a 1)) ^^^
        bits ((current (a 2)).getLsbD 0) ((current (a 2)).getLsbD 2)
          ((current (a 2)).getLsbD 1)) ^^^
        bits ((current (a 4)).getLsbD 2) ((current (a 4)).getLsbD 0)
          ((current (a 4)).getLsbD 1) := rfl
  rw [mixer, mixer, h2, h4] at eq
  have mapped := (BitVec.xor_left_inj _).mp ((BitVec.xor_left_inj _).mp eq)
  have original := congrArg swapXY mapped
  rw [swapXY_cancel, swapXY_cancel] at original
  exact first_neighbor_distinct w archive δ changed original

/-- Changing only the initial archive at a direct neighbor preserves all
initial currents and the entire observed cell through tick one, but changes
its second current whenever the archive differs. The two rewrite vectors are
arbitrary and are shared between both runs. -/
theorem unknown_neighbor_nonrecovery
    (w : Cube) (archive : Frame) (first second : Site → Control)
    (changed : archive ≠ past (w 1)) :
    let w' := replaceArchive w archive
    (∀ i, current (w' i) = current (w i)) ∧
      w' 0 = w 0 ∧
      worldStep phase mix first w' 0 = worldStep phase mix first w 0 ∧
      current (worldStep phase mix second (worldStep phase mix first w') 0) ≠
        current (worldStep phase mix second (worldStep phase mix first w) 0) := by
  dsimp only
  have firstEqual := first_elsewhere w archive first 0 (by decide)
  refine ⟨current_replaceArchive w archive, by simp [replaceArchive], firstEqual, ?_⟩
  intro eq
  change current (cellStep phase (field (worldStep phase mix first (replaceArchive w archive)) 0)
      (second 0) (worldStep phase mix first (replaceArchive w archive) 0)) =
    current (cellStep phase (field (worldStep phase mix first w) 0) (second 0)
      (worldStep phase mix first w 0)) at eq
  rw [firstEqual] at eq
  simp only [cellStep, current] at eq
  exact field_neighbor_distinct w archive first changed ((BitVec.xor_right_inj _).mp eq)

end FixedCellCubeFixtures
