/- GID: D5/S3/ObserverMemory/FeistelCells/CoupledCube
   generality: I
   mirror-B: D5/B/S3/ObserverMemory/FeistelCells/CoupledCube
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/ObserverMemory/FeistelCells/CoupledCube.claim; result=D5/S3/ObserverMemory/FeistelCells/CoupledCube.result; claim=D5/S3/ObserverMemory/FeistelCells/CoupledCube.claim
   digest: Eight coupled 12-bit cells have 2^8 twin worlds with one record of period three. -/

import D5.S3.ObserverMemory.FeistelCells.Indistinguishability
import Mathlib.Data.Set.Card

/-!
# Eight coupled cells

The cells sit on the vertices of a cube, indexed by `0, …, 7`. The flux of the cell `i` is a sum of
permuted public words of its three neighbours `i ⊕ 1`, `i ⊕ 2`, `i ⊕ 4`.

* `twinWorlds_record`: the `2 ^ 8` states in which every cell is `(p, n, u) = (0, 2, 37)` or
  `(0, 2, 38)` have the same public record of all eight cells for all time, of period three.
* `result`: the assertion `claim`, that the public record of the cube determines the private word of
  some cell, is false. Two twin worlds that differ in every private word refute it.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace D5.S3.ObserverMemory.FeistelCells.CoupledCube

open D5.S3.ObserverMemory.FeistelCells.Indistinguishability

section Cube

/-- A state of the cube: one state of the 12-bit cell on each of eight vertices. -/
abbrev Cube := Fin 8 → State 3

/-- The sum of three public words, the first with the axes `0, 1` exchanged, the second with the
axes `1, 2` exchanged, the third rotated. -/
def coupling (x y z : Bits 3) : Bits 3 :=
  ![x 1, x 0, x 2] + ![y 0, y 2, y 1] + ![z 2, z 0, z 1]

/-- The flux on the cell `i`: the coupling of the public words of `i ⊕ 1`, `i ⊕ 2`, `i ⊕ 4`. -/
def cubeFlux (W : Cube) (i : Fin 8) : Bits 3 :=
  coupling (W (i ^^^ 1)).2.1 (W (i ^^^ 2)).2.1 (W (i ^^^ 4)).2.1

/-- One tick of the cube with zero masks. -/
def cubeTick (W : Cube) : Cube := fun i => ringTick (cubeFlux W i) (W i)

/-- The state of one cell with the numbers `p = p₀ + 2 p₁ + 4 p₂`, `n = n₀ + 2 n₁ + 4 n₂` and
`u = m₀ + 4 m₁ + 16 m₂`. -/
def cellOfNumbers (p n u : ℕ) : State 3 :=
  (![(p : ZMod 2), (p / 2 : ℕ), (p / 4 : ℕ)], ![(n : ZMod 2), (n / 2 : ℕ), (n / 4 : ℕ)],
    ![Fin.ofNat 4 u, Fin.ofNat 4 (u / 4), Fin.ofNat 4 (u / 16)])

/-- The world states whose cells are each `(p, n, u) = (0, 2, 37)` or `(0, 2, 38)`. -/
def twinWorlds : Set Cube := {W | ∀ i, W i = cellOfNumbers 0 2 37 ∨ W i = cellOfNumbers 0 2 38}

/-- The states of one cell of a twin world at the times `0, 1, 2`. -/
private def orbit (b : Bool) : ZMod 3 → State 3 :=
  ![(0, ![0, 1, 0], ![cond b 2 1, 1, 2]), (![0, 1, 0], ![0, 1, 0], ![cond b 2 3, 3, 2]),
    (![0, 1, 0], 0, ![cond b 2 0, 0, 2])]

private def orbitFlux : ZMod 3 → Bits 3 := ![![1, 0, 0], ![1, 0, 0], 0]

private lemma orbit_flux : ∀ (τ : ZMod 3) (a b c : Bool),
    coupling (orbit a τ).2.1 (orbit b τ).2.1 (orbit c τ).2.1 = orbitFlux τ := by
  decide +kernel

private lemma orbit_tick : ∀ (τ : ZMod 3) (b : Bool),
    ringTick (orbitFlux τ) (orbit b τ) = orbit b (τ + 1) := by
  decide +kernel

private lemma orbit_output : ∀ (τ : ZMod 3) (b : Bool), output (orbit b τ) =
    (![(0, ![0, 1, 0]), (![0, 1, 0], ![0, 1, 0]), (![0, 1, 0], 0)] :
      ZMod 3 → Bits 3 × Bits 3) τ := by
  decide +kernel

private lemma exists_orbit {W : Cube} (hW : W ∈ twinWorlds) :
    ∃ b : Fin 8 → Bool, ∀ t : ℕ, cubeTick^[t] W = fun i => orbit (b i) t := by
  have h1 : ∀ i, ∃ b, W i = orbit b 0 := by
    intro i
    rcases hW i with h | h
    · exact ⟨false, h.trans (by decide +kernel)⟩
    · exact ⟨true, h.trans (by decide +kernel)⟩
  choose b hb using h1
  refine ⟨b, fun t => ?_⟩
  induction t with
  | zero =>
    funext i
    rw [Function.iterate_zero, id, hb, Nat.cast_zero]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    rw [cubeTick, cubeFlux, orbit_flux, orbit_tick, Nat.cast_succ]

private theorem cube_record {W : Cube} (hW : W ∈ twinWorlds) (t : ℕ) (i : Fin 8) :
    output (cubeTick^[t] W i) = (![(0, ![0, 1, 0]), (![0, 1, 0], ![0, 1, 0]), (![0, 1, 0], 0)] :
      ZMod 3 → Bits 3 × Bits 3) (t : ZMod 3) := by
  obtain ⟨b, hb⟩ := exists_orbit hW
  rw [hb, orbit_output]

private theorem ncard_twinWorlds : twinWorlds.ncard = 2 ^ 8 := by
  have h1 : twinWorlds = ↑(Fintype.piFinset fun _ : Fin 8 =>
      ({cellOfNumbers 0 2 37, cellOfNumbers 0 2 38} : Finset (State 3))) := by
    ext W
    simp only [twinWorlds, Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset,
      Finset.mem_insert, Finset.mem_singleton]
  have h2 : cellOfNumbers 0 2 37 ≠ cellOfNumbers 0 2 38 := by decide +kernel
  rw [h1, Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_pair h2,
    Finset.card_univ, Fintype.card_fin]

/-- **A hidden cube.** There are `2 ^ 8` twin worlds, and with zero masks in every twin world each
of the eight cells has the public words `(p, n) = (000, 010), (010, 010), (010, 000)` at the times
`t ≡ 0, 1, 2 (mod 3)`. So all twin worlds have the same public record for all time, of period
three. -/
theorem twinWorlds_record :
    twinWorlds.ncard = 2 ^ 8 ∧ ∀ W ∈ twinWorlds, ∀ (t : ℕ) (i : Fin 8),
      output (cubeTick^[t] W i) = (![(0, ![0, 1, 0]), (![0, 1, 0], ![0, 1, 0]), (![0, 1, 0], 0)] :
        ZMod 3 → Bits 3 × Bits 3) (t : ZMod 3) :=
  ⟨ncard_twinWorlds, fun _ hW t i => cube_record hW t i⟩

/-- The assertion that the public record of the cube shows the private word of some cell: two worlds
with the same public words of all eight cells for all time have the same private word on at least
one cell. -/
def claim : Prop :=
  ∀ W W' : Cube, (∀ (t : ℕ) (i : Fin 8), output (cubeTick^[t] W i) = output (cubeTick^[t] W' i)) →
    ∃ i, (W i).2.2 = (W' i).2.2

/-- The public record of the cube does not show the private word of any cell. The twin world with
`u = 37` on all cells and the twin world with `u = 38` on all cells have the same record, and their
private words differ on every cell. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨-, hrec⟩ := twinWorlds_record
  obtain ⟨-, hi⟩ := h (fun _ => cellOfNumbers 0 2 37) (fun _ => cellOfNumbers 0 2 38) fun t i =>
    (hrec _ (fun _ => Or.inl rfl) t i).trans (hrec _ (fun _ => Or.inr rfl) t i).symm
  exact absurd hi (by decide +kernel)

end Cube

end D5.S3.ObserverMemory.FeistelCells.CoupledCube
