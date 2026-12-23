/- GID: D5/S3/StatisticalMechanics/CellularAutomata/TransitionShells
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/TransitionShells
   mirror-E: none(waiver:pure-structural-proof)
   anchors: []
   utility: none
   digest: Ordered binary transitions are stratified by Hamming distance, including the interleaved three-axis code. -/

import D5.S0.Conventions.PairedRadixAddresses
import Mathlib.Data.Fintype.Powerset
import Mathlib.InformationTheory.Hamming
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

namespace D5.S3.StatisticalMechanics.CellularAutomata.TransitionShells

abbrev Frame (n : ℕ) := Fin n → Fin 2

private def changed (p q : Frame n) : Finset (Fin n) :=
  Finset.univ.filter fun i => p i ≠ q i

private theorem complement_ne (a : Fin 2) : 1 - a ≠ a := by
  fin_cases a <;> decide

private theorem complement_of_ne (a b : Fin 2) (h : a ≠ b) : 1 - a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- Record the changed positions and keep the complete earlier frame. -/
private def pairEquiv (n : ℕ) : Frame n × Frame n ≃ Finset (Fin n) × Frame n where
  toFun f := (changed f.1 f.2, f.1)
  invFun p := (p.2, fun i => if i ∈ p.1 then 1 - p.2 i else p.2 i)
  left_inv f := by
    refine Prod.ext (by rfl) ?_
    funext i
    by_cases h : f.1 i = f.2 i
    · simp [changed, h]
    · simpa [changed, h] using complement_of_ne _ _ h
  right_inv p := by
    refine Prod.ext ?_ (by rfl)
    ext i
    by_cases hi : i ∈ p.1
    · have h := Ne.symm (complement_ne (p.2 i))
      simp [changed, hi, h]
    · simp [changed, hi]

/-- A pair of binary frames at Hamming distance r is determined by its first frame
and an r-element subset of the axes. -/
theorem transition_shell_card (n r : ℕ) :
    Nat.card {p : Frame n × Frame n // hammingDist p.1 p.2 = r} = 2 ^ n * n.choose r := by
  let e := (pairEquiv n).subtypeEquiv
    (p := fun p => hammingDist p.1 p.2 = r)
    (q := fun p => p.1.card = r) fun _ => Iff.rfl
  rw [Nat.card_congr (e.trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun s : Finset (Fin n) => s.card = r))),
    Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_finset_len,
    Fintype.card_fin, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.mul_comm]

private def axes : PairedRadixAddresses.Word 2 ≃ Frame 3 where
  toFun w := ![w.1, w.2.1, w.2.2]
  invFun w := (w 0, w 1, w 2)
  left_inv := by rintro ⟨_, _, _⟩; rfl
  right_inv w := by funext i; fin_cases i <;> rfl

/-- Read a state's past and present axes using the actual interleaved word code. -/
def packedTransitionWeight (w : Fin 64) : ℕ :=
  let frames := (PairedRadixAddresses.interleaved 2).symm w
  hammingDist (axes frames.1) (axes frames.2)

theorem packed_transition_shell_card (r : ℕ) :
    Nat.card {w : Fin 64 // packedTransitionWeight w = r} = 8 * (3 : ℕ).choose r := by
  let e := (PairedRadixAddresses.interleaved 2).symm.trans (Equiv.prodCongr axes axes)
  rw [Nat.card_congr (e.subtypeEquiv (p := fun w => packedTransitionWeight w = r)
    (q := fun p => hammingDist p.1 p.2 = r) fun _ => Iff.rfl)]
  exact transition_shell_card 3 r

end D5.S3.StatisticalMechanics.CellularAutomata.TransitionShells
