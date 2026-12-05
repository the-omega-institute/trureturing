/- GID: D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation
   mirror-E: none(waiver:symbolic-affine-cycle-separation)
   anchors: []
   utility: none
   digest: Affine cycle-law character discrepancies reduce to exact endpoint parity witnesses. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace D5.S3.Combinatorics.Graph.Incidence.AffineCycleSeparation

abbrev Bit := ZMod 2
def paritySign (b : Bit) : ℤ := if b = 0 then 1 else -1

private theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  have h := ZMod.val_lt x
  have hv : x.val = 0 ∨ x.val = 1 := by omega
  rcases hv with h | h
  · exact Or.inl ((ZMod.val_eq_zero x).mp h)
  · exact Or.inr (ZMod.val_injective 2 (h.trans (by decide : (1 : Bit).val = 1).symm))

def cutMoment (inCut : Bool) (shift : Bit) : ℤ :=
  if inCut then paritySign shift else 0

/-- Both membership tests may be made via graph cycle bases; the signed term
needs only a cut of the first input, even when the second cut test fails. -/
theorem disagree (g h : Bool) (u v : Bit) :
    cutMoment g u ≠ cutMoment h v ↔
        (g = true ∧ h = false) ∨ (h = true ∧ g = false) ∨ (g = true ∧ u+v = 1) := by
  rcases bit_cases u with rfl | rfl <;> rcases bit_cases v with rfl | rfl <;>
    cases g <;> cases h <;> decide

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
def cut (s t : E → V) (p : V → Bit) (e : E) : Bit :=
  p (s e) + p (t e)

def boundary (s t : E → V) (x : E → Bit) (v : V) : Bit :=
  ∑ e, ((if s e = v then x e else 0) + (if t e = v then x e else 0))

theorem cut_pairing (s t : E → V) (x : E → Bit) (p : V → Bit) :
    (∑ e, cut s t p e * x e) = ∑ v, p v * boundary s t x v := by
  classical
  unfold cut boundary
  simp only [Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun v e => p v * (if s e = v then x e else 0)),
      Finset.sum_comm (f := fun v e => p v * (if t e = v then x e else 0))]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro e _ <;>
    simp only [mul_ite, mul_zero] <;> rw [Finset.sum_ite_eq] <;> simp

theorem shifts_add (x y z : E → Bit) :
    (∑ e, x e * y e) + (∑ e, x e * z e) = ∑ e, x e * (y e + z e) :=
  by simp [mul_add, Finset.sum_add_distrib]

theorem witness_iff_parities (s t : E → V) (p : V → Bit) (y : E → Bit) :
    ((∑ e, cut s t p e) = 0 ∧ (∑ e, cut s t p e * y e) = 1) ↔
    ((∑ v, p v * boundary s t (fun _ => 1) v) = 0 ∧
      (∑ v, p v * boundary s t y v) = 1) := by
  rw [← cut_pairing s t (fun _ => 1), ← cut_pairing s t y]
  simp

theorem paritySign_add (x y : Bit) : paritySign (x+y) = paritySign x * paritySign y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;> decide

/-- Exact unnormalized character moment of a uniform affine translate. -/
theorem affineMoment {A : Type*} [AddCommGroup A] [Fintype A]
    (chi : A →+ Bit) (shift : Bit) :
    (∑ z, paritySign (chi z + shift)) =
      if ∀ z, chi z = 0 then (Fintype.card A : ℤ) * paritySign shift else 0 := by
  classical
  by_cases h : ∀ z, chi z = 0
  · simp [h]
  · have hex : ∃ a, chi a ≠ 0 := by
      by_contra H
      exact h (fun a => Classical.byContradiction (fun ha => H ⟨a,ha⟩))
    obtain ⟨a, ha⟩ := hex
    have ha' : chi a = 1 := (bit_cases (chi a)).resolve_left ha
    have hsum := Fintype.sum_equiv (Equiv.addRight a) (fun z => paritySign (chi z + chi a + shift)) (fun z => paritySign (chi z + shift)) (by intro z; simp)
    have hp (z : A) :
        paritySign (chi z + chi a + shift) = -paritySign (chi z + shift) := by
      rw [add_right_comm, paritySign_add, ha']
      change _ * (-1) = _
      ring
    simp only [hp, Finset.sum_neg_distrib] at hsum
    have hz : (if ∀ z, chi z = 0 then (Fintype.card A : ℤ) * paritySign shift else 0) = 0 := by simp [h]
    rw [hz]
    omega

end D5.S3.Combinatorics.Graph.Incidence.AffineCycleSeparation
