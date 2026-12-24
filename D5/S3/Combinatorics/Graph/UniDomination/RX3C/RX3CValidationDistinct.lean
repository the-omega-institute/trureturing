/- GID: D5/S3/Combinatorics/Graph/UniDomination/RX3C/RX3CValidationDistinct
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: RX3 C Validation Distinct for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.RX3C.RX3CValidationCounts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Foucaud45946.Machine
open Complexity GraphDomination45946.MachinePadding CellBlock
open Complexity.StackMachine (set)

private def sameColumn : CellBlock :=
  choose (indexedBit 7 10) (indexedBit 8 10) (negate (indexedBit 8 10))

private theorem run_sameColumn (r : CellRegisters) (n i j x bound : Nat)
    (frame : ValidationFrame r n bound) (hi : i < n) (hj : j < n) (hx : x < n)
    (h₇ : r 7 = Unary i) (h₈ : r 8 = Unary j) (h₁₀ : r 10 = Unary x) :
    Run sameColumn r (decide (incidenceBit (r 11) n i x = incidenceBit (r 11) n j x))
      r (2*bitCost bound+1) := by
  have a := frame.read 7 10 (Or.inl rfl) (Or.inr (Or.inr rfl)) i x hi hx h₇ h₁₀
  have b := frame.read 8 10 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) j x hj hx h₈ h₁₀
  have hcost : bitCost bound+(bitCost bound+1) = 2*bitCost bound+1 := by omega
  rw [← hcost]
  generalize incidenceBit (r 11) n i x = l at a ⊢
  generalize incidenceBit (r 11) n j x = m at b ⊢
  cases l
  · cases m <;> exact a.onFalse (yes := indexedBit 8 10) (run_negate b)
  · cases m <;> exact (a.onTrue (no := negate (indexedBit 8 10)) b).weaken (by omega)

private def rowsDiffer : CellBlock := negate (scanAll 10 sameColumn)

def differenceCost (bound : Nat) : Nat := scanCost bound (2*bitCost bound+1)+1

def RowsDifferAt (data : Word) (n i j : Nat) : Prop :=
  ∃ x : Fin n, incidenceBit data n i x.val ≠ incidenceBit data n j x.val

instance (data : Word) (n i j : Nat) : Decidable (RowsDifferAt data n i j) := by
  unfold RowsDifferAt
  infer_instance

private theorem run_rowsDiffer (r : CellRegisters) (n i j bound : Nat)
    (frame : ValidationFrame r n bound) (hbound : n ≤ bound) (hi : i < n) (hj : j < n)
    (h₇ : r 7 = Unary i) (h₈ : r 8 = Unary j) (h₁₀ : r 10 = []) :
    Run rowsDiffer r (decide (RowsDifferAt (r 11) n i j)) r (differenceCost bound) := by
  let good := fun x => incidenceBit (r 11) n i x = incidenceBit (r 11) n j x
  have e := run_scanAll 10 sameColumn r good n bound (2*bitCost bound+1)
    (by decide) (by decide) frame.empty5 h₁₀ frame.order hbound (by
      intro x hx
      simpa [good] using run_sameColumn (set r 10 (Unary x)) n i j x bound
        (frame.setIndex (Or.inr (Or.inr rfl)) x) hi hj hx (by simp [h₇]) (by simp [h₈]) (by simp))
  have hbit : (!(decide (∀ x : Fin n, good x.val))) = decide (RowsDifferAt (r 11) n i j) := by
    have hiff : (¬ ∀ x : Fin n, good x.val) ↔ RowsDifferAt (r 11) n i j := by
      rw [not_forall]
      rfl
    by_cases h : ∀ x : Fin n, good x.val
    · simp [h,← hiff]
    · simp [h,← hiff]
  rw [← hbit]
  exact run_negate e

private def checkPair : CellBlock :=
  choose (compareSub false 7 8 9) (CellBlock.halt true) rowsDiffer

def pairCost (bound : Nat) : Nat := 8*bound+8+differenceCost bound+1

private theorem run_checkPair (r : CellRegisters) (n i j bound : Nat)
    (frame : ValidationFrame r n bound) (hbound : n ≤ bound) (hi : i < n) (hj : j < n)
    (h₇ : r 7 = Unary i) (h₈ : r 8 = Unary j) (h₁₀ : r 10 = []) (h₉ : r 9 = []) :
    Run checkPair r (decide (i < j → RowsDifferAt (r 11) n i j)) r (pairCost bound) := by
  have e : Run (compareSub false 7 8 9) r (decide (j ≤ i)) r (8*bound+8) := by
    have a := run_compareSub false 7 8 9 (by decide) (by decide) (by decide) r i j h₇ h₈ h₉
    simp only [Bool.false_and,Bool.false_eq_true,ite_false] at a
    exact a.weaken (by have := Nat.min_le_left i j; omega)
  by_cases hjle : j ≤ i
  · have hlt : ¬ i < j := by omega
    rw [decide_eq_true hjle] at e
    simp only [hlt,false_implies,decide_true]
    exact (e.onTrue (no := rowsDiffer) (run_halt true r)).weaken (by unfold pairCost; omega)
  · have hlt : i < j := by omega
    rw [decide_eq_false hjle] at e
    simp only [hlt,true_implies]
    exact (e.onFalse (yes := CellBlock.halt true)
      (run_rowsDiffer r n i j bound frame hbound hi hj h₇ h₈ h₁₀)).weaken (by
        unfold pairCost
        omega)

private def checkAgainst : CellBlock := scanAll 8 checkPair

private theorem run_checkAgainst (r : CellRegisters) (n i bound : Nat)
    (frame : ValidationFrame r n bound) (hbound : n ≤ bound) (hi : i < n)
    (h₇ : r 7 = Unary i) (h₈ : r 8 = []) (h₁₀ : r 10 = []) (h₉ : r 9 = []) :
    Run checkAgainst r (decide (∀ j : Fin n, i < j.val → RowsDifferAt (r 11) n i j.val))
      r (scanCost bound (pairCost bound)) := by
  apply run_scanAll 8 checkPair r (fun j => i < j → RowsDifferAt (r 11) n i j) n bound
    (pairCost bound) (by decide) (by decide) frame.empty5 h₈ frame.order hbound
  intro j hj
  simpa using run_checkPair (set r 8 (Unary j)) n i j bound
    (frame.setIndex (Or.inr (Or.inl rfl)) j) hbound hi hj (by simp [h₇]) (by simp)
    (by simp [h₁₀]) (by simp [h₉])

/-- Compare each unordered row pair once and exit once a duplicate is found. -/
def checkDistinct : CellBlock := scanAll 7 checkAgainst

def distinctCost (bound : Nat) : Nat := scanCost bound (scanCost bound (pairCost bound))

theorem run_checkDistinct (r : CellRegisters) (n bound : Nat)
    (frame : ValidationFrame r n bound) (hbound : n ≤ bound)
    (h₇ : r 7 = []) (h₈ : r 8 = []) (h₁₀ : r 10 = []) (h₉ : r 9 = []) :
    Run checkDistinct r
      (decide (∀ i j : Fin n, i.val < j.val → RowsDifferAt (r 11) n i.val j.val))
      r (distinctCost bound) := by
  apply run_scanAll 7 checkAgainst r
    (fun i => ∀ j : Fin n, i < j.val → RowsDifferAt (r 11) n i j.val) n bound
    (scanCost bound (pairCost bound)) (by decide) (by decide) frame.empty5 h₇ frame.order hbound
  intro i hi
  simpa using run_checkAgainst (set r 7 (Unary i)) n i bound
    (frame.setIndex (Or.inl rfl) i) hbound hi (by simp) (by simp [h₈]) (by simp [h₁₀])
    (by simp [h₉])

theorem distinctRows_iff (p : Nat) (data : Word) :
    (∀ i j : Fin (3*p), i.val < j.val → RowsDifferAt data (3*p) i.val j.val) ↔
    (∀ i j : Fin (3*p), i ≠ j → ∃ x, payloadBits p data i x ≠ payloadBits p data j x) := by
  simp only [RowsDifferAt, payloadBits_eq_incidenceBit]
  constructor
  · intro h i j hij
    have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact h i j hlt
    · obtain ⟨x,hx⟩ := h j i hgt
      exact ⟨x,Ne.symm hx⟩
  · intro h i j hij
    exact h i j (fun e => (ne_of_lt hij) (congrArg Fin.val e))

end Foucaud45946.Machine
