/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PaddingParametersMachine
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Parameters Machine for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.PaddingScan

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace GraphDomination45946.MachinePadding

open Complexity StackProgram
open Complexity.StackMachine (Registers)

theorem sourceCutoffNat_le (m : Nat) : sourceCutoffNat m ≤ 16*m+1 := by
  unfold sourceCutoffNat
  dsimp only
  have h := Nat.sqrt_le_self (16*m)
  split <;> omega

def cutoffFuel (m : Nat) := 16*m+2

def cutoffProgram := scan 16 1 false
def cutoffStack := scanStack 16 1 false
def cutoffBound (m : Nat) := scanBound 16 1 (cutoffFuel m)

theorem cutoffBound_polynomial : PolynomialBound cutoffBound :=
  (scanBound_polynomial 16 1).comp
    (((PolynomialBound.constant 16).mul PolynomialBound.identity).add
      (PolynomialBound.constant 2))

theorem firstWithin_cutoff (m : Nat) :
    firstWithin (fun i => decide (16*m ≤ i^2)) 0 (cutoffFuel m) =
      some (sourceCutoffNat m) := by
  apply firstWithin_eq_some.mpr
  have hub := sourceCutoffNat_le m
  refine ⟨Nat.zero_le _, by unfold cutoffFuel; omega, ?_, ?_⟩
  · rw [decide_eq_true_eq, ← sourceCutoff_le_iff_squared, sourceCutoffNat_eq]
  · intro j _ hj
    rw [decide_eq_false_iff_not, ← sourceCutoff_le_iff_squared]
    rw [sourceCutoffNat_eq] at hj
    exact Nat.not_le_of_lt hj

theorem exec_cutoff (m : Nat) (frame : Registers 14) :
    ∃ t ≤ cutoffBound m,
      Exec cutoffProgram cutoffProgram.start (scanRegisters frame m 0 0 (cutoffFuel m)) t
        (false, scanRegisters frame m (sourceCutoffNat m) (sourceCutoffNat m)
          (cutoffFuel m - (sourceCutoffNat m+1))) := by
  have hm : m ≤ cutoffFuel m := by unfold cutoffFuel; omega
  have he := exec_scan_found 16 1 m 0 false frame 0 (cutoffFuel m) (cutoffFuel m)
    (sourceCutoffNat m) (by simpa using hm) (by simp)
    (by simpa using firstWithin_cutoff m)
  simpa [cutoffProgram, cutoffBound, scanBound] using he

def firstCrossingProgram (a d : Nat) := scan (a^2) (d^2) true
def firstCrossingStack (a d : Nat) := scanStack (a^2) (d^2) true

def crossingSize (d m : Nat) :=
  (paddingOrderCoefficient d + 9*paddingPrimeCoefficient d + 20)*(m+1)

def crossingBound (a d m : Nat) := scanBound (a^2) (d^2) (crossingSize d m)

theorem crossingBound_polynomial (a d : Nat) : PolynomialBound (crossingBound a d) :=
  (scanBound_polynomial (a^2) (d^2)).comp
    ((PolynomialBound.constant _).mul (PolynomialBound.identity.add
      (PolynomialBound.constant 1)))

theorem firstWithin_crossing (a d m : Nat) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) :
    let q := paddingPrime d m
    firstWithin (fun i => decide (IntegerCrossing a d m q i)) 0 (8*q+1) =
      some (paddingIsolates a d m hd h₁ h₄) := by
  let q := paddingPrime d m
  have h := paddingIsolates_spec a d m hd h₁ h₄
  apply firstWithin_eq_some.mpr
  refine ⟨Nat.zero_le _, by omega, decide_eq_true h.2.2.1, ?_⟩
  exact fun j _ hj => decide_eq_false (h.2.2.2.1 j hj)

theorem crossing_caps (d m : Nat) :
    let q := paddingPrime d m
    paddedOrder m q 0 + (8*q+1) ≤ crossingSize d m ∧
    sourceCutoffNat m + q + 2 + (8*q+1) ≤ crossingSize d m := by
  let q := paddingPrime d m
  let C := paddingOrderCoefficient d
  let K := paddingPrimeCoefficient d
  have hq : q ≤ K*(m+1) := (paddingPrime_le d m).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_self _) _))
  have hn := paddedOrder_le_linear d m (8*q) le_rfl
  change paddedOrder m q (8*q) ≤ C*(m+1) at hn
  have hcut := sourceCutoffNat_le m
  change paddedOrder m q 0 + (8*q+1) ≤ (C+9*K+20)*(m+1) ∧
    sourceCutoffNat m + q + 2 + (8*q+1) ≤ (C+9*K+20)*(m+1)
  simp only [Nat.add_mul, Nat.mul_assoc]
  unfold paddedOrder at hn ⊢
  omega

/-- The counted crossing scan retains the graph payload frame and produces
both the exact isolate count and the final padded order in unary. -/
theorem exec_firstCrossing (a d m : Nat) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) (frame : Registers 14) :
    let q := paddingPrime d m
    let t := paddingIsolates a d m hd h₁ h₄
    ∃ time ≤ crossingBound a d m,
      Exec (firstCrossingProgram a d) (firstCrossingProgram a d).start
        (scanRegisters frame (paddedOrder m q 0) (sourceCutoffNat m+q+2) 0 (8*q+1)) time
        (false, scanRegisters frame (paddedOrder m q t) (sourceCutoffNat m+q+2+t) t (8*q-t)) := by
  let q := paddingPrime d m
  let t := paddingIsolates a d m hd h₁ h₄
  let n := crossingSize d m
  have hc := crossing_caps d m
  have hfirst : firstWithin
      (fun i => decide (a^2*(paddedOrder m q 0 + true.toNat*i) ≤
        d^2*(sourceCutoffNat m+q+2+i)^2)) 0 (8*q+1) = some t := by
    simpa [IntegerCrossing, paddedOrder] using firstWithin_crossing a d m hd h₁ h₄
  obtain ⟨time,ht,he⟩ := exec_scan_found (a^2) (d^2) (paddedOrder m q 0)
    (sourceCutoffNat m+q+2) true frame 0 (8*q+1) n t
    (by simpa using hc.1) (by simpa using hc.2) hfirst
  have hbudget : 8*q+1 ≤ n := by change _ ≤ crossingSize d m; omega
  have hsub : 8*q+1 - (t-0+1) = 8*q-t := by omega
  rw [hsub] at he
  refine ⟨time, ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hbudget) _), ?_⟩
  simpa [firstCrossingProgram, paddedOrder] using he

end GraphDomination45946.MachinePadding
