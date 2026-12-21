/- GID: D5/S3/Combinatorics/Graph/UniDomination/Machine/PackingThreshold
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Packing Threshold for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.Machine.MatrixParser
import D5.S0.Computability.BinaryMachine.StackCompare

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace GraphDomination45946.MachineVerifier

open Complexity StackProgram
open Complexity.StackMachine (branch)

def countCoverage : Program 6 (Fin 3) where
  start := 0
  code q := if q = 0 then .pop 4 2 0 1
    else if q = 1 then .push 0 true 0
    else .halt true

theorem exec_countCoverage (r : R) (bits : Word) (hbits : r 4 = bits) :
    ∃ t, t ≤ 2 * bits.length + 2 ∧
      Exec countCoverage 0 r t
        (true, StackMachine.set (StackMachine.set r 4 []) 0
          (List.replicate (bits.count true) true ++ r 0)) := by
  induction bits generalizing r with
  | nil =>
    have hset : StackMachine.set r 4 [] = r := by rw [← hbits, StackWords.set_unchanged]
    simp only [List.count_nil, List.replicate_zero, List.nil_append, hset, StackWords.set_unchanged]
    refine ⟨2, by simp, ?_⟩
    exact .next (q' := 2) (r' := r) (by simp [StackProgram.step, countCoverage, branch, hbits, hset]) (.halt rfl)
  | cons b bits ih =>
    let s := StackMachine.set r 4 bits
    have hs : s 0 = r 0 := by simp [s]
    cases b with
    | false =>
      obtain ⟨t, ht, he⟩ := ih s (by simp [s])
      have hstep : StackProgram.step countCoverage 0 r = .inr (0, s) := by
        simp [StackProgram.step, countCoverage, hbits, branch, s]
      refine ⟨t + 1, by simp; omega, ?_⟩
      simpa [s, hs] using Exec.next hstep he
    | true =>
      let u := StackMachine.set s 0 (true :: s 0)
      obtain ⟨t, ht, he⟩ := ih u (by simp [u, s])
      have hstep : StackProgram.step countCoverage 0 r = .inr (1, s) := by
        simp [StackProgram.step, countCoverage, hbits, branch, s]
      have hpush : StackProgram.step countCoverage 1 s = .inr (0, u) := by
        simp [StackProgram.step, countCoverage, u]
      refine ⟨t + 2, by simp; omega, ?_⟩
      have h := Exec.next hstep (Exec.next hpush he)
      have hout :
          StackMachine.set (StackMachine.set u 4 []) 0 (List.replicate (bits.count true) true ++ u 0) =
          StackMachine.set (StackMachine.set r 4 []) 0 (List.replicate ((true :: bits).count true) true ++ r 0) := by
        funext j
        fin_cases j <;>
          simp [u, s, ← List.replicate_append_replicate, List.count_cons, List.append_assoc]
      rw [hout] at h
      exact h

def thresholdCompare (a d : Nat) := seq (StackPower.power (a^2) 1)
  (seq (StackWords.transfer (k := 6) 3 1)
    (seq (StackControl.moveWord (k := 6) 0 2 6)
      (seq (StackPower.power (d^2) 2) (StackCompare.check (k := 6) 1 3))))

def thresholdCompareEncoding (a d : Nat) := (StackPower.encoding (a^2) 1).sum
  ((Encoding.fin 3).sum (StackControl.moveEncoding.sum
    ((StackPower.encoding (d^2) 2).sum (Encoding.fin 3))))

def thresholdProgram (a d : Nat) := seq (stop 6 (decide (0 < d)))
  (seq countCoverage (thresholdCompare a d))

def thresholdEncoding (a d : Nat) := Encoding.unit.sum
  ((Encoding.fin 2).sum (thresholdCompareEncoding a d))

private theorem power_time_mono (c e : Nat) {m n : Nat} (hmn : m ≤ n) :
    StackPower.time c e m ≤ StackPower.time c e n := by
  induction e with
  | zero => exact Nat.le_refl _
  | succ e ih =>
    have hpow : m ^ e ≤ n ^ e := Nat.pow_le_pow_left hmn _
    have hf : 11 * m + 9 ≤ 11 * n + 9 := by omega
    unfold StackPower.time
    exact Nat.add_le_add_right (Nat.add_le_add ih (Nat.mul_le_mul (Nat.mul_le_mul_left c hpow) hf)) _

def thresholdBound (a d n : Nat) : Nat :=
  StackPower.time (a^2) 1 n + StackPower.time (d^2) 2 n + (4 * a^2 + 7) * n + 14

theorem thresholdBound_polynomial (a d : Nat) : PolynomialBound (thresholdBound a d) :=
  (((StackPower.polynomialBound_time (a^2) 1).add (StackPower.polynomialBound_time (d^2) 2)).add
    ((PolynomialBound.constant (4 * a^2 + 7)).mul PolynomialBound.identity)).add
      (PolynomialBound.constant 14)

private theorem exec_thresholdCompare (a d n w : Nat) (hw : w ≤ n) :
    ∃ t out, t ≤ StackPower.time (a^2) 1 n + StackPower.time (d^2) 2 n +
        (4 * a^2 + 5) * n + 11 ∧
      Exec (thresholdCompare a d) (thresholdCompare a d).start
        (parsed n (List.replicate w true) []) t
        (decide (a^2 * n ≤ d^2 * w^2), out) := by
  let r := parsed n (List.replicate w true) []
  let lhs := a^2 * n
  let rhs := d^2 * w^2
  let s := StackMachine.set r 3 (List.replicate lhs true)
  let u := StackMachine.set r 1 (List.replicate lhs true)
  let v := parsed w [] (List.replicate lhs true)
  let z := StackMachine.set v 3 (List.replicate rhs true)
  have hleft : Exec (StackPower.power (a^2) 1) (StackPower.power (a^2) 1).start r
      (StackPower.time (a^2) 1 n) (true, s) := by
    simpa [lhs, s] using StackPower.exec_power (a^2) 1 n r rfl rfl rfl rfl rfl
  have hs₃ : s 3 = List.replicate lhs true := by simp [s]
  have hs₁ : s 1 = [] := rfl
  have hstore := StackWords.exec_transfer (k := 6) 3 1 (by decide) s
  have hsu : StackMachine.set (StackMachine.set s 3 []) 1 ((s 3).reverse ++ s 1) = u := by
    rw [hs₃, hs₁, List.reverse_replicate, List.append_nil]
    funext j
    fin_cases j <;> rfl
  have hstore' : Exec (StackWords.transfer (k := 6) 3 1) (StackWords.transfer (k := 6) 3 1).start
      s (2 * lhs + 2) (true, u) := by
    rw [hsu] at hstore
    simpa [hs₃, StackWords.transfer] using hstore
  have hmove := StackControl.exec_moveWord (k := 6) 0 2 6 (by decide) (by decide) (by decide) u (by rfl)
  have huv : StackMachine.set (StackMachine.set u 0 []) 2 (u 0) = v := by
    funext j
    fin_cases j <;> rfl
  have hu₀ : u 0 = List.replicate w true := rfl
  have hu₂ : u 2 = List.replicate n true := rfl
  rw [huv, hu₀, hu₂, List.length_replicate, List.length_replicate] at hmove
  have hright : Exec (StackPower.power (d^2) 2) (StackPower.power (d^2) 2).start v
      (StackPower.time (d^2) 2 w) (true, z) :=
    StackPower.exec_power (d^2) 2 w v rfl rfl rfl rfl rfl
  obtain ⟨t, out, ht, hcmp, _⟩ := StackCompare.exec_check (k := 6) 1 3 (by decide) z
  have hz₁ : z 1 = List.replicate lhs true := rfl
  have hz₃ : z 3 = List.replicate rhs true := rfl
  simp only [hz₁, hz₃, List.length_replicate] at ht hcmp
  have h := exec_seq _ _ hleft (exec_seq _ _ hstore' (exec_seq _ _ hmove (exec_seq _ _ hright hcmp)))
  have hp := power_time_mono (d^2) 2 hw
  refine ⟨_, out, ?_, h⟩
  rw [Nat.add_mul]
  dsimp [lhs] at ht ⊢
  rw [Nat.mul_assoc]
  omega

theorem exec_threshold (a d n : Nat) (bits : Word) (hsize : bits.length = n) :
    ∃ t out, t ≤ thresholdBound a d n ∧
      Exec (thresholdProgram a d) (thresholdProgram a d).start
        (StackMachine.set (parsed n [] []) 4 bits) t
        (decide (0 < d) && decide (a^2 * n ≤ d^2 * (bits.count true)^2), out) := by
  let r := StackMachine.set (parsed n [] []) 4 bits
  let w := bits.count true
  have hs := exec_stop 6 (decide (0 < d)) r
  by_cases hd : 0 < d
  · obtain ⟨t, ht, hcnt⟩ := exec_countCoverage r bits (by simp [r])
    have hstate : StackMachine.set (StackMachine.set r 4 []) 0 (List.replicate w true ++ r 0) =
        parsed n (List.replicate w true) [] := by
      funext j
      have hr₀ : r 0 = [] := rfl
      rw [hr₀, List.append_nil]
      fin_cases j <;> rfl
    rw [hstate] at hcnt
    have hw : w ≤ n := (List.count_le_length).trans_eq hsize
    obtain ⟨s, out, htime, he⟩ := exec_thresholdCompare a d n w hw
    have h := exec_seq _ _ (show Exec (stop 6 (decide (0 < d))) () r 1 (true, r) from by
      simpa [hd, stop] using hs) (exec_seq countCoverage (thresholdCompare a d) hcnt he)
    refine ⟨1 + (t + s), out, ?_, ?_⟩
    · simp only [Nat.add_mul] at htime
      simp only [thresholdBound, Nat.add_mul]
      omega
    · simpa [thresholdProgram, hd, seq, w] using h
  · have hf : Exec (stop 6 (decide (0 < d))) () r 1 (false, r) := by simpa [hd, stop] using hs
    have h := exec_seq_failure _ (seq countCoverage (thresholdCompare a d)) hf
    exact ⟨1, r, by unfold thresholdBound; omega, by simpa [thresholdProgram, hd, seq] using h⟩

end GraphDomination45946.MachineVerifier
