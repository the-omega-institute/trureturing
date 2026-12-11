/- GID: D5/S3/Combinatorics/Graph/Walks/Q61Native/SameClock
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61Native/SameClock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual legal prefixes with distinct residuals at a common physical clock. -/
import D5.S3.Combinatorics.Graph.Walks.Q61Native.Returns

/-!
Actual legal equal-duration prefixes for the literal positive sqrt(2) graph of
Theory sections 213.2–213.4 at f7793740bb84fe42c7b0242c5f57b55d00445f38.
The P/M recursion starts at the actual zero-entry row, retains every common
scalar gain, and yields an injective sequence of phases. Padding by physical
I returns produces K+1 prefixes at time 12+10K with distinct residuals under
the same legal suffix S. No reachability premise is supplied. This does not
establish density, approximation bounds or unrestricted Q6.1/Q6.2.
-/

namespace Q61TwoBelowNativeReturns

open Maths MeyerovitchYoungQ61Complete Q61AssignmentGuards
open Q61QuadraticReturnBound Q61OriginalReturnAxes

noncomputable section

def idlePrefix : ℕ → graph.Walk .a .a
  | 0 => .nil
  | n + 1 => (idlePrefix n).append I

def paddedPrefix (K j : ℕ) : graph.Walk .a .a :=
  (clockPrefix j).append (idlePrefix (5 * (K - j)))

theorem idle_row (pre : graph.Walk .a .a) (gain z : ℝ)
    (hz : z ∈ Set.Icc ell top)
    (hpre : endpointScores matrix (fun _ => 0) pre.edges = raw gain z) :
    ∀ n : ℕ, endpointScores matrix (fun _ => 0) (pre.append (idlePrefix n)).edges =
      raw (gain + (n : ℝ) * gI) z := by
  intro n
  induction n with
  | zero => simpa [idlePrefix] using hpre
  | succ n ih =>
      rw [idlePrefix]
      simp only [EdgeGraph.Walk.edges_append, endpointScores, List.foldl_append] at ih ⊢
      rw [ih]
      change endpointScores matrix (raw (gain + (n : ℝ) * gI) z) I.edges = _
      have hraw : raw (gain + (n : ℝ) * gI) z =
          fun i => chart z i + (gain + (n : ℝ) * gI) := by
        funext i; dsimp [raw]; ring
      rw [hraw, Q61TightWalkPayoff.endpointScores_add_const, I_return hz]
      funext i
      dsimp [raw]
      push_cast
      ring

theorem paddedPrefix_length {K j : ℕ} (hj : j ≤ K) :
    (paddedPrefix K j).length = 12 + 10 * K := by
  dsimp [paddedPrefix]
  rw [EdgeGraph.Walk.length_append]
  have hP : P.length = 10 := by simpa only [EdgeGraph.Walk.edges_length] using physical_lengths.2.1
  have hM : M.length = 10 := by simpa only [EdgeGraph.Walk.edges_length] using physical_lengths.2.2.1
  have hI : I.length = 2 := by simpa only [EdgeGraph.Walk.edges_length] using physical_lengths.1
  have hp : ∀ j, (clockPrefix j).length = 12 + 10 * j := by
    intro j
    induction j with
    | zero => simpa [clockPrefix] using physical_lengths.2.2.2
    | succ j ih =>
        by_cases h : clockPhase j < cut
        · rw [clockPrefix, ite_eq_left h, EdgeGraph.Walk.length_append, ih]
          rw [hP]
          omega
        · rw [clockPrefix, ite_eq_right h, EdgeGraph.Walk.length_append, ih]
          rw [hM]
          omega
  have hi (n : ℕ) : (idlePrefix n).length = 2 * n := by
    induction n with
    | zero => simp [idlePrefix]
    | succ n ih =>
        rw [idlePrefix, EdgeGraph.Walk.length_append, ih, hI]
        omega
  rw [hp, hi]
  omega

theorem same_clock_prefixes (K : ℕ) :
    ∃ prefixes : Fin (K + 1) → graph.Walk .a .a,
      (∀ j, (prefixes j).length = 12 + 10 * K) ∧
      (∀ i j, i ≠ j →
        matrixMinimum matrix ((prefixes i).append S).edges -
            matrixMinimum matrix (prefixes i).edges ≠
          matrixMinimum matrix ((prefixes j).append S).edges -
            matrixMinimum matrix (prefixes j).edges) := by
  let prefixes : Fin (K + 1) → graph.Walk .a .a :=
    fun j => paddedPrefix K j.val
  refine ⟨prefixes, ?_, ?_⟩
  · intro j
    apply paddedPrefix_length
    exact Nat.le_of_lt_succ j.isLt
  · intro i j hij heq
    have hres (q : Fin (K + 1)) :
        matrixMinimum matrix ((prefixes q).append S).edges -
            matrixMinimum matrix (prefixes q).edges =
          clockPhase q.val + d - 1 + (1 - t) / 3 := by
      dsimp [prefixes, paddedPrefix]
      have hrow := idle_row (clockPrefix q.val) (clockGain q.val)
        (clockPhase q.val) (clockPhase_mem q.val)
        (clockPrefix_row q.val) (5 * (K - q.val))
      exact physical_suffix_residual _ _ (clockPhase q.val) (clockPhase_mem q.val) hrow
    rw [hres i, hres j] at heq
    have hphase : clockPhase i.val = clockPhase j.val := by linarith
    have hval : i.val = j.val := clockPhase_injective hphase
    exact hij (Fin.ext hval)

end

end Q61TwoBelowNativeReturns
