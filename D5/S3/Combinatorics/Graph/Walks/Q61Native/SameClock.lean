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

def clockPhase : ℕ → ℝ
  | 0 => z₀
  | n + 1 => if clockPhase n < cut then clockPhase n + c else clockPhase n - h

def clockGain : ℕ → ℝ
  | 0 => gE
  | n + 1 => if clockPhase n < cut then clockGain n + gP else clockGain n + gM

def clockMCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => if clockPhase n < cut then clockMCount n else clockMCount n + 1

def clockPrefix : ℕ → graph.Walk .a .a
  | 0 => E
  | n + 1 => if clockPhase n < cut then (clockPrefix n).append P
      else (clockPrefix n).append M

def idlePrefix : ℕ → graph.Walk .a .a
  | 0 => .nil
  | n + 1 => (idlePrefix n).append I

def paddedPrefix (K j : ℕ) : graph.Walk .a .a :=
  (clockPrefix j).append (idlePrefix (5 * (K - j)))

private theorem entry_interval : z₀ ∈ Set.Icc ell top := by
  rcases fixture_chamber with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
  exact ⟨le_of_lt h22, le_of_lt h23⟩

theorem clockPhase_mem (n : ℕ) : clockPhase n ∈ Set.Icc ell top := by
  induction n with
  | zero => exact entry_interval
  | succ n ih =>
      by_cases hn : clockPhase n < cut
      · rw [clockPhase, ite_eq_left hn]
        have htop : cut + c = top := by dsimp [cut, top, width]; ring
        have hc : 0 < c := by
          rcases fixture_chamber with ⟨_, _, _, _, _, _, _, hc, _⟩
          exact hc
        constructor <;> linarith [ih.1, ih.2]
      · rw [clockPhase, ite_eq_right hn]
        have hell : cut - h = ell := by dsimp [cut]; ring
        have htop : h ≥ 0 := by
          have h := fixture_chamber
          rcases h with ⟨_, _, _, _, _, _, _, _, hh, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
          exact hh.le
        have hcut : cut ≤ clockPhase n := le_of_not_gt hn
        constructor <;> linarith [ih.1, ih.2]

theorem clockPhase_formula (n : ℕ) :
    clockPhase n = z₀ + (n : ℝ) * c - (clockMCount n : ℝ) * width := by
  induction n with
  | zero => simp [clockPhase, clockMCount]
  | succ n ih =>
      by_cases hn : clockPhase n < cut
      · rw [clockPhase, ite_eq_left hn, clockMCount, ite_eq_left hn, ih]
        dsimp [width]
        push_cast
        ring
      · rw [clockPhase, ite_eq_right hn, clockMCount, ite_eq_right hn, ih]
        dsimp [width]
        push_cast
        ring

private theorem sqrt_two_linear_independent {a b : ℤ}
    (hab : (a : ℝ) + (b : ℝ) * s = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · have ha : (a : ℝ) = 0 := by simpa [hb] using hab
    exact ⟨by exact_mod_cast ha, hb⟩
  · have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hs : s = (-a : ℝ) / b := by
      apply (eq_div_iff hb').2
      linarith only [hab]
    have hs' : s = ((-a : ℤ) : ℝ) / (b : ℝ) := by
      simpa only [Int.cast_neg] using hs
    exact (False.elim (irrational_sqrt_two.ne_rational (-a) b hs'))

theorem clockPhase_injective : Function.Injective clockPhase := by
  intro m n heq
  let A : ℤ := (m : ℤ) - (n : ℤ)
  let B : ℤ := (clockMCount m : ℤ) - (clockMCount n : ℤ)
  have hlin : ((-150 * A + 3 * B : ℤ) : ℝ) +
      ((180 * A - 80 * B : ℤ) : ℝ) * s = 0 := by
    rw [clockPhase_formula m, clockPhase_formula n] at heq
    dsimp [A, B, c, width, z₀, b, h, d, e, t, r, v, s] at heq ⊢
    push_cast at heq ⊢
    nlinarith only [heq]
  obtain ⟨hconst, hcoef⟩ := sqrt_two_linear_independent hlin
  have hconst' : -150 * A + 3 * B = 0 := by exact_mod_cast hconst
  have hcoef' : 180 * A - 80 * B = 0 := by exact_mod_cast hcoef
  have hA : A = 0 := by omega
  have hmn : (m : ℤ) = (n : ℤ) := by
    dsimp [A] at hA
    omega
  exact_mod_cast hmn

theorem clockPrefix_row (n : ℕ) :
    endpointScores matrix (fun _ => 0) (clockPrefix n).edges =
      raw (clockGain n) (clockPhase n) := by
  induction n with
  | zero => simpa only [clockPrefix, clockGain, clockPhase] using entry_output
  | succ n ih =>
      by_cases hn : clockPhase n < cut
      · rw [clockPrefix, ite_eq_left hn, EdgeGraph.Walk.edges_append]
        simp only [endpointScores, List.foldl_append]
        change endpointScores matrix (endpointScores matrix (fun _ => 0) (clockPrefix n).edges) P.edges = _
        rw [ih]
        have hraw : raw (clockGain n) (clockPhase n) =
            fun i => chart (clockPhase n) i + clockGain n := by
          funext i; dsimp [raw]; ring
        rw [hraw, Q61TightWalkPayoff.endpointScores_add_const, P_return
          (by exact ⟨(clockPhase_mem n).1, hn.le⟩)]
        funext i
        simp only [clockGain, clockPhase, ite_eq_left hn, raw]
        ring
      · rw [clockPrefix, ite_eq_right hn, EdgeGraph.Walk.edges_append]
        simp only [endpointScores, List.foldl_append]
        change endpointScores matrix (endpointScores matrix (fun _ => 0) (clockPrefix n).edges) M.edges = _
        rw [ih]
        have hraw : raw (clockGain n) (clockPhase n) =
            fun i => chart (clockPhase n) i + clockGain n := by
          funext i; dsimp [raw]; ring
        rw [hraw, Q61TightWalkPayoff.endpointScores_add_const, M_return
          (by
            constructor
            · exact le_of_not_gt hn
            · exact (clockPhase_mem n).2)]
        funext i
        simp only [clockGain, clockPhase, ite_eq_right hn, raw]
        ring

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
    | zero => simpa [clockPrefix] using physical_lengths.2.2.2.1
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
