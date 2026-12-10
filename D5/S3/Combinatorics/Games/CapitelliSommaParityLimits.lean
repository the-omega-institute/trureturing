/- GID: D5/S3/Combinatorics/Games/CapitelliSommaParityLimits
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Games/CapitelliSommaParityLimits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact even and odd winning-probability limits for positive odd subtraction sets of gcd one. -/

/-
parityLimits_and_rational_prefix
proof_shape: content
admission_basis: escape-witness
escape_witness: SubtractionEnergy.energy_drop identifies the drop of the quadratic
window from n to n + 1 with the sum of squared deviations over moves legal at n.
The nonnegative, nonincreasing window forces each move lag to vanish in the limit.
Coprimality extends this to every fixed lag, so the conserved linear window
determines the signed limit.
Reuses legalMoves, winProb, b, b_recurrence, winProb_eq, and window_step from
CapitelliSommaAllOddNonconvergence.
-/

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Rat.BigOperators
import D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence

/-!
The game and its winning probability are those of Capitelli and Somma,
"On sequences arising from randomizing subtraction games", arXiv:2405.19593v1,
Section 1. The exact parity limits concern the all-odd case in Sections 3 and 4.1.

For a finite nonempty set of positive odd moves of gcd one, the even and odd
subsequences tend to (1 - L) / 2 and (1 + L) / 2, respectively. The mean L sums
the signed values (-1)^r * (1 - 2 * winProb S r) over 0 ≤ r < s for each
move s, then divides by the sum of the move sizes. The rational computation
averages over legal predecessors with terminal value (-1)^n and gives exactly L
after casting the mean to the reals.
-/

namespace D5.S3.Combinatorics.Games.CapitelliSommaParityLimits

open D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence
  (legalMoves winProb b b_recurrence winProb_eq)
open Filter Topology
open scoped BigOperators

namespace SubtractionEnergy

noncomputable section

/-- The recurrence in multiplied form, including the case of no active delays. -/
private def AveragesFrom (S : Finset ℕ) (f : ℕ → ℝ) (start : ℕ) : Prop :=
  ∀ n ≥ start, ((legalMoves S n).card : ℝ) * f n =
    ∑ d ∈ legalMoves S n, f (n - d)

/-- Each delay contributes a window of that length, with start index truncated at zero. -/
private def window (S : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ S, ∑ r ∈ Finset.range d, f (n - d + r)

private def energy (S : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  window S (fun k => f k ^ 2) n

private def delayMass (S : Finset ℕ) : ℝ := ∑ d ∈ S, (d : ℝ)

private def lag (f : ℕ → ℝ) (d n : ℕ) : ℝ := f (n + d) - f n

private theorem window_step (S : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :
    window S f (n + 1) - window S f n = ∑ d ∈ legalMoves S n, (f n - f (n - d)) := by
  classical
  unfold window legalMoves
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hactive : 0 < d ∧ d ≤ n
  · rw [ite_eq_left hactive]
    exact D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.window_step f hactive.2
  · rw [ite_eq_right hactive]
    by_cases hd : d = 0
    · simp [hd]
    · have hgt : n < d := lt_of_not_ge fun hle => hactive ⟨Nat.pos_of_ne_zero hd, hle⟩
      have hd₁ : n + 1 - d = 0 := by omega
      have hd₂ : n - d = 0 := by omega
      simp [hd₁, hd₂]

private theorem sum_deviations_eq_zero {S : Finset ℕ} {f : ℕ → ℝ} {n : ℕ}
    (havg : ((legalMoves S n).card : ℝ) * f n =
      ∑ d ∈ legalMoves S n, f (n - d)) :
    (∑ d ∈ legalMoves S n, (f n - f (n - d))) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, havg, sub_self]

private theorem window_eq_of_ge {S : Finset ℕ} {f : ℕ → ℝ} {start n : ℕ}
    (havg : AveragesFrom S f start) (hn : start ≤ n) : window S f n = window S f start := by
  have hstep (k : ℕ) (hk : start ≤ k) : window S f (k + 1) = window S f k := by
    apply sub_eq_zero.mp
    rw [window_step, sum_deviations_eq_zero (havg k hk)]
  have htail (k : ℕ) : window S f (start + k) = window S f start := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, hstep (start + k) (by omega), ih]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact htail k

private theorem energy_drop {S : Finset ℕ} {f : ℕ → ℝ} {n : ℕ}
    (havg : ((legalMoves S n).card : ℝ) * f n =
      ∑ d ∈ legalMoves S n, f (n - d)) :
    energy S f n - energy S f (n + 1) =
      ∑ d ∈ legalMoves S n, (f n - f (n - d)) ^ 2 := by
  have hstep := window_step S (fun k => f k ^ 2) n
  have hzero := sum_deviations_eq_zero havg
  calc
    energy S f n - energy S f (n + 1) =
        -(∑ d ∈ legalMoves S n, (f n ^ 2 - f (n - d) ^ 2)) := by
      simp only [energy, ← hstep, neg_sub]
    _ = (∑ d ∈ legalMoves S n, -(f n ^ 2 - f (n - d) ^ 2)) +
        (2 * f n) * (∑ d ∈ legalMoves S n, (f n - f (n - d))) := by
      rw [← Finset.sum_neg_distrib, hzero, mul_zero, add_zero]
    _ = ∑ d ∈ legalMoves S n, (f n - f (n - d)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      ring

private theorem tendsto_energy_drop {S : Finset ℕ} {f : ℕ → ℝ} {start : ℕ}
    (havg : AveragesFrom S f start) :
    Tendsto (fun n => energy S f n - energy S f (n + 1)) atTop (𝓝 0) := by
  let E : ℕ → ℝ := fun n => energy S f (n + start)
  have hanti : Antitone E := by
    apply antitone_nat_of_succ_le
    intro n
    change energy S f (n + 1 + start) ≤ energy S f (n + start)
    rw [show n + 1 + start = n + start + 1 by omega]
    apply sub_nonneg.mp
    rw [energy_drop (havg (n + start) (by omega))]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbdd : BddBelow (Set.range E) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    change 0 ≤ ∑ d ∈ S, ∑ r ∈ Finset.range d, f (n + start - d + r) ^ 2
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE : Tendsto (energy S f) atTop (𝓝 (⨅ n, E n)) :=
    (tendsto_add_atTop_iff_nat start).mp (tendsto_atTop_ciInf hanti hbdd)
  have hnext : Tendsto (fun n => energy S f (n + 1)) atTop (𝓝 (⨅ n, E n)) :=
    hE.comp (tendsto_add_atTop_nat 1)
  simpa only [sub_self] using hE.sub hnext

private theorem tendsto_lag_of_mem {S : Finset ℕ} {f : ℕ → ℝ} {start d : ℕ}
    (havg : AveragesFrom S f start) (hd : d ∈ S) (hpos : 0 < d) :
    Tendsto (lag f d) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n => energy S f (n + d) - energy S f (n + d + 1))
      atTop (𝓝 0) := (tendsto_energy_drop havg).comp (tendsto_add_atTop_nat d)
  have hsq : Tendsto (fun n => lag f d n ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun n => sq_nonneg (lag f d n)) ?_
    filter_upwards [eventually_ge_atTop start] with n hn
    rw [energy_drop (havg (n + d) (by omega))]
    have hdactive : d ∈ legalMoves S (n + d) := by
      unfold legalMoves
      exact Finset.mem_filter.mpr ⟨hd, hpos, by omega⟩
    have hbound := Finset.single_le_sum
      (f := fun e => (f (n + d) - f (n + d - e)) ^ 2)
      (fun e _ => sq_nonneg (f (n + d) - f (n + d - e))) hdactive
    simpa only [lag, Nat.add_sub_cancel] using hbound
  exact (tendsto_zero_iff_abs_tendsto_zero (lag f d)).mpr <| by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt

private theorem setGcd_eq_one {S : Finset ℕ} (hgcd : S.gcd id = 1) :
    Nat.setGcd (S : Set ℕ) = 1 := by
  have hdvd : Nat.setGcd (S : Set ℕ) ∣ S.gcd id :=
    Finset.dvd_gcd_iff.mpr fun d hd =>
      Nat.setGcd_dvd_of_mem (show d ∈ (S : Set ℕ) from hd)
  apply Nat.dvd_one.mp
  simpa only [hgcd] using hdvd

/-- Vanishing differences at the generating delays force vanishing differences at every lag. -/
private theorem tendsto_lag_of_gcd_one {S : Finset ℕ} {f : ℕ → ℝ} (hgcd : S.gcd id = 1)
    (hlag : ∀ d ∈ S, Tendsto (lag f d) atTop (𝓝 0)) :
    ∀ d, Tendsto (lag f d) atTop (𝓝 0) := by
  let vanishingLags : AddSubmonoid ℕ :=
    { carrier := {d | Tendsto (lag f d) atTop (𝓝 0)}
      zero_mem' := by
        change Tendsto (lag f 0) atTop (𝓝 0)
        have hlag_zero : lag f 0 = fun _ => 0 := by
          funext n
          simp only [lag, Nat.add_zero, sub_self]
        rw [hlag_zero]
        exact tendsto_const_nhds
      add_mem' := by
        intro a b ha hb
        change Tendsto (lag f a) atTop (𝓝 0) at ha
        change Tendsto (lag f b) atTop (𝓝 0) at hb
        change Tendsto (lag f (a + b)) atTop (𝓝 0)
        have hshift : Tendsto (fun n => lag f a (n + b)) atTop (𝓝 0) :=
          ha.comp (tendsto_add_atTop_nat b)
        have hsum : Tendsto (fun n => lag f a (n + b) + lag f b n) atTop (𝓝 0) := by
          simpa only [zero_add] using hshift.add hb
        refine Tendsto.congr (fun n => ?_) hsum
        simp only [lag, show n + b + a = n + (a + b) by omega]
        ring }
  have hclosure : AddSubmonoid.closure (S : Set ℕ) ≤ vanishingLags :=
    AddSubmonoid.closure_le.mpr fun d hd => hlag d hd
  obtain ⟨C, hC⟩ := Nat.exists_mem_closure_of_ge (S : Set ℕ)
  have hmem (k : ℕ) (hk : C ≤ k) : k ∈ vanishingLags :=
    hclosure (hC k hk (by simp only [setGcd_eq_one hgcd, Nat.one_dvd]))
  have hC₀ : Tendsto (lag f C) atTop (𝓝 0) := hmem C le_rfl
  have hC₁ : Tendsto (lag f (C + 1)) atTop (𝓝 0) := hmem (C + 1) (by omega)
  have hone : 1 ∈ vanishingLags := by
    change Tendsto (lag f 1) atTop (𝓝 0)
    have hshift : Tendsto (fun n => lag f C (n + 1)) atTop (𝓝 0) :=
      hC₀.comp (tendsto_add_atTop_nat 1)
    have hdiff : Tendsto (fun n => lag f (C + 1) n - lag f C (n + 1)) atTop (𝓝 0) := by
      simpa only [sub_self] using hC₁.sub hshift
    refine Tendsto.congr (fun n => ?_) hdiff
    simp only [lag, show n + 1 + C = n + (C + 1) by omega]
    ring
  intro d
  change d ∈ vanishingLags
  induction d with
  | zero => exact vanishingLags.zero_mem
  | succ d ih => exact vanishingLags.add_mem ih hone

/-- The conserved window at `start`, divided by its total length, is the sequence limit. -/
private theorem tendsto_of_truncated_average {S : Finset ℕ} {f : ℕ → ℝ} {start : ℕ}
    (hpos : ∀ d ∈ S, 0 < d) (hgcd : S.gcd id = 1) (hS : S.Nonempty)
    (havg : AveragesFrom S f start) :
    Tendsto f atTop (𝓝 (window S f start / delayMass S)) := by
  have hlag := tendsto_lag_of_gcd_one hgcd
    (fun d hd => tendsto_lag_of_mem havg hd (hpos d hd))
  let M := S.sup id
  have hM (d : ℕ) (hd : d ∈ S) : d ≤ M := Finset.le_sup (f := id) hd
  let err : ℕ → ℝ := fun n => ∑ d ∈ S, ∑ r ∈ Finset.range d, lag f (M - d + r) n
  have herr : Tendsto err atTop (𝓝 0) := by
    have hsum : Tendsto err atTop (𝓝 (∑ d ∈ S, ∑ r ∈ Finset.range d, (0 : ℝ))) := by
      unfold err
      exact tendsto_finsetSum S fun d _ =>
        tendsto_finsetSum (Finset.range d) fun r _ => hlag (M - d + r)
    simpa using hsum
  have herr_eq (n : ℕ) : err n = window S f (n + M) - delayMass S * f n := by
    simp only [err, window, delayMass, lag, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Finset.sum_mul]
    apply congrArg (fun x : ℝ => x - ∑ d ∈ S, (d : ℝ) * f n)
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r _ => ?_
    have hdM := hM d hd
    rw [show n + (M - d + r) = n + M - d + r by omega]
  have hmass : delayMass S ≠ 0 := by
    apply ne_of_gt
    exact Finset.sum_pos (fun d hd => Nat.cast_pos.mpr (hpos d hd)) hS
  have hf_eq : (fun n => (window S f start - err n) / delayMass S) =ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop start] with n hn
    rw [herr_eq, window_eq_of_ge havg (show start ≤ n + M by omega)]
    rw [show window S f start - (window S f start - delayMass S * f n) =
      delayMass S * f n by ring]
    exact (div_eq_iff hmass).mpr (mul_comm _ _)
  have hconst : Tendsto (fun _ : ℕ => window S f start) atTop (𝓝 (window S f start)) :=
    tendsto_const_nhds
  refine Tendsto.congr' hf_eq ?_
  simpa only [div_eq_mul_inv, sub_zero] using (hconst.sub herr).mul_const (delayMass S)⁻¹

end

end SubtractionEnergy

/-- The cross-multiplied recurrence holds at every pile size, including terminal positions. -/
private theorem signedWinProb_recurrence {S : Finset ℕ} (hOdd : ∀ s ∈ S, Odd s) (n : ℕ) :
    ((legalMoves S n).card : ℝ) * b S n =
      ∑ s ∈ legalMoves S n, b S (n - s) := by
  by_cases hn : (legalMoves S n).Nonempty
  · exact b_recurrence hOdd hn
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- The parity sign supplies the terminal values for the averaging recurrence. -/
private theorem signedWinProb_eq {S : Finset ℕ} (hOdd : ∀ s ∈ S, Odd s) (n : ℕ) :
    b S n = if (legalMoves S n).Nonempty then
      (∑ s ∈ legalMoves S n, b S (n - s)) / (legalMoves S n).card
      else (-1 : ℝ) ^ n := by
  split_ifs with hn
  · have hc : ((legalMoves S n).card : ℝ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.mpr hn
    exact (eq_div_iff hc).2 ((mul_comm _ _).trans (b_recurrence hOdd hn))
  · simp [b, winProb_eq, hn]

/-- The conserved prefix sum divided by the total number of window terms. -/
noncomputable def signedPrefixMean (S : Finset ℕ) : ℝ :=
  (∑ s ∈ S, ∑ r ∈ Finset.range s, b S r) / (∑ s ∈ S, (s : ℝ))

/-- Undoing the sign gives the two affine transformations of the signed limit. -/
private theorem parityLimits_of_signed_tendsto {S : Finset ℕ} {L : ℝ}
    (hL : Tendsto (b S) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => winProb S (2 * n)) atTop (𝓝 ((1 - L) / 2)) ∧
      Tendsto (fun n : ℕ => winProb S (2 * n + 1)) atTop (𝓝 ((1 + L) / 2)) := by
  have heven : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have hodd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have hsign (n : ℕ) : (-1 : ℝ) ^ (2 * n) = 1 := by
    rw [pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow]
  have hevenValue (n : ℕ) : (1 - b S (2 * n)) / 2 = winProb S (2 * n) := by
    rw [b, hsign]
    ring
  have hoddValue (n : ℕ) : (1 + b S (2 * n + 1)) / 2 = winProb S (2 * n + 1) := by
    rw [b, pow_succ, hsign]
    ring
  constructor
  · simpa only [Function.comp_def, hevenValue] using ((hL.comp heven).const_sub 1).div_const 2
  · simpa only [Function.comp_def, hoddValue] using ((hL.comp hodd).const_add 1).div_const 2

/-- The signed averaging recurrence computed in the rationals. -/
private def signedWinProbRat (S : Finset ℕ) (n : ℕ) : ℚ :=
  if (legalMoves S n).Nonempty then
    (∑ s ∈ (legalMoves S n).attach, signedWinProbRat S (n - s.1)) / (legalMoves S n).card
  else (-1 : ℚ) ^ n
termination_by n
decreasing_by
  have hs := (Finset.mem_filter.mp s.2).2
  omega

private theorem signedWinProbRat_cast {S : Finset ℕ} (hOdd : ∀ s ∈ S, Odd s) (n : ℕ) :
    (signedWinProbRat S n : ℝ) = b S n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [signedWinProbRat, signedWinProb_eq hOdd n]
    split_ifs
    · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_sum]
      congr 1
      calc
        (∑ s ∈ (legalMoves S n).attach, (signedWinProbRat S (n - s.1) : ℝ)) =
            ∑ s ∈ (legalMoves S n).attach, b S (n - s.1) := by
          apply Finset.sum_congr rfl
          intro s _
          have hs := (Finset.mem_filter.mp s.2).2
          exact ih _ (by omega)
        _ = ∑ s ∈ legalMoves S n, b S (n - s) :=
          Finset.sum_attach (legalMoves S n) (fun s => b S (n - s))
    · simp only [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]

/-- The signed prefix mean computed with rational arithmetic. -/
def signedPrefixMeanRat (S : Finset ℕ) : ℚ :=
  (∑ s ∈ S, ∑ r ∈ Finset.range s, signedWinProbRat S r) / (∑ s ∈ S, (s : ℚ))

private theorem signedPrefixMeanRat_cast {S : Finset ℕ} (hOdd : ∀ s ∈ S, Odd s) :
    (signedPrefixMeanRat S : ℝ) = signedPrefixMean S := by
  simp only [signedPrefixMeanRat, signedPrefixMean, Rat.cast_div, Rat.cast_sum,
    Rat.cast_natCast, signedWinProbRat_cast hOdd]

/-- Both parity limits are determined by the same rational signed prefix mean. -/
theorem parityLimits_and_rational_prefix {S : Finset ℕ}
    (hOdd : ∀ s ∈ S, Odd s) (hgcd : S.gcd id = 1) :
    (Tendsto (fun n : ℕ => winProb S (2 * n)) atTop (𝓝 ((1 - signedPrefixMean S) / 2)) ∧
      Tendsto (fun n : ℕ => winProb S (2 * n + 1)) atTop (𝓝 ((1 + signedPrefixMean S) / 2))) ∧
      (signedPrefixMeanRat S : ℝ) = signedPrefixMean S := by
  have hpos : ∀ s ∈ S, 0 < s := fun s hs => (hOdd s hs).pos
  have hS : S.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hEmpty
    exact Nat.zero_ne_one (by simpa only [hEmpty, Finset.gcd_empty] using hgcd)
  have havg : SubtractionEnergy.AveragesFrom S (b S) 0 :=
    fun n _ => signedWinProb_recurrence hOdd n
  have hL : Tendsto (b S) atTop (𝓝 (signedPrefixMean S)) := by
    simpa only [signedPrefixMean, SubtractionEnergy.window, SubtractionEnergy.delayMass,
      Nat.zero_sub, Nat.zero_add] using
      SubtractionEnergy.tendsto_of_truncated_average hpos hgcd hS havg
  exact ⟨parityLimits_of_signed_tendsto hL, signedPrefixMeanRat_cast hOdd⟩

end D5.S3.Combinatorics.Games.CapitelliSommaParityLimits
