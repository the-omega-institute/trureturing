/- GID: D5/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61MarkedReturnPayoff
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.SpecificLimits.Basic, mathlib/module/Mathlib.Data.List.Count]
   utility: none
   digest: Exact marked-edge rewards and compact block bounds for offline min-plus payoffs. -/
import D5.S3.Combinatorics.Graph.Walks.Q61CompactAssignmentSlack
import D5.S3.Combinatorics.Graph.Walks.Q61TightWalkPayoff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Count

/-! Finite payoff bounds for the marked returns in `q61-return-reward-response.txt`.
Marks are on Alice edges, and a reward shifts every entry of the corresponding Bob matrix.
Assignment slack is measured in total-score units. -/

namespace Q61MarkedReturnPayoff

open Maths MeyerovitchYoungQ61Complete Q61AssignmentGuards Q61CompactAssignmentSlack Set
open Filter
open scoped BigOperators Topology

noncomputable section

variable {W V E : Type*} [Fintype W] [Nonempty W]

/-- Count marked edge occurrences, including repetitions. -/
def markCount (marked : E → Bool) (a : List E) : ℕ := a.countP marked

/-- Add the reward to every entry of each marked matrix. -/
def rewardMatrices (M : E → Matrix W W ℝ) (marked : E → Bool)
    (reward : ℝ) (e : E) : Matrix W W ℝ :=
  fun i j => M e i j + if marked e then reward else 0

private theorem inf'_add_const (f : W → ℝ) (d : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => f i + d) =
      Finset.univ.inf' Finset.univ_nonempty f + d := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := W)) f
  apply le_antisymm
  · rw [heq]
    exact Finset.inf'_le (fun i => f i + d) hi
  · apply Finset.le_inf' Finset.univ_nonempty _
    intro j hj
    exact add_le_add (Finset.inf'_le f hj) le_rfl

private theorem endpointUpdate_reward (M : E → Matrix W W ℝ) (marked : E → Bool)
    (reward : ℝ) (e : E) (x : W → ℝ) :
    endpointUpdate (rewardMatrices M marked reward e) x =
      fun j => endpointUpdate (M e) x j + (if marked e then reward else 0) := by
  funext j
  simp only [endpointUpdate, rewardMatrices, ← add_assoc, inf'_add_const]

/-- The actual endpoint recurrence gains the same scalar in every coordinate. -/
theorem endpointScores_reward (M : E → Matrix W W ℝ) (marked : E → Bool)
    (reward : ℝ) (a : List E) (x : W → ℝ) :
    endpointScores (rewardMatrices M marked reward) x a =
      fun j => endpointScores M x a j + (markCount marked a : ℝ) * reward := by
  induction a generalizing x with
  | nil => simp [endpointScores, markCount]
  | cons e a ih =>
    change endpointScores (rewardMatrices M marked reward)
        (endpointUpdate (rewardMatrices M marked reward e) x) a =
      fun j => endpointScores M (endpointUpdate (M e) x) a j +
        (markCount marked (e :: a) : ℝ) * reward
    rw [ih, endpointUpdate_reward, Q61TightWalkPayoff.endpointScores_add_const]
    funext j
    by_cases hm : marked e
    · simp only [markCount, List.countP_cons, if_pos hm, Nat.cast_add, Nat.cast_one]
      ring
    · simp only [markCount, List.countP_cons, if_neg hm, Nat.add_zero, add_zero]

theorem normalize_endpointScores_reward (M : E → Matrix W W ℝ) (marked : E → Bool)
    (reward : ℝ) (a : List E) (x : W → ℝ) (o : W) :
    Q61CompactAssignmentSlack.normalize o (endpointScores (rewardMatrices M marked reward) x a) =
      Q61CompactAssignmentSlack.normalize o (endpointScores M x a) := by
  rw [endpointScores_reward]
  funext j
  unfold Q61CompactAssignmentSlack.normalize
  ring

/-- The physical zero-start payoff with both Bob endpoints free gains exactly
one copy of the reward per marked edge of the legal Alice walk. -/
theorem matrixMinimum_reward (G : EdgeGraph V E) (M : E → Matrix W W ℝ)
    (marked : E → Bool) (reward : ℝ) {s t : V} (p : G.Walk s t) :
    matrixMinimum (rewardMatrices M marked reward) p.edges =
      matrixMinimum M p.edges + (markCount marked p.edges : ℝ) * reward := by
  simp only [matrixMinimum_eq_inf, endpointScores_reward, inf'_add_const]

variable (G : EdgeGraph V E) (M : E → Matrix W W ℝ) (marked : E → Bool)
  (rate : ℝ) (H : V → ℝ)

/-- Unperturbed slacks realized by legal length-`N` walks with at least two
marked occurrences and inputs in the common projective box. -/
def markedBlockSlacks (o : W) (B : ℝ) (N : ℕ) : Set ℝ :=
  {d | ∃ (s t : V) (p : G.Walk s t), p.length = N ∧ 2 ≤ markCount marked p.edges ∧
    ∃ x ∈ projectiveBox o B, assignmentSlack M rate H s t p.edges x = d}

theorem isCompact_markedBlockSlacks [Finite V] [Finite E] (o : W) (B : ℝ) (N : ℕ) :
    IsCompact (markedBlockSlacks G M marked rate H o B N) := by
  classical
  let Key := {k : V × V × List.Vector E N //
    (∃ p : G.Walk k.1 k.2.1, p.edges = k.2.2.toList) ∧ 2 ≤ markCount marked k.2.2.toList}
  let imageSlack (k : Key) :=
    assignmentSlack M rate H k.val.1 k.val.2.1 k.val.2.2.toList '' projectiveBox o B
  have hset : markedBlockSlacks G M marked rate H o B N = ⋃ k : Key, imageSlack k := by
    ext d
    simp only [markedBlockSlacks, Set.mem_setOf_eq, Set.mem_iUnion, imageSlack, Set.mem_image]
    constructor
    · rintro ⟨s, t, p, hp, hm, x, hx, hd⟩
      let k : Key := ⟨(s, t, ⟨p.edges, p.edges_length.trans hp⟩), ⟨⟨p, rfl⟩, hm⟩⟩
      exact ⟨k, x, hx, hd⟩
    · rintro ⟨k, x, hx, hd⟩
      obtain ⟨⟨p, hp⟩, hm⟩ := k.property
      have hlen : p.length = N :=
        p.edges_length.symm.trans ((congrArg List.length hp).trans k.val.2.2.toList_length)
      refine ⟨k.val.1, k.val.2.1, p, hlen, ?_, x, hx, ?_⟩
      · rwa [hp]
      · rwa [hp]
  rw [hset]
  exact isCompact_iUnion (f := imageSlack) fun k =>
    (isCompact_projectiveBox o B).image
      (continuous_assignmentSlack M rate H k.val.1 k.val.2.1 k.val.2.2.toList)

private theorem assignmentSlack_reward (reward : ℝ) (s t : V) (a : List E) (x : W → ℝ) :
    assignmentSlack (rewardMatrices M marked reward) (rate + reward) H s t a x =
      assignmentSlack M rate H s t a x +
        (Fintype.card W : ℝ) * ((a.length : ℝ) - (markCount marked a : ℝ)) * reward := by
  simp only [assignmentSlack, endpointScores_reward, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

section Bounds

variable (σ : E → Equiv.Perm W)
  (hcap : ∀ e, assignmentCost (M e) (σ e) ≤
    (Fintype.card W : ℝ) * rate + H (G.source e) - H (G.target e))

include hcap

/-- If no length-`N` walk with two or more marks is tight anywhere on the box,
all such walks have one uniform positive loss there. Its minimum is attained
when the set of these losses is nonempty. -/
theorem compact_marked_block_slack [Finite V] [Finite E] (o : W) (B : ℝ) (N : ℕ)
    (hno : ∀ {s t} (p : G.Walk s t), p.length = N → 2 ≤ markCount marked p.edges →
      ∀ x ∈ projectiveBox o B,
        ¬ TightAlong G M σ (fun _ => (Fintype.card W : ℝ) * rate) H x p) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ {s t} (p : G.Walk s t), p.length = N → 2 ≤ markCount marked p.edges →
        ∀ x ∈ projectiveBox o B, δ ≤ assignmentSlack M rate H s t p.edges x) ∧
      ((markedBlockSlacks G M marked rate H o B N).Nonempty →
        IsLeast (markedBlockSlacks G M marked rate H o B N) δ) := by
  classical
  by_cases hne : (markedBlockSlacks G M marked rate H o B N).Nonempty
  · obtain ⟨δ, hδ⟩ := (isCompact_markedBlockSlacks G M marked rate H o B N).exists_isLeast hne
    have hpos : 0 < δ := by
      obtain ⟨s, t, p, hp, hm, x, hx, hdx⟩ := hδ.1
      have hcert := assignmentSlack_spec G M rate H σ hcap p x
      rw [← hdx]
      exact lt_of_le_of_ne hcert.1 (Ne.symm (fun hz => hno p hp hm x hx (hcert.2.mp hz)))
    exact ⟨δ, hpos, fun {_ _} p hp hm x hx => hδ.2 ⟨_, _, p, hp, hm, x, hx, rfl⟩, fun _ => hδ⟩
  · refine ⟨1, zero_lt_one, ?_, fun h => (hne h).elim⟩
    intro s t p hp hm x hx
    exact (hne ⟨_, s, t, p, hp, hm, x, hx, rfl⟩).elim

/-- The original payoff is bounded by the base rate, the potential difference,
one reward per complete block, and at most one per edge of the final remainder.
The loss hypothesis is vacuous when there are no length-`N` walks with two marks. -/
theorem matrixMinimum_le_marked_blocks (o : W) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ e i j k, M e i j - M e i k ≤ B) {N : ℕ} (hN : 0 < N)
    {reward : ℝ} (hreward : 0 ≤ reward)
    (hmulti : ∀ {s t} (q : G.Walk s t), q.length = N → 2 ≤ markCount marked q.edges →
      ∀ x ∈ projectiveBox o B,
        (Fintype.card W : ℝ) * (N : ℝ) * reward ≤ assignmentSlack M rate H s t q.edges x)
    {s t : V} (p : G.Walk s t) :
    matrixMinimum (rewardMatrices M marked reward) p.edges ≤
      (p.length : ℝ) * rate + (H s - H t) / (Fintype.card W : ℝ) +
        (((p.length / N : ℕ) : ℝ) + ((p.length % N : ℕ) : ℝ)) * reward := by
  have hcard : 0 < (Fintype.card W : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := W))
  have hrowReward (e : E) (i j k : W) :
      rewardMatrices M marked reward e i j - rewardMatrices M marked reward e i k ≤ B := by
    unfold rewardMatrices
    linarith only [hrow e i j k]
  have hcapReward (e : E) : assignmentCost (rewardMatrices M marked reward e) (σ e) ≤
      (Fintype.card W : ℝ) * (rate + reward) + H (G.source e) - H (G.target e) := by
    have hle : (if marked e then reward else 0) ≤ reward := by
      by_cases hm : marked e <;> simp [hm, hreward]
    calc
      _ = assignmentCost (M e) (σ e) +
          (Fintype.card W : ℝ) * (if marked e then reward else 0) := by
        simp only [assignmentCost, rewardMatrices, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by
        nlinarith only [hcap e, mul_le_mul_of_nonneg_left hle hcard.le]
  -- At rate `rate + reward`, every unmarked edge adds one reward per Bob
  -- vertex to the slack. Multi-mark blocks can pay the same charge out of their loss.
  have hblock {u v : V} (q : G.Walk u v) (hq : q.length = N)
      (x : W → ℝ) (hx : x ∈ projectiveBox o B) :
      (Fintype.card W : ℝ) * ((N : ℝ) - 1) * reward ≤
        assignmentSlack (rewardMatrices M marked reward) (rate + reward) H u v q.edges x := by
    rw [assignmentSlack_reward, EdgeGraph.Walk.edges_length, hq]
    by_cases hm : 2 ≤ markCount marked q.edges
    · have hcount : (markCount marked q.edges : ℝ) ≤ (N : ℝ) := by
        have hn : markCount marked q.edges ≤ N := by
          simpa only [markCount, q.edges_length, hq] using
            (List.countP_le_length (p := marked) (l := q.edges))
        exact_mod_cast hn
      have hcredit := mul_nonneg (mul_nonneg hcard.le (sub_nonneg.mpr hcount)) hreward
      nlinarith only [hmulti q hq hm x hx, hcredit, mul_nonneg hcard.le hreward]
    · have hcount : (markCount marked q.edges : ℝ) ≤ 1 := by
        have hn : markCount marked q.edges ≤ 1 := by omega
        exact_mod_cast hn
      have hcredit := mul_le_mul_of_nonneg_right (sub_le_sub_left hcount (N : ℝ))
        (mul_nonneg hcard.le hreward)
      nlinarith only [(assignmentSlack_spec G M rate H σ hcap q x).1, hcredit]
  have hpay := matrixMinimum_le_with_block_loss G (rewardMatrices M marked reward)
    (rate + reward) H σ hcapReward o hB hrowReward hN hblock p
  have hlength : ((p.length / N : ℕ) : ℝ) * (N : ℝ) + ((p.length % N : ℕ) : ℝ) =
      (p.length : ℝ) := by
    exact_mod_cast Nat.div_add_mod' p.length N
  have hlengthScaled := congrArg (fun n : ℝ => (Fintype.card W : ℝ) * n * reward) hlength
  apply (mul_le_mul_iff_right₀ hcard).mp
  simp only [mul_add, mul_div_cancel₀ _ hcard.ne']
  nlinarith only [hpay, hlengthScaled]

/-- Compact marked loss supplies a positive reward interval for the finite
block bound, uniformly over all physical horizons and legal Alice walks. -/
theorem compact_marked_block_payoff_bound [Finite V] [Finite E] (o : W) {B : ℝ}
    (hB : 0 ≤ B) (hrow : ∀ e i j k, M e i j - M e i k ≤ B) {N : ℕ} (hN : 0 < N)
    (hno : ∀ {s t} (p : G.Walk s t), p.length = N → 2 ≤ markCount marked p.edges →
      ∀ x ∈ projectiveBox o B,
        ¬ TightAlong G M σ (fun _ => (Fintype.card W : ℝ) * rate) H x p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ reward : ℝ, 0 ≤ reward → reward ≤ ε →
      ∀ {s t} (p : G.Walk s t), matrixMinimum (rewardMatrices M marked reward) p.edges ≤
        (p.length : ℝ) * rate + (H s - H t) / (Fintype.card W : ℝ) +
          (((p.length / N : ℕ) : ℝ) + ((p.length % N : ℕ) : ℝ)) * reward := by
  obtain ⟨δ, hδ, hblock, _⟩ := compact_marked_block_slack G M marked rate H σ hcap o B N hno
  have hscale : 0 < (Fintype.card W : ℝ) * (N : ℝ) := by
    have hcard : 0 < (Fintype.card W : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := W))
    exact mul_pos hcard (by exact_mod_cast hN)
  refine ⟨δ / ((Fintype.card W : ℝ) * (N : ℝ)), div_pos hδ hscale, ?_⟩
  intro reward hreward hsmall s t p
  refine matrixMinimum_le_marked_blocks G M marked rate H σ hcap o hB hrow hN hreward ?_ p
  intro u v q hq hm x hx
  have hbudget := (le_div_iff₀ hscale).mp hsmall
  rw [mul_comm reward] at hbudget
  exact hbudget.trans (hblock q hq hm x hx)

end Bounds

/-- A value limit is the limit of the physical finite-horizon maxima divided
by their horizons. Each maximum ranges over legal Alice walks with free ends. -/
def IsValueLimit (G : EdgeGraph V E) (A : E → Matrix W W ℝ) (value : ℝ) : Prop :=
  ∃ best : ℕ → ℝ,
    (∀ n, IsGreatest
      {v | ∃ (s t : V) (p : G.Walk s t), p.length = n ∧ matrixMinimum A p.edges = v}
      (best n)) ∧
    Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 value)

/-- For any existing value limit, the marked-block bound gives at most
`rate + reward / N` on the interval supplied by compactness. -/
theorem compact_marked_value_bound [Finite V] [Finite E]
    (σ : E → Equiv.Perm W)
    (hcap : ∀ e, assignmentCost (M e) (σ e) ≤
      (Fintype.card W : ℝ) * rate + H (G.source e) - H (G.target e))
    (o : W) {B : ℝ} (hB : 0 ≤ B) (hrow : ∀ e i j k, M e i j - M e i k ≤ B)
    {N : ℕ} (hN : 0 < N)
    (hno : ∀ {s t} (p : G.Walk s t), p.length = N → 2 ≤ markCount marked p.edges →
      ∀ x ∈ projectiveBox o B,
        ¬ TightAlong G M σ (fun _ => (Fintype.card W : ℝ) * rate) H x p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ reward : ℝ, 0 ≤ reward → reward ≤ ε →
      ∀ value : ℝ, IsValueLimit G (rewardMatrices M marked reward) value →
        value ≤ rate + reward / (N : ℝ) := by
  obtain ⟨ε, hε, hfinite⟩ :=
    compact_marked_block_payoff_bound G M marked rate H σ hcap o hB hrow hN hno
  let potentialDiff (st : V × V) := (H st.1 - H st.2) / (Fintype.card W : ℝ)
  obtain ⟨C, hC⟩ := (Set.finite_range potentialDiff).bddAbove
  have hNReal : 0 < (N : ℝ) := by exact_mod_cast hN
  refine ⟨ε, hε, ?_⟩
  intro reward hreward hsmall value hvalue
  obtain ⟨best, hbest, hlim⟩ := hvalue
  have htrend : Tendsto
      (fun n : ℕ => rate + reward / (N : ℝ) + (C + (N : ℝ) * reward) / (n : ℝ))
      atTop (𝓝 (rate + reward / (N : ℝ))) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := rate + reward / (N : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (C + (N : ℝ) * reward))
  refine le_of_tendsto_of_tendsto hlim htrend ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨s, t, p, hp, hpayoff⟩ := (hbest n).1
  have hpay := hfinite reward hreward hsmall p
  rw [hp, hpayoff] at hpay
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hquotient : ((n / N : ℕ) : ℝ) ≤ (n : ℝ) / (N : ℝ) :=
    (le_div_iff₀ hNReal).2 (by exact_mod_cast Nat.div_mul_le_self n N)
  have hremainder : ((n % N : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.mod_lt n hN).le
  have hpot : (H s - H t) / (Fintype.card W : ℝ) ≤ C :=
    hC (Set.mem_range_self (s, t))
  apply (div_le_iff₀ hnReal).2
  calc
    best n ≤ (n : ℝ) * rate + C + ((n : ℝ) / (N : ℝ) + (N : ℝ)) * reward :=
      hpay.trans (add_le_add (add_le_add le_rfl hpot)
        (mul_le_mul_of_nonneg_right (add_le_add hquotient hremainder) hreward))
    _ = _ := by field_simp [hnReal.ne', hNReal.ne'] <;> ring

end

end Q61MarkedReturnPayoff
