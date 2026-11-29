/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unconditional literal increment-halt value with legal offline Bob endpoints. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltValue.Upper
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Concrete

namespace Q61IncHaltExactValue

open Maths MeyerovitchYoungQ61Complete Q61AssignmentGuards Q61MarkedReturnPayoff
open Q61IncHaltPeriods Q61IncHaltLossCertificate Q61QuadraticReturnBound
open Q61EndpointEnvelope (incomingScore)
open Q61FiniteIntermarkCap
open Q61ExactMarkedTwoState (MarkedColumns embed)
open Filter
open scoped Topology BigOperators

noncomputable section

local instance : Zsqrtd.Nonsquare 2 := ⟨by
  intro n hn
  have h : n ≤ 1 := by nlinarith
  interval_cases n <;> norm_num at hn⟩

local notation "A" => rewardMatrices matrix marked

private abbrev θ : ℝ := Q61ClosedCircleTransfer.theta

private def advanceBranch : Bool → Fin (branches .advanceX).length
  | false => ⟨1, by decide +kernel⟩
  | true => ⟨4, by decide +kernel⟩

private def advanceEdge (wrap : Bool) : Edge := .guarded .advanceX (advanceBranch wrap)

private def advanceLower (wrap : Bool) : ℝ := if wrap then 1 - θ else 0
private def advanceUpper (wrap : Bool) : ℝ := if wrap then 1 else 1 - θ
private def advanceShift (wrap : Bool) : ℝ := if wrap then θ - 1 else θ

private theorem advance_branch_data (wrap : Bool) :
    let xy := (branches .advanceX).get (advanceBranch wrap)
    (xy.1.lower, xy.1.upper, xy.1.displacement) =
      (if wrap then ⟨2, -1⟩ else 0, if wrap then 1 else ⟨2, -1⟩,
        if wrap then ⟨-2, 1⟩ else ⟨-1, 1⟩) ∧
    (xy.2.lower, xy.2.upper, xy.2.displacement) = (0, 1, 0) := by
  cases wrap <;> decide +kernel

private def advanceResidual (wrap : Bool) : Payoff :=
  ![![0, advanceUpper wrap, 1], ![-advanceLower wrap, 0, 1], ![0, 1, 0]]

private theorem advance_matrix (wrap : Bool) :
    matrix (advanceEdge wrap) = fun i j =>
      (![0, advanceShift wrap, 0] : Score) j - advanceShift wrap / 3 +
        advanceResidual wrap i j := by
  obtain ⟨hx, hy⟩ := advance_branch_data wrap
  cases hxy : (branches .advanceX)[(advanceBranch wrap).val] with
  | mk x y =>
    have hxl := congrArg (fun z : Quad × Quad × Quad => z.1) hx
    have hxu := congrArg (fun z : Quad × Quad × Quad => z.2.1) hx
    have hxd := congrArg (fun z : Quad × Quad × Quad => z.2.2) hx
    have hyl := congrArg (fun z : Quad × Quad × Quad => z.1) hy
    have hyu := congrArg (fun z : Quad × Quad × Quad => z.2.1) hy
    have hyd := congrArg (fun z : Quad × Quad × Quad => z.2.2) hy
    simp [hxy] at hxl hxu hxd hyl hyu hyd
    funext i j
    fin_cases i <;> fin_cases j <;> cases wrap <;>
      simp [advanceEdge, matrix, scaledMatrix, eval, tripleMatrix, hxy,
        hxl, hxu, hxd, hyl, hyu, hyd, advanceResidual, advanceShift,
        advanceLower, advanceUpper, Q61ClosedCircleTransfer.theta, quad_eval] <;> ring

/-- Mean c with the two physical differences from Bob state 0 equal to
t and zero. -/
private def tightScore (c t : ℝ) : Score := ![c - t / 3, c + 2 * t / 3, c - t / 3]

private theorem tightScore_zero (c : ℝ) : tightScore c 0 = fun _ => c := by
  funext j
  fin_cases j <;> simp [tightScore]

private theorem tightScore_lower (c t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (j : Fin 3) :
    c - 2 / 3 ≤ tightScore c t j := by
  fin_cases j <;> simp [tightScore] <;> linarith only [ht.1, ht.2]

private theorem advance_tight (e c t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (wrap : Bool)
    (hl : advanceLower wrap ≤ t) (hu : t ≤ advanceUpper wrap) :
    endpointUpdate (A e (advanceEdge wrap)) (tightScore c t) =
      tightScore c (t + advanceShift wrap) := by
  have hm : A e (advanceEdge wrap) = matrix (advanceEdge wrap) := by
    funext i j
    simp [rewardMatrices, advanceEdge, marked]
  rw [hm]
  have hguard : AssignmentGuards (matrix (advanceEdge wrap)) (tightScore c t) (Equiv.refl _) := by
    rw [advance_matrix]
    intro j i hi
    fin_cases j <;> fin_cases i <;>
      simp [tightScore, advanceResidual] at hi ⊢ <;>
      linarith only [hl, hu, ht.1, ht.2]
  have hstep := (endpointUpdate_eq_assignment_iff _ _ _).2 hguard
  funext j
  rw [hstep j, advance_matrix]
  fin_cases j <;> simp [tightScore, advanceResidual] <;> ring

/-- The two literal advance-x branches support tight legal padding of every
length. The final score keeps the same mean. -/
private theorem tight_padding (e c : ℝ) (n : ℕ) :
    ∃ (w : graph.Walk .p .p) (t : ℝ), w.length = n ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧
      endpointScores (A e) (fun _ => c) w.edges = tightScore c t := by
  induction n with
  | zero =>
    exact ⟨.nil, 0, rfl, by constructor <;> norm_num, (tightScore_zero c).symm⟩
  | succ n ih =>
    obtain ⟨w, t, hw, ht, hscore⟩ := ih
    have hθ := Q61ClosedCircleTransfer.theta_bounds
    have chooseWrap (wrap : Bool) (hl : advanceLower wrap ≤ t) (hu : t ≤ advanceUpper wrap)
        (hv : t + advanceShift wrap ∈ Set.Icc (0 : ℝ) 1) :
        ∃ (z : graph.Walk .p .p) (v : ℝ), z.length = n + 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧
          endpointScores (A e) (fun _ => c) z.edges = tightScore c v := by
      refine ⟨w.concat (advanceEdge wrap) rfl, _, by simp [hw], hv, ?_⟩
      change endpointScores (A e) (fun _ => c) (w.edges ++ [advanceEdge wrap]) = _
      rw [endpointScores_snoc, hscore]
      exact advance_tight e c t ht wrap hl hu
    by_cases h : t ≤ 1 - θ
    · apply chooseWrap false ht.1 h
      exact ⟨by change 0 ≤ t + θ; linarith only [ht.1, hθ.1],
        by change t + θ ≤ 1; linarith only [h]⟩
    · apply chooseWrap true (le_of_lt (lt_of_not_ge h)) ht.2
      exact ⟨by change 0 ≤ t + (θ - 1); linarith only [lt_of_not_ge h],
        by change t + (θ - 1) ≤ 1; linarith only [ht.2, hθ.2]⟩

private theorem append_padding (e c : ℝ) {s : Phase} (w : graph.Walk s .p)
    (hw : endpointScores (A e) (fun _ => 0) w.edges = fun _ => c) (r : ℕ) :
    ∃ z : graph.Walk s .p, z.length = w.length + r ∧
      c - 2 / 3 ≤ matrixMinimum (A e) z.edges := by
  obtain ⟨pad, t, hpad, ht, hscore⟩ := tight_padding e c r
  refine ⟨w.append pad, by simp [hpad], ?_⟩
  rw [matrixMinimum_eq_inf, EdgeGraph.Walk.edges_append, scores_append, hw, hscore]
  exact Finset.le_inf' Finset.univ_nonempty _ (fun j _ => tightScore_lower c t ht j)

private def connectorWalk (s t : Phase) : graph.Walk s t :=
  (.nil : graph.Walk s s).concat (.connector s t) rfl

theorem alice_primitive : ConnectsAt graph 1 :=
  fun s t => ⟨connectorWalk s t, rfl⟩

theorem bob_primitive : ConnectsAt (completeGraph (Fin 3)) 1 :=
  complete_connects _

private def entryWalk (s : Phase) : graph.Walk s .p :=
  if h : s = .p then (EdgeGraph.Walk.nil : graph.Walk .p .p).castStart h.symm
  else connectorWalk s .p

private theorem entry_length_le (s : Phase) : (entryWalk s).length ≤ 1 := by
  by_cases h : s = .p <;> simp [entryWalk, h, connectorWalk]

private theorem entry_scores (e : ℝ) (s : Phase) :
    endpointScores (A e) (fun _ => 0) (entryWalk s).edges =
      fun _ => -((entryWalk s).length : ℝ) := by
  by_cases h : s = .p
  · simp [entryWalk, h, EdgeGraph.Walk.edges, endpointScores]
  · have hm : A e (.connector s .p) = matrix (.connector s .p) := by
      funext i j
      simp [rewardMatrices, marked]
    have hlen : (connectorWalk s .p).length = 1 := rfl
    have hedges : (connectorWalk s .p).edges = [.connector s .p] := rfl
    rw [entryWalk, dif_neg h, hlen, hedges]
    simp only [Nat.cast_one]
    change endpointUpdate (A e (.connector s .p)) (fun _ => 0) = fun _ => -(1 : ℝ)
    rw [hm, connector_update, least_const, zero_sub]

private theorem zero_horizon (e : ℝ) (s : Phase) :
    matrixMinimum (A e) (EdgeGraph.Walk.nil : graph.Walk s s).edges = 0 := by
  rw [matrixMinimum_eq_inf]
  exact least_const 0

/-- This rate is realized by repetitions of the corresponding physical word. -/
def periodRate (p : Period) (e : ℝ) : ℝ := (e + rawGain p) / (periodLength p : ℝ)

/-- The adjacent periods tie at their crossings. The length-14 period
also ties at the first crossing. -/
theorem breakpoint_periods :
    value firstBreakpoint = periodRate .nineteen firstBreakpoint ∧
    value firstBreakpoint = periodRate .nine firstBreakpoint ∧
    value firstBreakpoint = periodRate .fourteen firstBreakpoint ∧
    value secondBreakpoint = periodRate .nine secondBreakpoint ∧
    value secondBreakpoint = periodRate .two secondBreakpoint := by
  have h1 : value firstBreakpoint = firstBreakpoint / 19 := by
    rw [value_piecewise, if_neg (not_le_of_gt breakpoint_order.1),
      if_pos (show firstBreakpoint ≤ firstBreakpoint from le_rfl)]
  have hs : firstBreakpoint < secondBreakpoint :=
    breakpoint_order.2.1.trans breakpoint_order.2.2
  have hs0 : 0 < secondBreakpoint := breakpoint_order.1.trans hs
  have h2 : value secondBreakpoint = (secondBreakpoint - d) / 9 := by
    rw [value_piecewise, if_neg (not_le_of_gt hs0), if_neg (not_le_of_gt hs),
      if_pos (show secondBreakpoint ≤ secondBreakpoint from le_rfl)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]
    norm_num [periodRate, periodLength, rawGain]
  · rw [h1]
    simp [periodRate, periodLength, rawGain, firstBreakpoint] <;> ring
  · rw [h1]
    simp [periodRate, periodLength, rawGain, firstBreakpoint] <;> ring
  · rw [h2]
    simp [periodRate, periodLength, rawGain, sub_eq_add_neg]
  · rw [h2, secondBreakpoint_eq]
    simp [periodRate, periodLength, rawGain] <;> ring

private theorem winning_period (e : ℝ) :
    ∃ p : Period, periodLength p ≤ 19 ∧ positiveRate e = periodRate p e := by
  unfold positiveRate
  rcases le_total (e / 19) (max ((e - d) / 9) ((e - 5 / 3) / 2)) with h | h
  · rw [max_eq_right h]
    rcases le_total ((e - d) / 9) ((e - 5 / 3) / 2) with h' | h'
    · refine ⟨.two, by decide, ?_⟩
      rw [max_eq_right h']
      norm_num [periodRate, rawGain, periodLength, sub_eq_add_neg]
    · refine ⟨.nine, by decide, ?_⟩
      rw [max_eq_left h']
      norm_num [periodRate, rawGain, periodLength, sub_eq_add_neg]
  · refine ⟨.nineteen, by decide, ?_⟩
    rw [max_eq_left h]
    norm_num [periodRate, rawGain, periodLength]

private theorem period_length_pos (p : Period) : 0 < periodLength p := by cases p <;> decide

private theorem periodic_lower (e : ℝ) (he : 0 ≤ e) (s : Phase) (n : ℕ) :
    ∃ (t : Phase) (w : graph.Walk s t), w.length = n ∧
      (n : ℝ) * positiveRate e - (19 * positiveRate e + 5 / 3) ≤
        matrixMinimum (A e) w.edges := by
  let entry := entryWalk s
  let k := entry.length
  have hk : k ≤ 1 := entry_length_le s
  have hkR : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  have hrate : 0 ≤ positiveRate e := (div_nonneg he (by norm_num)).trans (rate_lines e).1
  by_cases hn : k ≤ n
  · obtain ⟨p, hp, hr⟩ := winning_period e
    let q := (n - k) / periodLength p
    let r := (n - k) % periodLength p
    let core := entry.append (Q61IncHaltPeriods.repeatWalk p q)
    have hcore : core.length = k + q * periodLength p := by
      change (entry.append (Q61IncHaltPeriods.repeatWalk p q)).length = _
      rw [EdgeGraph.Walk.length_append,
        ← EdgeGraph.Walk.edges_length (Q61IncHaltPeriods.repeatWalk p q)]
      exact congrArg (k + ·) (Q61IncHaltPeriods.repeatWord_length p q)
    have hgain : e + rawGain p = (periodLength p : ℝ) * positiveRate e := by
      rw [hr, periodRate]
      have hp' : (periodLength p : ℝ) ≠ 0 := by
        exact_mod_cast (period_length_pos p).ne'
      rw [mul_comm (periodLength p : ℝ), div_mul_cancel₀ _ hp']
    have hc : endpointScores (A e) (fun _ => 0) core.edges =
        fun _ => -(k : ℝ) + (q : ℝ) * (e + rawGain p) := by
      change endpointScores (A e) (fun _ => 0)
        (entry.append (Q61IncHaltPeriods.repeatWalk p q)).edges = _
      rw [EdgeGraph.Walk.edges_append, scores_append, entry_scores]
      exact Q61IncHaltPeriods.repeat_shift p e (-(k : ℝ)) q
    obtain ⟨w, hw, hpay⟩ := append_padding e _ core hc r
    have hsplit : k + q * periodLength p + r = n := by
      have hqr := Nat.mod_add_div (n - k) (periodLength p)
      change r + periodLength p * q = n - k at hqr
      rw [Nat.mul_comm (periodLength p) q] at hqr
      omega
    have hcount : (k : ℝ) + (q : ℝ) * (periodLength p : ℝ) + (r : ℝ) = n := by
      exact_mod_cast hsplit
    have hrlt : r < periodLength p := Nat.mod_lt _ (period_length_pos p)
    have hremNat : k + r ≤ 19 := by omega
    have hrem : (k : ℝ) + (r : ℝ) ≤ 19 := by exact_mod_cast hremNat
    have hloss := mul_le_mul_of_nonneg_right hrem hrate
    refine ⟨.p, w, hw.trans (by rw [hcore]; exact hsplit), ?_⟩
    rw [hgain] at hpay
    have hcount' := congrArg (fun t : ℝ => t * positiveRate e) hcount
    nlinarith only [hpay, hcount', hloss, hkR]
  · have hzero : n = 0 := by omega
    subst n
    refine ⟨s, .nil, rfl, ?_⟩
    rw [zero_horizon]
    simp only [Nat.cast_zero, zero_mul, zero_sub]
    linarith only [hrate]

/-- From P, tight unmarked padding alone has payoff bounded below at
every horizon, independently of the reward. -/
theorem padding_from_p (e : ℝ) (n : ℕ) :
    ∃ w : graph.Walk .p .p, w.length = n ∧ -(2 / 3 : ℝ) ≤ matrixMinimum (A e) w.edges := by
  obtain ⟨walk, hlen, hpay⟩ :=
    append_padding e 0 (EdgeGraph.Walk.nil : graph.Walk .p .p) rfl n
  exact ⟨walk, by simpa only [EdgeGraph.Walk.length, zero_add] using hlen,
    by simpa only [zero_sub] using hpay⟩

private theorem nonpositive_lower (e : ℝ) (s : Phase) (n : ℕ) :
    ∃ (t : Phase) (w : graph.Walk s t), w.length = n ∧
      -(5 / 3 : ℝ) ≤ matrixMinimum (A e) w.edges := by
  let entry := entryWalk s
  let k := entry.length
  have hk : k ≤ 1 := entry_length_le s
  by_cases hn : k ≤ n
  · obtain ⟨w, hw, hp⟩ := append_padding e (-(k : ℝ)) entry (entry_scores e s) (n - k)
    refine ⟨.p, w, hw.trans (Nat.add_sub_of_le hn), ?_⟩
    have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
    linarith only [hp, hk']
  · have hzero : n = 0 := by omega
    subst n
    exact ⟨s, .nil, rfl, by rw [zero_horizon]; norm_num⟩

/-- An actual walk at every horizon from every prescribed start, with
bounded loss from the asymptotically optimal line. -/
theorem horizon_lower (e : ℝ) (s : Phase) (n : ℕ) :
    ∃ (t : Phase) (w : graph.Walk s t), w.length = n ∧
      (n : ℝ) * value e - (19 * value e + 5 / 3) ≤ matrixMinimum (A e) w.edges := by
  by_cases he : e ≤ 0
  · simpa only [value_of_nonpos he, mul_zero, zero_add, zero_sub] using nonpositive_lower e s n
  · have he' : 0 ≤ e := (lt_of_not_ge he).le
    simpa only [value, if_pos he'] using periodic_lower e he' s n

/-- Bob minimizes over legal walks of the same horizon on the actual
three-state complete graph, with both of his endpoints free. -/
theorem offline_bob_minimum (e : ℝ) {s t : Phase} (w : graph.Walk s t) :
    IsMinimum (completeGraph (Fin 3)) (matrixCost (A e)) w.edges
      (matrixMinimum (A e) w.edges) :=
  matrixMinimum_spec _ _

private theorem finite_edges : Finite Edge := by
  letI : Fintype Phase := Fintype.ofList
    [.p, .x, .y, .seed, .q0, .left, .right, .halt, .cleanup] (by
      intro s
      cases s <;> simp)
  letI : Fintype Operation := Fintype.ofList
    [.advanceX, .advanceY, .prelude, .clearX, .afterX, .clearY, .seed, .seedLoop,
      .startMachine, .incEntry, .incBulk, .incFirstExit, .incTransfer,
      .incSecondExit, .halt, .cleanup, .close] (by
      intro op
      cases op <;> simp)
  let decode : ((op : Operation) × Fin (branches op).length) ⊕ (Phase × Phase) → Edge :=
    fun f => match f with
      | .inl ⟨op, i⟩ => .guarded op i
      | .inr (s, t) => .connector s t
  apply Finite.of_surjective decode
  intro f
  cases f with
  | guarded op i => exact ⟨.inl ⟨op, i⟩, rfl⟩
  | connector s t => exact ⟨.inr (s, t), rfl⟩

/-- At a fixed horizon, Alice's allowed initial phases are specified by
`starts`, and her final phase is free. -/
def horizonPayoffs (e : ℝ) (starts : Phase → Prop) (n : ℕ) : Set ℝ :=
  matrixMinimum (A e) '' horizonWords graph (fun s _ => starts s) n

private theorem horizon_greatest (e : ℝ) {starts : Phase → Prop}
    (hs : ∃ s, starts s) (n : ℕ) :
    ∃ best, IsGreatest (horizonPayoffs e starts n) best := by
  letI : Finite Edge := finite_edges
  let paths := horizonWords graph (fun s _ => starts s) n
  have hfinite : paths.Finite := (List.finite_length_eq Edge n).subset (by
    rintro a ⟨s, t, w, _, hw, rfl⟩
    exact w.edges_length.trans hw)
  obtain ⟨s, hs⟩ := hs
  obtain ⟨t, w, hw, _⟩ := horizon_lower e s n
  have hnonempty : paths.Nonempty := ⟨w.edges, s, t, w, hs, hw, rfl⟩
  obtain ⟨a, ha, hmax⟩ := paths.exists_max_image (matrixMinimum (A e)) hfinite hnonempty
  refine ⟨matrixMinimum (A e) a, ⟨⟨a, ha, rfl⟩, ?_⟩⟩
  rintro _ ⟨b, hb, rfl⟩
  exact hmax b hb

private theorem horizon_squeeze (e : ℝ) (best : ℕ → ℝ)
    (hlo : ∀ n : ℕ, (n : ℝ) * value e - (19 * value e + 5 / 3) ≤ best n)
    (hhi : ∀ n : ℕ, best n ≤ max e 0 + (n : ℝ) * value e) :
    Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 (value e)) := by
  let C := 19 * value e + 5 / 3
  have hl : Tendsto (fun n : ℕ => value e - C / (n : ℝ)) atTop (𝓝 (value e)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := value e)).sub (tendsto_const_div_atTop_nhds_zero_nat C)
  have hh : Tendsto (fun n : ℕ => max e 0 / (n : ℝ) + value e) atTop (𝓝 (value e)) := by
    simpa only [zero_add] using (tendsto_const_div_atTop_nhds_zero_nat (max e 0)).add_const (value e)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    calc
      value e - C / (n : ℝ) = ((n : ℝ) * value e - C) / (n : ℝ) := by
        rw [sub_div, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hp.ne']
      _ ≤ best n / (n : ℝ) := div_le_div_of_nonneg_right (hlo n) hp.le
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    calc
      best n / (n : ℝ) ≤ (max e 0 + (n : ℝ) * value e) / (n : ℝ) :=
        div_le_div_of_nonneg_right (hhi n) hp.le
      _ = max e 0 / (n : ℝ) + value e := by
        rw [add_div, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hp.ne']

private theorem exact_value_of_upper (e : ℝ)
    (hupper : ∀ {s t : Phase} (w : graph.Walk s t),
      matrixMinimum (A e) w.edges ≤ max e 0 + (w.length : ℝ) * value e)
    {starts : Phase → Prop} (hs : ∃ s, starts s) :
    ∃ best : ℕ → ℝ, (∀ n, IsGreatest (horizonPayoffs e starts n) (best n)) ∧
      Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 (value e)) := by
  classical
  choose best hbest using fun n => horizon_greatest e hs n
  refine ⟨best, hbest, horizon_squeeze e best ?_ ?_⟩
  · intro n
    obtain ⟨s, hs⟩ := hs
    obtain ⟨t, w, hw, hpay⟩ := horizon_lower e s n
    exact hpay.trans ((hbest n).2 ⟨w.edges, ⟨s, t, w, hs, hw, rfl⟩, rfl⟩)
  · intro n
    obtain ⟨a, ⟨s, t, w, _, hw, rfl⟩, hpay⟩ := (hbest n).1
    rw [← hpay, ← hw]
    exact hupper w

/-- Attained finite-horizon maxima and their normalized limit, for any
nonempty choice of Alice start phases and every real return reward. -/
theorem exact_value (certificate : FiniteUpperCheck) (e : ℝ)
    {starts : Phase → Prop} (hs : ∃ s, starts s) :
    ∃ best : ℕ → ℝ, (∀ n, IsGreatest (horizonPayoffs e starts n) (best n)) ∧
      Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 (value e)) :=
  exact_value_of_upper e (fun w => horizon_upper certificate e w) hs

/-- Nonpositive rewards have value zero independently of the short-loss check. -/
theorem exact_value_nonpos {e : ℝ} (he : e ≤ 0)
    {starts : Phase → Prop} (hs : ∃ s, starts s) :
    ∃ best : ℕ → ℝ, (∀ n, IsGreatest (horizonPayoffs e starts n) (best n)) ∧
      Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 0) := by
  have h := exact_value_of_upper e (starts := starts) (fun w => by
    simpa only [max_eq_right he, value_of_nonpos he, mul_zero, zero_add] using
      payoff_nonpos he w.edges) hs
  simpa only [value_of_nonpos he] using h

theorem exact_value_from (certificate : FiniteUpperCheck) (e : ℝ) (s : Phase) :
    ∃ best : ℕ → ℝ, (∀ n, IsGreatest (horizonPayoffs e (· = s) n) (best n)) ∧
      Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 (value e)) :=
  exact_value certificate e ⟨s, rfl⟩

theorem exact_value_free (certificate : FiniteUpperCheck) (e : ℝ) :
    IsValueLimit graph (A e) (value e) := by
  obtain ⟨best, hbest, hlim⟩ :=
    exact_value certificate e (starts := fun _ => True) ⟨.p, trivial⟩
  refine ⟨best, fun n => ?_, hlim⟩
  have hset : horizonPayoffs e (fun _ => True) n =
      {v | ∃ (s t : Phase) (w : graph.Walk s t), w.length = n ∧ matrixMinimum (A e) w.edges = v} := by
    ext v
    constructor
    · rintro ⟨a, ⟨s, t, w, _, hw, rfl⟩, hv⟩
      exact ⟨s, t, w, hw, hv⟩
    · rintro ⟨s, t, w, hw, hv⟩
      exact ⟨w.edges, ⟨s, t, w, trivial, hw, rfl⟩, hv⟩
  exact hset ▸ hbest n

end

end Q61IncHaltExactValue

#print axioms Q61IncHaltExactValue.horizon_lower
#print axioms Q61IncHaltExactValue.offline_bob_minimum
#print axioms Q61IncHaltExactValue.breakpoint_periods
#print axioms Q61IncHaltExactValue.exact_value
#print axioms Q61IncHaltExactValue.exact_value_nonpos
#print axioms Q61IncHaltExactValue.exact_value_from
#print axioms Q61IncHaltExactValue.exact_value_free
#print axioms Q61IncHaltExactValue.value_piecewise

/-! Exact values and the first zero-loss return for the concrete compiler. -/

namespace Q61IncHaltEndToEnd

open Maths MeyerovitchYoungQ61Complete Q61AssignmentGuards Q61MarkedReturnPayoff
open Q61IncHaltPeriods Q61IncHaltLossCertificate Q61IncHaltExactValue Q61QuadraticReturnBound
open Q61FiniteIntermarkCap (FinalMark)
open Filter
open scoped Topology

local notation "A" => rewardMatrices matrix marked

theorem exact_horizons (e : ℝ) {starts : Phase → Prop} (hs : ∃ s, starts s) :
    ∃ best : ℕ → ℝ, (∀ n, IsGreatest (horizonPayoffs e starts n) (best n)) ∧
      Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 (value e)) :=
  exact_value finiteUpperCheck e hs

theorem exact_free_value (e : ℝ) : IsValueLimit graph (A e) (value e) :=
  exact_value_free finiteUpperCheck e

theorem exact_fixed_start_value (e : ℝ) (s : Phase) :
    ∃ best : ℕ → ℝ, (∀ n, IsGreatest (horizonPayoffs e (· = s) n) (best n)) ∧
      Tendsto (fun n : ℕ => best n / (n : ℝ)) atTop (𝓝 (value e)) :=
  exact_value_from finiteUpperCheck e s

theorem shortest_return :
    (∃ w : graph.Walk .p .p, w.length = 19 ∧ FinalMark marked w.edges ∧
      endpointScores matrix (fun _ => 0) w.edges = fun _ => (0 : ℝ)) ∧
    ∀ w : graph.Walk .p .p, FinalMark marked w.edges →
      0 ≤ meanScore (endpointScores matrix (fun _ => 0) w.edges) → 19 ≤ w.length :=
  shortest_zero_loss_return finiteUpperCheck

#print axioms exact_horizons
#print axioms exact_free_value
#print axioms exact_fixed_start_value
#print axioms shortest_return

end Q61IncHaltEndToEnd
