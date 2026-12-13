/- GID: D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: A repeated physical patrol segment conceals the next arm on a four-arm tree. -/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FinCases

/-! # Almost-sure reversible patrol on a four-arm tree -/

public section

namespace KowalReversiblePatrol

abbrev Vertex := Fin 9
abbrev Arm := Fin 4

private def center : Vertex := 0

private def middle (a : Arm) : Vertex := ⟨2 * a.val + 1, by omega⟩

private def tip (a : Arm) : Vertex := ⟨2 * a.val + 2, by omega⟩

@[expose] def parent (v : Vertex) : Vertex :=
  if v.val % 2 = 1 then 0 else ⟨v.val - 1, by omega⟩

/-- The four length-two arms are indexed A, B, C, D. -/
@[expose] def tree : SimpleGraph Vertex where
  Adj u v := u ≠ v ∧ (parent u = v ∨ parent v = u)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel tree.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (parent u = v ∨ parent v = u)))

private def OnArm (a : Arm) (v : Vertex) : Prop := v = middle a ∨ v = tip a

private instance (a : Arm) (v : Vertex) : Decidable (OnArm a v) :=
  inferInstanceAs (Decidable (v = middle a ∨ v = tip a))

private def Move (u v : Vertex) : Prop := u = v ∨ tree.Adj u v

private instance (u v : Vertex) : Decidable (Move u v) :=
  inferInstanceAs (Decidable (u = v ∨ tree.Adj u v))

/-- The robber first moves from `u` to `v` with the cop at `c`, then the cop moves to `d`. -/
def SurvivesRound (c d u v : Vertex) : Prop := Move u v ∧ v ≠ c ∧ v ≠ d

private instance (c d u v : Vertex) : Decidable (SurvivesRound c d u v) :=
  inferInstanceAs (Decidable (Move u v ∧ v ≠ c ∧ v ≠ d))

private theorem sweep_first :
    ∀ (a : Arm) (u v : Vertex), OnArm a u →
      SurvivesRound center (middle a) u v → v = tip a := by decide

private theorem sweep_second :
    ∀ (a : Arm) (v : Vertex), ¬ SurvivesRound (middle a) (tip a) (tip a) v := by decide

private theorem cleared_before_return :
    ∀ (u v : Vertex), SurvivesRound (tip 1) (middle 1) u v → ¬ OnArm 1 v := by decide

private theorem cleared_at_return :
    ∀ (u v : Vertex), ¬ OnArm 1 u → SurvivesRound (middle 1) center u v →
      ¬ OnArm 1 v := by decide

private theorem arm_after_return :
    ∀ v : Vertex, v ≠ center → ¬ OnArm 1 v → OnArm 3 v ∨ OnArm 0 v ∨ OnArm 2 v := by
  decide

/-- A choice encodes the two fair bits in the order D, A, A, C by their final arm labels.
The first bit selects the B occurrence. -/
abbrev Choice := Fin 4

private def firstTip (q : Choice) : ℕ := if q.val < 2 then 6 else 14

private def lastTip (q : Choice) : ℕ := if q = 0 then 2 else if q = 3 then 18 else 10

private def lastArm (q : Choice) : Arm := if q = 0 then 3 else if q = 3 then 2 else 0

private def approach (start dest t : ℕ) : ℕ :=
  if start ≤ dest then min (start + t) dest else max (start - t) dest

/-- Patrol indices of a trial, padded by stays at index 10 to fill 16 moves. -/
def trialIndex (q : Choice) (t : ℕ) : ℕ :=
  if t ≤ 4 then approach 10 (firstTip q) t
  else if t ≤ 8 then approach (firstTip q) (lastTip q) (t - 4)
  else approach (lastTip q) 10 (t - 8)

/-- The fixed excursion walk D, B, A, B, C, starting and ending at the centre. -/
def patrol (i : ℕ) : Vertex :=
  if i % 4 = 0 then center
  else
    let a : Arm := if i < 4 then 3 else if i < 8 then 1 else if i < 12 then 0
      else if i < 16 then 1 else 2
    if i % 4 = 2 then tip a else middle a

/-- The physical cop vertex, which is public. -/
def trialCop (q : Choice) (t : ℕ) : Vertex := patrol (trialIndex q t)

private theorem trial_prefix :
    ∀ (q q' : Choice) (t : Fin 7), trialCop q t.val = trialCop q' t.val := by decide

private theorem trial_turns :
    ∀ q : Choice, trialCop q 4 = tip 1 ∧ trialCop q 5 = middle 1 ∧
      trialCop q 6 = center ∧ trialCop q 7 = middle (lastArm q) ∧
      trialCop q 8 = tip (lastArm q) := by decide

/-- A robber observes the full physical cop history and remembers its own vertices.
Both lists are newest first. Their lengths also give the turn number. -/
abbrev Strategy := List Vertex → List Vertex → Vertex

private def robberStep (σ : Strategy) (c' : Vertex)
    (h : List Vertex × List Vertex) : List Vertex × List Vertex :=
  (c' :: h.1, σ h.1 h.2 :: h.2)

private def history (σ : Strategy) (c : ℕ → Vertex)
    (h : List Vertex × List Vertex) : ℕ → List Vertex × List Vertex
  | 0 => h
  | t + 1 => robberStep σ (c (t + 1)) (history σ c h t)

def robberAt (σ : Strategy) (c : ℕ → Vertex)
    (h : List Vertex × List Vertex) (t : ℕ) : Vertex :=
  (history σ c h t).2.headD center

private theorem history_eq (σ : Strategy) (c d : ℕ → Vertex)
    (h : List Vertex × List Vertex) {n : ℕ} (heq : ∀ t ≤ n, c t = d t) :
    history σ c h n = history σ d h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history, history, heq _ (Nat.le_refl _)]
    rw [ih fun t ht => heq t (Nat.le_trans ht (Nat.le_succ _))]

/-- Every observed history has at least one completion of the two cop choices for
which the robber cannot survive the first eight rounds. -/
private theorem trial_has_capture (σ : Strategy) (h : List Vertex × List Vertex) :
    ∃ q : Choice, ¬ ∀ t < 8,
      SurvivesRound (trialCop q t) (trialCop q (t + 1))
        (robberAt σ (trialCop q) h t) (robberAt σ (trialCop q) h (t + 1)) := by
  let r (q : Choice) := robberAt σ (trialCop q) h
  by_contra! hall
  have hsame (q : Choice) : r q 6 = r 0 6 := by
    unfold r robberAt
    rw [history_eq _ _ _ _ (fun t ht => trial_prefix q 0 ⟨t, by omega⟩)]
  have turns := trial_turns (0 : Choice)
  have h4 := hall 0 4 (by decide)
  have h5 := hall 0 5 (by decide)
  change SurvivesRound (trialCop 0 4) (trialCop 0 5) (r 0 4) (r 0 5) at h4
  change SurvivesRound (trialCop 0 5) (trialCop 0 6) (r 0 5) (r 0 6) at h5
  rw [turns.1, turns.2.1] at h4
  rw [turns.2.1, turns.2.2.1] at h5
  have hb := cleared_at_return _ _ (cleared_before_return _ _ h4) h5
  have hcatch (q : Choice) (ha : OnArm (lastArm q) (r 0 6)) : False := by
    have h6 := hall q 6 (by decide)
    have h7 := hall q 7 (by decide)
    change SurvivesRound (trialCop q 6) (trialCop q 7) (r q 6) (r q 7) at h6
    change SurvivesRound (trialCop q 7) (trialCop q 8) (r q 7) (r q 8) at h7
    have hq := (trial_turns q).2.2
    rw [hq.1, hq.2.1] at h6
    rw [hq.2.1, hq.2.2] at h7
    rw [sweep_first _ _ _ (hsame q ▸ ha) h6] at h7
    exact sweep_second _ _ h7
  rcases arm_after_return _ h5.2.2 hb with hd | ha | hc
  · exact hcatch 0 hd
  · exact hcatch 1 ha
  · exact hcatch 3 hc

private def Survives (σ : Strategy) (c : ℕ → Vertex)
    (h : List Vertex × List Vertex) (n : ℕ) : Prop :=
  ∀ t < n, SurvivesRound (c t) (c (t + 1)) (robberAt σ c h t) (robberAt σ c h (t + 1))

private def SurvivesTrial (σ : Strategy) (h : List Vertex × List Vertex) (q : Choice) : Prop :=
  Survives σ (trialCop q) h 16

private def SurvivesTrials (σ : Strategy) :
    (h : List Vertex × List Vertex) → (n : ℕ) → (Fin n → Choice) → Prop
  | _, 0, _ => True
  | h, n + 1, qs => SurvivesTrial σ h (qs 0) ∧
      SurvivesTrials σ (history σ (trialCop (qs 0)) h 16) n (Fin.tail qs)

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set Filter

private noncomputable def good (σ : Strategy) (h : List Vertex × List Vertex)
    (n : ℕ) : Finset (Fin n → Choice) :=
  by classical exact Finset.univ.filter (SurvivesTrials σ h n)

private theorem good_card (σ : Strategy) (h : List Vertex × List Vertex) (n : ℕ) :
    (good σ h n).card ≤ 3 ^ n := by
  classical
  rw [good, ← Fintype.card_subtype]
  induction n generalizing h with
  | zero => exact (Fintype.card_subtype_le _).trans (by simp)
  | succ n ih =>
    let Heads := {q // SurvivesTrial σ h q}
    let Tails (q : Heads) := {w // SurvivesTrials σ (history σ (trialCop q.val) h 16) n w}
    have embed : Fintype.card {w // SurvivesTrials σ h (n + 1) w} ≤
        Fintype.card (Σ q : Heads, Tails q) := by
      apply Fintype.card_le_of_injective
        (fun w => ⟨⟨w.val 0, w.property.1⟩, ⟨Fin.tail w.val, w.property.2⟩⟩)
      intro u v huv
      have hw := congrArg
        (fun x : Σ q : Heads, Tails q =>
          Fin.cons (α := fun _ : Fin (n + 1) => Choice) x.1.val x.2.val) huv
      exact Subtype.ext (by simpa only [Fin.cons_self_tail] using hw)
    have heads : Fintype.card Heads ≤ 3 := by
      obtain ⟨q, hq⟩ := trial_has_capture σ h
      have hbad : ¬ SurvivesTrial σ h q := fun hs => hq fun t ht => hs t (by omega)
      have hlt := Fintype.card_subtype_lt hbad
      change Fintype.card Heads < Fintype.card Choice at hlt
      simp only [Fintype.card_fin] at hlt
      omega
    calc
      _ ≤ Fintype.card (Σ q : Heads, Tails q) := embed
      _ = ∑ q : Heads, Fintype.card (Tails q) := Fintype.card_sigma
      _ ≤ ∑ _q : Heads, 3 ^ n := Finset.sum_le_sum (fun q _ => ih _)
      _ ≤ 3 ^ (n + 1) := by
        simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left (3 ^ n) heads

/-- Each coordinate represents a pair of independent fair bits. -/
noncomputable def law : Measure (ℕ → Choice) :=
  Measure.infinitePi (fun _ : ℕ => uniformOn (Set.univ : Set Choice))

private instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

private def cylinder {n : ℕ} (w : Fin n → Choice) : Set (ℕ → Choice) :=
  (↑(Finset.range n) : Set ℕ).pi (fun i => if hi : i < n then {w ⟨i, hi⟩} else Set.univ)

private theorem mem_cylinder {n : ℕ} (w : Fin n → Choice) (ω : ℕ → Choice) :
    ω ∈ cylinder w ↔ (fun i : Fin n => ω i.val) = w := by
  constructor
  · intro h
    funext i
    have hi := h i.val (Finset.mem_range.mpr i.isLt)
    simpa only [dite_eq_left i.isLt, Set.mem_singleton_iff] using hi
  · intro h i hi
    have hi' := Finset.mem_range.mp hi
    simpa only [dite_eq_left hi', Set.mem_singleton_iff] using congrFun h ⟨i, hi'⟩

private theorem law_cylinder {n : ℕ} (w : Fin n → Choice) :
    law (cylinder w) = (1 / 4 : ℝ≥0∞) ^ n := by
  have hm (i : ℕ) (hi : i ∈ Finset.range n) :
      MeasurableSet (if hi : i < n then ({w ⟨i, hi⟩} : Set Choice) else Set.univ) := by
    rw [dite_eq_left (Finset.mem_range.mp hi)]
    exact measurableSet_singleton _
  rw [law, cylinder, Measure.infinitePi_pi _ hm]
  calc
    _ = ∏ _i ∈ Finset.range n, (1 / 4 : ℝ≥0∞) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [dite_eq_left (Finset.mem_range.mp hi)]
      have h := uniformOn_apply_finset (s := (Finset.univ : Finset Choice))
        (t := {w ⟨i, Finset.mem_range.mp hi⟩})
      simpa using h
    _ = _ := by simp

private def TrialSurvivalEvent (σ : Strategy) (h : List Vertex × List Vertex)
    (n : ℕ) : Set (ℕ → Choice) :=
  {ω | SurvivesTrials σ h n (fun i => ω i.val)}

private theorem survival_event_eq (σ : Strategy) (h : List Vertex × List Vertex) (n : ℕ) :
    TrialSurvivalEvent σ h n = ⋃ w ∈ good σ h n, cylinder w := by
  classical
  ext ω
  simp only [TrialSurvivalEvent, Set.mem_ofPred_eq, Set.mem_iUnion, mem_cylinder,
    good, Finset.mem_filter_univ]
  constructor
  · intro hw
    exact ⟨_, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact hw

private theorem survival_probability (σ : Strategy) (h : List Vertex × List Vertex) (n : ℕ) :
    law (TrialSurvivalEvent σ h n) ≤ (3 / 4 : ℝ≥0∞) ^ n := by
  rw [survival_event_eq]
  calc
    _ ≤ ∑ w ∈ good σ h n, law (cylinder w) := measure_biUnion_finset_le _ _
    _ = (↑(good σ h n).card : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ n := by
      simp only [law_cylinder, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 / 4 : ℝ≥0∞) ^ n := by
      rw [show (3 / 4 : ℝ≥0∞) = 3 * (1 / 4) by simp [div_eq_mul_inv], mul_pow]
      exact mul_le_mul' (by exact_mod_cast good_card σ h n) le_rfl

private theorem trials_almostSure (σ : Strategy) (h : List Vertex × List Vertex) :
    ∀ᵐ ω ∂law, ∃ n, ω ∉ TrialSurvivalEvent σ h n := by
  rw [ae_iff]
  apply le_antisymm _ bot_le
  have ht : Tendsto (fun n : ℕ => (3 / 4 : ℝ≥0∞) ^ n) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [ENNReal.div_lt_iff]; all_goals norm_num)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  apply Eventually.of_forall
  intro n
  refine le_trans (measure_mono ?_) (survival_probability σ h n)
  intro ω hω
  by_contra hn
  exact hω ⟨n, hn⟩

/-- A move in the fixed walk may stay or change the index by one. Index zero
allows a stay or a forward move. -/
def PatrolStep (i j : ℕ) : Prop :=
  i ≤ 20 ∧ j ≤ 20 ∧ (j = i ∨ j = i + 1 ∨ i = j + 1)

/-- The finite walk is fixed before the robber chooses its initial vertex. -/
private theorem patrol_walk : ∀ i : Fin 20, tree.Adj (patrol i.val) (patrol (i.val + 1)) := by
  decide

private theorem trial_legal :
    ∀ (q : Choice) (t : Fin 16), PatrolStep (trialIndex q t.val) (trialIndex q (t.val + 1)) := by
  unfold PatrolStep
  decide

private theorem trial_endpoints : ∀ q : Choice, trialIndex q 0 = 10 ∧ trialIndex q 16 = 10 := by
  decide

/-- Walk forward to A before beginning the trials. -/
private def initialCop (t : ℕ) : Vertex := patrol t

private def initialHistory (r : Vertex) : List Vertex × List Vertex := ([patrol 0], [r])

/-- A strategy can be extended by any legal moves on histories off its actual plays. -/
def LegalStrategy (σ : Strategy) : Prop :=
  ∀ (cs rs : List Vertex) (r : Vertex), Move r (σ cs (r :: rs))

private theorem robber_moves (σ : Strategy) (hσ : LegalStrategy σ) (c : ℕ → Vertex)
    (h : List Vertex × List Vertex) (hn : h.2 ≠ []) (t : ℕ) :
    Move (robberAt σ c h t) (robberAt σ c h (t + 1)) := by
  have hn' : (history σ c h t).2 ≠ [] := by
    cases t with
    | zero => exact hn
    | succ t => simp [history, robberStep]
  generalize hh : history σ c h t = p at hn' ⊢
  rcases p with ⟨cs, rs⟩
  cases rs with
  | nil => exact (hn' rfl).elim
  | cons r rs =>
    have eq : history σ c h (t + 1) =
        robberStep σ (c (t + 1)) (cs, r :: rs) := by rw [history, hh]
    simpa only [robberAt, hh, eq, robberStep, List.headD_cons] using hσ cs rs r

/-- A collision is evaluated after the robber's move and after the cop's move. -/
private def Collision (σ : Strategy) (c : ℕ → Vertex)
    (h : List Vertex × List Vertex) (n : ℕ) : Prop :=
  ∃ t < n, robberAt σ c h (t + 1) = c t ∨ robberAt σ c h (t + 1) = c (t + 1)

private theorem collision_iff (σ : Strategy) (hσ : LegalStrategy σ) (c : ℕ → Vertex)
    (h : List Vertex × List Vertex) (hn : h.2 ≠ []) (n : ℕ) :
    Collision σ c h n ↔ ¬ Survives σ c h n := by
  constructor
  · rintro ⟨t, ht, hc | hc⟩ hs
    · exact (hs t ht).2.1 hc
    · exact (hs t ht).2.2 hc
  · intro hsurvive
    by_contra hcollision
    apply hsurvive
    intro t ht
    exact ⟨robber_moves σ hσ c h hn t,
      fun hc => hcollision ⟨t, ht, Or.inl hc⟩, fun hc => hcollision ⟨t, ht, Or.inr hc⟩⟩

private def CollisionTrials (σ : Strategy) :
    (h : List Vertex × List Vertex) → (n : ℕ) → (Fin n → Choice) → Prop
  | _, 0, _ => False
  | h, n + 1, qs => Collision σ (trialCop (qs 0)) h 16 ∨
      CollisionTrials σ (history σ (trialCop (qs 0)) h 16) n (Fin.tail qs)

private theorem collisionTrials_iff (σ : Strategy) (hσ : LegalStrategy σ)
    (h : List Vertex × List Vertex) (hn : h.2 ≠ []) (n : ℕ) (qs : Fin n → Choice) :
    CollisionTrials σ h n qs ↔ ¬ SurvivesTrials σ h n qs := by
  induction n generalizing h with
  | zero => simp [CollisionTrials, SurvivesTrials]
  | succ n ih =>
    rw [CollisionTrials, SurvivesTrials, SurvivesTrial, collision_iff σ hσ _ _ hn,
      ih _ (by simp [history, robberStep]), not_and_or]

/-- Capture by the end of the first `n` trials, within `10 + 16 * n` cop moves.
The history includes the initial placement and every move of both players. -/
def CapturedThrough (σ : Strategy) (r : Vertex) (n : ℕ) (ω : ℕ → Choice) : Prop :=
  r = patrol 0 ∨ Collision σ initialCop (initialHistory r) 10 ∨
    CollisionTrials σ (history σ initialCop (initialHistory r) 10) n (fun i => ω i.val)

/-- A finite instance of capture, including capture on placement. -/
def Captured (σ : Strategy) (r : Vertex) (ω : ℕ → Choice) : Prop :=
  ∃ n, CapturedThrough σ r n ω

private theorem capturedThrough_of_failure (σ : Strategy) (hσ : LegalStrategy σ)
    (r : Vertex) (n : ℕ) (ω : ℕ → Choice)
    (hn : ω ∉ TrialSurvivalEvent σ (history σ initialCop (initialHistory r) 10) n) :
    CapturedThrough σ r n ω :=
  Or.inr (Or.inr ((collisionTrials_iff σ hσ _ (by simp [history, robberStep]) n _).mpr hn))

private theorem survival_bound (σ : Strategy) (hσ : LegalStrategy σ) (r : Vertex) (n : ℕ) :
    law {ω | ¬ CapturedThrough σ r n ω} ≤ (3 / 4 : ℝ≥0∞) ^ n :=
  (measure_mono fun ω hω => by
    by_contra hn
    exact hω (capturedThrough_of_failure σ hσ r n ω hn)).trans (survival_probability σ _ n)

private theorem almostSure_capture (σ : Strategy) (hσ : LegalStrategy σ) (r : Vertex) :
    ∀ᵐ ω ∂law, Captured σ r ω := by
  filter_upwards [trials_almostSure σ (history σ initialCop (initialHistory r) 10)] with ω hω
  obtain ⟨n, hn⟩ := hω
  exact ⟨n, capturedThrough_of_failure σ hσ r n ω hn⟩

/-- The strategy's patrol starts at index zero, has twenty edges, and each
sixteen-move trial starts and ends at index ten. -/
def LegalPatrol : Prop :=
    (∀ i < 20, tree.Adj (patrol i) (patrol (i + 1))) ∧
    (∀ t < 10, PatrolStep t (t + 1)) ∧
    (∀ q, trialIndex q 0 = 10 ∧ trialIndex q 16 = 10 ∧
      ∀ t < 16, PatrolStep (trialIndex q t) (trialIndex q (t + 1)))

private theorem legal_fixed_patrol : LegalPatrol := by
  refine ⟨fun i hi => patrol_walk ⟨i, hi⟩, ?_, ?_⟩
  · intro t ht
    exact ⟨by omega, by omega, Or.inr (Or.inl rfl)⟩
  · exact fun q => ⟨(trial_endpoints q).1, (trial_endpoints q).2,
      fun t ht => trial_legal q ⟨t, ht⟩⟩


private theorem root_routes : ∀ v : Vertex,
    v = center ∨ tree.Adj v center ∨ (tree.Adj v (parent v) ∧ tree.Adj (parent v) center) := by
  decide

private theorem far_unique_neighbor : ∀ u v : Vertex,
    u ≠ center → ¬ tree.Adj u center → tree.Adj u v → v = parent u := by decide

private theorem tree_connected : tree.Connected := by
  have root (v : Vertex) : tree.Reachable v center := by
    rcases root_routes v with hv | hv | ⟨h₁, h₂⟩
    · subst v
      rfl
    · exact hv.reachable
    · exact h₁.reachable.trans h₂.reachable
  exact ⟨fun u v => (root u).trans (root v).symm⟩

private theorem tree_isTree : tree.IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨tree_connected, ?_⟩
  have hc : tree.edgeFinset.card = 8 := by decide
  rw [Nat.card_eq_fintype_card (α := Vertex), Nat.card_eq_fintype_card (α := tree.edgeSet),
    ← SimpleGraph.edgeFinset_card, hc, Fintype.card_fin]

private def degreeIn (s : Finset Vertex) (v : Vertex) : ℕ :=
  (s.filter (tree.Adj v)).card

private theorem degreeIn_eq {s : Finset Vertex} (v : (s : Set Vertex)) :
    (tree.induce (s : Set Vertex)).degree v = degreeIn s v := by
  unfold SimpleGraph.degree degreeIn
  calc
    _ = (((tree.induce (s : Set Vertex)).neighborFinset v).map
        (Function.Embedding.subtype (· ∈ (s : Set Vertex)))).card := by rw [Finset.card_map]
    _ = _ := by
      congr 1
      ext w
      simp [and_comm]

private theorem origin_is_center {s : Finset Vertex} {o : (s : Set Vertex)}
    (h : (tree.induce (s : Set Vertex)).degree o = 3) : o.val = center := by
  have hle : degreeIn s o.val ≤ degreeIn Finset.univ o.val :=
    Finset.card_le_card fun _ hx => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  rw [← degreeIn_eq o, h] at hle
  exact (show ∀ v : Vertex, 3 ≤ degreeIn Finset.univ v → v = center by decide) _ hle

private theorem far_parent_mem {s : Finset Vertex} (hc : center ∈ s)
    (ht : (tree.induce (s : Set Vertex)).Connected) (v : (s : Set Vertex))
    (hv : v.val ≠ center) (hna : ¬ tree.Adj v.val center) : parent v.val ∈ s := by
  obtain ⟨p⟩ := ht v ⟨center, hc⟩
  have hne : v ≠ (⟨center, hc⟩ : (s : Set Vertex)) :=
    fun e => hv (congrArg Subtype.val e)
  have he := far_unique_neighbor v.val p.snd.val hv hna (p.adj_snd (p.not_nil_of_ne hne))
  rw [← he]
  exact p.snd.property

private theorem induced_dist_le_two {s : Finset Vertex} (o v : (s : Set Vertex))
    (ho : o.val = center) (ht : (tree.induce (s : Set Vertex)).Connected) :
    (tree.induce (s : Set Vertex)).dist o v ≤ 2 := by
  rcases root_routes v.val with hv | ha | ⟨ha, hb⟩
  · have eq : v = o := Subtype.ext (hv.trans ho.symm)
    simp [eq]
  · have ha' : (tree.induce (s : Set Vertex)).Adj v o := by simpa [ho] using ha
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha'.symm]
    decide
  · by_cases hnear : v.val = center ∨ tree.Adj v.val center
    · rcases hnear with hv | hvc
      · have eq : v = o := Subtype.ext (hv.trans ho.symm)
        simp [eq]
      · have ha' : (tree.induce (s : Set Vertex)).Adj v o := by simpa [ho] using hvc
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha'.symm]
        decide
    · push Not at hnear
      let w : (s : Set Vertex) :=
        ⟨parent v.val, far_parent_mem (ho ▸ o.property) ht v hnear.1 hnear.2⟩
      have hvw : (tree.induce (s : Set Vertex)).Adj v w := ha
      have hwo : (tree.induce (s : Set Vertex)).Adj w o := by simpa [w, ho] using hb
      exact SimpleGraph.dist_le (.cons hwo.symm (.cons hvw.symm .nil))

/-- Kowal's induced triods on this graph, with their chosen degree-three origin. -/
def IsTriod (s : Finset Vertex) (o : (s : Set Vertex)) : Prop :=
  (tree.induce (s : Set Vertex)).IsTree ∧ (tree.induce (s : Set Vertex)).degree o = 3 ∧
  (∀ v : (s : Set Vertex), (tree.induce (s : Set Vertex)).degree v = 3 → v = o) ∧
  (s.filter (fun v => degreeIn s v = 1)).card = 3

/-- The closest leaf is at distance `k` in the triod. -/
def TriodSize (s : Finset Vertex) (o : (s : Set Vertex)) (k : ℕ) : Prop :=
  (∀ v : (s : Set Vertex), (tree.induce (s : Set Vertex)).degree v = 1 →
    k ≤ (tree.induce (s : Set Vertex)).dist o v) ∧
  ∃ v : (s : Set Vertex), (tree.induce (s : Set Vertex)).degree v = 1 ∧
    (tree.induce (s : Set Vertex)).dist o v = k

/-- The greatest distance in the ambient tree to the nearest vertex of `s`. -/
def TriodEccentricity (s : Finset Vertex) (k : ℕ) : Prop :=
  (∀ u : Vertex, ∃ v ∈ s, tree.dist u v ≤ k) ∧
  ∃ u : Vertex, ∀ v ∈ s, k ≤ tree.dist u v

private theorem missing_arm {s : Finset Vertex} (hd : degreeIn s center = 3) :
    ∃ a : Arm, middle a ∉ s := by
  by_contra! h
  have hmid : ∀ a : Arm, tree.Adj center (middle a) := by decide
  have hs : (Finset.univ.image middle) ⊆ s.filter (tree.Adj center) := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨h a, hmid a⟩
  have hl := Finset.card_le_card hs
  change (Finset.univ.image middle).card ≤ degreeIn s center at hl
  rw [hd, show (Finset.univ.image middle).card = 4 by decide] at hl
  omega

private theorem tip_neighbors : ∀ (a : Arm) (v : Vertex),
    Move (tip a) v → v = middle a ∨ v = tip a := by decide

private theorem ambient_dist_le_two (v : Vertex) : tree.dist v center ≤ 2 := by
  rcases root_routes v with rfl | h | ⟨ha, hb⟩
  · simp
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]
    decide
  · exact SimpleGraph.dist_le (.cons ha (.cons hb .nil))

private theorem triod_eccentricity_two {s : Finset Vertex} {o : (s : Set Vertex)}
    (ht : IsTriod s o) : TriodEccentricity s 2 := by
  have ho := origin_is_center ht.2.1
  have hc : center ∈ s := ho ▸ o.property
  have hd := (degreeIn_eq o).symm.trans ht.2.1
  rw [ho] at hd
  obtain ⟨a, ha⟩ := missing_arm hd
  have hf : ∀ a : Arm, tip a ≠ center ∧ ¬tree.Adj (tip a) center ∧
      parent (tip a) = middle a := by decide
  have htip : tip a ∉ s := by
    intro h
    have hp := far_parent_mem hc ht.1.connected ⟨tip a, h⟩ (hf a).1 (hf a).2.1
    exact ha ((hf a).2.2 ▸ hp)
  refine ⟨fun u => ⟨center, hc, ambient_dist_le_two u⟩, tip a, ?_⟩
  intro v hv
  have hnm : ¬ Move (tip a) v := by
    intro hm
    rcases tip_neighbors a v hm with rfl | rfl
    · exact ha hv
    · exact htip hv
  exact tree_connected.one_lt_dist_of_ne_of_not_adj
    (fun eq => hnm (Or.inl eq)) (fun hadj => hnm (Or.inr hadj))

private def threeArms : Finset Vertex := {0, 1, 2, 3, 4, 5, 6}

private def threeOrigin : (threeArms : Set Vertex) := ⟨center, by decide⟩

private theorem three_connected : (tree.induce (threeArms : Set Vertex)).Connected := by
  have hclosed : ∀ v : Vertex, v ∈ threeArms → parent v ∈ threeArms := by decide
  have root (v : (threeArms : Set Vertex)) :
      (tree.induce (threeArms : Set Vertex)).Reachable v threeOrigin := by
    rcases root_routes v.val with hv | ha | ⟨ha, hb⟩
    · have eq : v = threeOrigin := Subtype.ext hv
      rw [eq]
    · exact SimpleGraph.Adj.reachable (G := tree.induce _) ha
    · let w : (threeArms : Set Vertex) := ⟨parent v.val, hclosed v.val v.property⟩
      have hvw : (tree.induce (threeArms : Set Vertex)).Adj v w := ha
      have hwo : (tree.induce (threeArms : Set Vertex)).Adj w threeOrigin := hb
      exact hvw.reachable.trans hwo.reachable
  let _ : Nonempty (threeArms : Set Vertex) := ⟨threeOrigin⟩
  exact ⟨fun v w => (root v).trans (root w).symm⟩

private theorem three_isTriod : IsTriod threeArms threeOrigin := by
  refine ⟨⟨three_connected, tree_isTree.isAcyclic.induce _⟩, ?_, ?_, ?_⟩
  · rw [degreeIn_eq]
    decide
  · intro v hv
    exact Subtype.ext (origin_is_center hv)
  · decide

private theorem three_size_two : TriodSize threeArms threeOrigin 2 := by
  have hleaf : ∀ v : Vertex, v ∈ threeArms → degreeIn threeArms v = 1 →
      center ≠ v ∧ ¬ tree.Adj center v := by decide
  have hl (v : (threeArms : Set Vertex))
      (hv : (tree.induce (threeArms : Set Vertex)).degree v = 1) :
      2 ≤ (tree.induce (threeArms : Set Vertex)).dist threeOrigin v := by
    rw [degreeIn_eq] at hv
    have hc := hleaf v.val v.property hv
    exact three_connected.one_lt_dist_of_ne_of_not_adj (fun he => hc.1 (congrArg Subtype.val he))
      hc.2
  refine ⟨hl, ?_⟩
  let leaf : (threeArms : Set Vertex) := ⟨tip 0, by decide⟩
  have hd : (tree.induce (threeArms : Set Vertex)).degree leaf = 1 := by
    rw [degreeIn_eq]
    decide
  exact ⟨leaf, hd, le_antisymm (induced_dist_le_two threeOrigin leaf rfl three_connected) (hl _ hd)⟩

/-- A largest-triod size and the minimum eccentricity among the triods of that
size. Both optimizations range over all induced triods. -/
def ExactTriodParameters (size ecc : ℕ) : Prop :=
  (∃ s o, IsTriod s o ∧ TriodSize s o size ∧ TriodEccentricity s ecc) ∧
  (∀ s o k, IsTriod s o → TriodSize s o k → k ≤ size) ∧
  (∀ s o k, IsTriod s o → TriodSize s o size → TriodEccentricity s k → ecc ≤ k)

private theorem triod_parameters : ExactTriodParameters 2 2 := by
  refine ⟨⟨threeArms, threeOrigin, three_isTriod, three_size_two,
    triod_eccentricity_two three_isTriod⟩, ?_, ?_⟩
  · rintro s o k ht ⟨_, v, _, hdist⟩
    rw [← hdist]
    exact induced_dist_le_two o v (origin_is_center ht.2.1) ht.1.connected
  · intro s o k ht _ he
    obtain ⟨u, hu⟩ := (triod_eccentricity_two ht).2
    obtain ⟨v, hv, hle⟩ := he.1 u
    exact (hu v hv).trans hle

/-- Each row lists sufficient subsets of reachable robber positions. The robber
uses only the centre and the first three arms, while the cop can use all four. -/
private def survivalMasks (c : Vertex) : List (Finset Vertex) :=
  ![[{1, 2, 4}, {1, 2, 6}, {2, 3, 4}, {2, 5, 6}, {3, 4, 6}, {4, 5, 6}],
    [{0, 3, 4, 5}, {0, 3, 5, 6}, {2, 3, 4}, {2, 5, 6}, {3, 4, 5, 6}],
    [{0, 3, 4}, {0, 5, 6}],
    [{0, 1, 2, 5}, {0, 1, 5, 6}, {1, 2, 4}, {1, 2, 5, 6}, {4, 5, 6}],
    [{0, 1, 2}, {0, 5, 6}],
    [{0, 1, 2, 3}, {0, 1, 3, 4}, {1, 2, 3, 4}, {1, 2, 6}, {3, 4, 6}],
    [{0, 1, 2}, {0, 3, 4}],
    [{1, 2, 3, 4}, {1, 2, 5, 6}, {3, 4, 5, 6}],
    [{0, 1, 2, 3, 4}, {0, 1, 2, 5, 6}, {0, 3, 4, 5, 6}]] c

private def nextSurvivors (c d : Vertex) (s : Finset Vertex) : Finset Vertex :=
  Finset.univ.filter fun v => ∃ u ∈ s, SurvivesRound c d u v

private theorem survivalMasks_initial :
    ∀ c : Vertex, ∃ s ∈ survivalMasks c, s ⊆ Finset.univ.erase c := by decide

set_option maxRecDepth 5000 in
private theorem survivalMasks_nonempty :
    ∀ c : Vertex, ∀ s ∈ survivalMasks c, s.Nonempty := by decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem survivalMasks_closed :
    ∀ c d : Vertex, Move c d → ∀ s ∈ survivalMasks c,
      ∃ s' ∈ survivalMasks d, s' ⊆ nextSurvivors c d s := by decide

private def FiniteEvasion (c r : ℕ → Vertex) (n : ℕ) : Prop :=
  r 0 ≠ c 0 ∧ ∀ t < n, SurvivesRound (c t) (c (t + 1)) (r t) (r (t + 1))

private theorem finite_evasion (c : ℕ → Vertex) (hc : ∀ t, Move (c t) (c (t + 1))) :
    ∀ n, ∃ r, FiniteEvasion c r n := by
  have hall (n : ℕ) :
      ∃ s ∈ survivalMasks (c n), ∀ v ∈ s, ∃ r, FiniteEvasion c r n ∧ r n = v := by
    induction n with
    | zero =>
      obtain ⟨s, hs, hsub⟩ := survivalMasks_initial (c 0)
      exact ⟨s, hs, fun v hv => ⟨fun _ => v, ⟨(Finset.mem_erase.mp (hsub hv)).1,
        fun t ht => (Nat.not_lt_zero t ht).elim⟩, rfl⟩⟩
    | succ n ih =>
      obtain ⟨s, hs, hr⟩ := ih
      obtain ⟨s', hs', hsub⟩ := survivalMasks_closed _ _ (hc n) s hs
      refine ⟨s', hs', fun v hv => ?_⟩
      obtain ⟨u, hu, huv⟩ := (Finset.mem_filter.mp (hsub hv)).2
      obtain ⟨r, ⟨hzero, hr⟩, heq⟩ := hr u hu
      refine ⟨Function.update r (n + 1) v, ⟨?_, ?_⟩, by simp⟩
      · simpa [Function.update] using hzero
      · intro t ht
        by_cases htn : t = n
        · subst t
          simpa [Function.update, heq] using huv
        · have hlt : t < n := by omega
          simpa [Function.update, show t ≠ n + 1 by omega,
            htn] using hr t hlt
  intro n
  obtain ⟨s, hs, h⟩ := hall n
  obtain ⟨v, hv⟩ := survivalMasks_nonempty _ _ hs
  exact (h v hv).imp fun _ => And.left

private def Extendible (c : ℕ → Vertex) (t : ℕ) (u : Vertex) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∃ r : ℕ → Vertex, r t = u ∧
    ∀ k, t ≤ k → k < n → SurvivesRound (c k) (c (k + 1)) (r k) (r (k + 1))

private theorem extendible_step {c : ℕ → Vertex} {t : ℕ} {u : Vertex}
    (hu : Extendible c t u) :
    ∃ v, SurvivesRound (c t) (c (t + 1)) u v ∧ Extendible c (t + 1) v := by
  have hn : ∃ᶠ n : ℕ in atTop, ∃ v : Vertex,
      SurvivesRound (c t) (c (t + 1)) u v ∧
      ∃ r : ℕ → Vertex, r (t + 1) = v ∧
        ∀ k, t + 1 ≤ k → k < n → SurvivesRound (c k) (c (k + 1)) (r k) (r (k + 1)) := by
    apply (hu.and_eventually (eventually_gt_atTop t)).mono
    intro n hn
    obtain ⟨⟨r, heq, hr⟩, hlt⟩ := hn
    exact ⟨r (t + 1), (by simpa only [heq] using hr t le_rfl hlt), r, rfl,
      fun k hk => hr k (Nat.le_of_succ_le hk)⟩
  obtain ⟨v, hv⟩ := frequently_exists.mp hn
  exact ⟨v, (hv.mono fun _ h => h.1).exists.choose_spec, hv.mono fun _ h => h.2⟩

private theorem infinite_evasion (c : ℕ → Vertex) (hc : ∀ t, Move (c t) (c (t + 1))) :
    ∃ r : ℕ → Vertex, r 0 ≠ c 0 ∧
      ∀ t, SurvivesRound (c t) (c (t + 1)) (r t) (r (t + 1)) := by
  have hn : ∃ᶠ n : ℕ in atTop, ∃ u : Vertex, u ≠ c 0 ∧
      ∃ r, FiniteEvasion c r n ∧ r 0 = u :=
    Frequently.of_forall fun n => by
      obtain ⟨r, hr⟩ := finite_evasion c hc n
      exact ⟨r 0, hr.1, r, hr, rfl⟩
  obtain ⟨u, hu⟩ := frequently_exists.mp hn
  have hne : u ≠ c 0 := (hu.mono fun _ h => h.1).exists.choose_spec
  have hstart : Extendible c 0 u := hu.mono fun _ ⟨_, r, hr, heq⟩ =>
    ⟨r, heq, fun k _ hk => hr.2 k hk⟩
  let next (t : ℕ) (v : {v // Extendible c t v}) :=
    Classical.choose (extendible_step v.property)
  have hnext (t : ℕ) (v : {v // Extendible c t v}) :=
    Classical.choose_spec (extendible_step v.property)
  let r : (t : ℕ) → {v // Extendible c t v} :=
    Nat.rec ⟨u, hstart⟩ fun t v => ⟨next t v, (hnext t v).2⟩
  exact ⟨fun t => (r t).val, hne, fun t => (hnext t (r t)).1⟩

/-- The nine-vertex witness has both triod parameters equal to two. Its legal fixed
patrol captures at radius zero almost surely, with geometric survival bounds. -/
theorem result :
    tree.IsTree ∧ ExactTriodParameters 2 2 ∧ LegalPatrol ∧
    ∀ σ, LegalStrategy σ → ∀ r,
      (∀ᵐ ω ∂law, Captured σ r ω) ∧
      ∀ n, law {ω | ¬ CapturedThrough σ r n ω} ≤ (3 / 4 : ℝ≥0∞) ^ n :=
  ⟨tree_isTree, triod_parameters, legal_fixed_patrol,
    fun σ hσ r => ⟨almostSure_capture σ hσ r, survival_bound σ hσ r⟩⟩

end KowalReversiblePatrol
