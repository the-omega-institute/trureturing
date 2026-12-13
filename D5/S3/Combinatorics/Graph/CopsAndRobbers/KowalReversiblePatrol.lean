/- GID: D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: A repeated physical patrol segment conceals the next arm on a four-arm tree. -/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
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
theorem trial_has_capture (σ : Strategy) (h : List Vertex × List Vertex) :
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

end KowalReversiblePatrol
