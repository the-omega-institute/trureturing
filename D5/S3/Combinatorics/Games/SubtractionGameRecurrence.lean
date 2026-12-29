/- GID: D5/S3/Combinatorics/Games/SubtractionGameRecurrence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Games/SubtractionGameRecurrence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Payoff and zero-sum score recurrences for subtraction games. -/

import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Range
import Lean.Elab.Tactic.Omega

namespace D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen


namespace ShortMove

/-- A legal move belongs to `S` and removes at most the current heap. -/
def Legal (S : Nat → Prop) (h s : Nat) : Prop :=
  S s ∧ s ≤ h

/-- Antagonistic play maximizes the mover's payoff `A`, breaking ties by minimizing
the opponent's payoff `B`. -/
structure AvA (S : Nat → Prop) (A B : Nat → Nat) : Prop where
  terminal : ∀ h, (¬ ∃ s, Legal S h s) → A h = 0 ∧ B h = 0
  selected : ∀ h, (∃ s, Legal S h s) →
    ∃ s, Legal S h s ∧ A h = s + B (h-s) ∧ B h = A (h-s)
  preferred : ∀ h s, Legal S h s →
    s + B (h-s) ≤ A h ∧ (s + B (h-s) = A h → B h ≤ A (h-s))

/-- The zero-sum score is zero at a terminal heap and otherwise maximizes the move size
minus the continuation score. -/
structure Score (S : Nat → Prop) (z : Nat → Int) : Prop where
  terminal : ∀ h, (¬ ∃ s, Legal S h s) → z h = 0
  selected : ∀ h, (∃ s, Legal S h s) →
    ∃ s, Legal S h s ∧ z h = (s : Int) - z (h-s)
  upper : ∀ h s, Legal S h s → (s : Int) - z (h-s) ≤ z h

def Margin (A B : Nat → Nat) (h : Nat) : Int := (A h : Int) - B h

theorem total_payoff {S A B} (positive : ∀ s, S s → 0 < s)
    (game : AvA S A B) (h : Nat) : A h + B h ≤ h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases available : ∃ s, Legal S h s
    · obtain ⟨s, ⟨hs, le⟩, hA, hB⟩ := game.selected h available
      have pos := positive s hs
      have smaller : h - s < h := by omega
      have bound := ih (h-s) smaller
      omega
    · obtain ⟨hA, hB⟩ := game.terminal h available
      omega

/-- The payoff difference equals the zero-sum score when no legal move can improve it
against the continuation payoffs. -/
theorem margin_eq_score {S A B z} (positive : ∀ s, S s → 0 < s)
    (game : AvA S A B) (score : Score S z)
    (margin_best : ∀ h s, Legal S h s →
      (s : Int) - Margin A B (h-s) ≤ Margin A B h)
    (h : Nat) : z h = Margin A B h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases available : ∃ s, Legal S h s
    · obtain ⟨u, hu, hzu⟩ := score.selected h available
      obtain ⟨v, hv, hAv, hBv⟩ := game.selected h available
      have pu := positive u hu.1
      have ule := hu.2
      have pv := positive v hv.1
      have vle := hv.2
      have u_lt : h-u < h := by omega
      have v_lt : h-v < h := by omega
      have from_score := margin_best h u hu
      rw [← ih (h-u) u_lt, ← hzu] at from_score
      have from_game := score.upper h v hv
      rw [ih (h-v) v_lt] at from_game
      apply Int.le_antisymm from_score
      unfold Margin at *
      omega
    · obtain ⟨hA, hB⟩ := game.terminal h available
      simp [Margin, hA, hB, score.terminal h available]

end ShortMove


namespace ShortMove

def Band (S : Nat → Prop) (M : Nat) (A B : Nat → Nat) (h : Nat) : Prop :=
  ∀ t, M ∣ t → 2*t ≤ h → h < 2*t+2*M →
    (h < 2*t+M → B h = t ∧ t ≤ A h ∧
      ∀ s, S s → 2*t+s ≤ h → t+s ≤ A h) ∧
    (2*t+M ≤ h → A h = t+M ∧ t ≤ B h ∧
      ∀ s, S s → 2*t+M+s ≤ h → t+s ≤ B h)

private theorem phase (h M : Nat) (positive : 0 < M) :
    ∃ t, M ∣ t ∧ 2*t ≤ h ∧ h < 2*t+2*M := by
  refine ⟨M * (h / (2*M)), ⟨h / (2*M), rfl⟩, ?_, ?_⟩
  all_goals
    have hdiv := Nat.mod_add_div h (2*M)
    rw [Nat.mul_assoc] at hdiv
    have hmod := Nat.mod_lt h (by omega : 0 < 2*M)
    omega

private theorem strict_improvement_same_second {S M A B x y s}
    (positive : 0 < M) (step_pos : 0 < s) (step_le : s ≤ M) (member : S s)
    (offset : y = x + (M-s)) (xBand : Band S M A B x) (yBand : Band S M A B y)
    (total_y : A y + B y ≤ y) (improved : M+B x < s+B y) :
    A y = A x := by
  obtain ⟨t, ht, hxlo, hxhi⟩ := phase x M positive
  obtain ⟨xLow, xHigh⟩ := xBand t ht hxlo hxhi
  by_cases lx : x < 2*t+M
  · obtain ⟨bxt, _⟩ := xLow lx
    have hylo : 2*t ≤ y := by omega
    have hyhi : y < 2*t+2*M := by omega
    obtain ⟨yLow, yHigh⟩ := yBand t ht hylo hyhi
    by_cases ly : y < 2*t+M
    · obtain ⟨byt, _⟩ := yLow ly
      omega
    · obtain ⟨ay, _⟩ := yHigh (by omega)
      omega
  · obtain ⟨ax, _, bxLower⟩ := xHigh (by omega)
    by_cases stay : y < 2*t+2*M
    · obtain ⟨ay, _⟩ := (yBand t ht (by omega) stay).2 (by omega)
      omega
    · have ht' : M ∣ t+M := Nat.dvd_add ht (Nat.dvd_refl M)
      have by' := (yBand (t+M) ht' (by omega) (by omega)).1 (by omega)
      have bx' := bxLower s member (by omega)
      omega

private theorem anchored_step {S M A B h}
    (game : AvA S A B) (at_least : M ≤ h) (largest : S M)
    (lower_second : ∀ s, S s → A (h-M) ≤ A (h-s))
    (strict_case : ∀ s, S s → M+B (h-M) < s+B (h-s) →
      A (h-s) = A (h-M)) :
    B h = A (h-M) ∧
      (∀ s, Legal S h s → (s : Int) - Margin A B (h-s) ≤ Margin A B h) := by
  obtain ⟨chosen, hc, payoff1, payoff2⟩ :=
    game.selected h ⟨M, largest, at_least⟩
  have Mpreferred := game.preferred h M ⟨largest, at_least⟩
  have anchor : B h = A (h-M) := by
    by_cases strict : M+B (h-M) < A h
    · have same := strict_case chosen hc.1 (by omega)
      omega
    · have eq : M+B (h-M) = A h := by omega
      have less := Mpreferred.2 eq
      have greater := lower_second chosen hc.1
      omega
  refine ⟨anchor, ?_⟩
  intro s hs
  have first := (game.preferred h s hs).1
  have second := lower_second s hs.1
  unfold Margin
  omega

end ShortMove


namespace ShortMove

def MonotoneShifts (S : Nat → Prop) (M : Nat) (A B : Nat → Nat) (h : Nat) : Prop :=
  ∀ s, S s → M-s ≤ h → A (h-(M-s)) ≤ A h ∧ B (h-(M-s)) ≤ B h

private theorem base_zero_invariants {S M A B} (game : AvA S A B) (largest : S M)
    (bounds : ∀ s, S s → 0 < s ∧ s ≤ M)
    (short_second : ∀ n, n < M → B n = 0) (h : Nat) :
    Band S M A B h ∧ MonotoneShifts S M A B h ∧
      (∀ s, Legal S h s → (s : Int) - Margin A B (h-s) ≤ Margin A B h) ∧
      (M ≤ h → B h = A (h-M)) := by
  have Mpos := (bounds M largest).1
  have total := total_payoff (fun s hs => (bounds s hs).1) game
  have short_mono (x y : Nat) (order : x ≤ y) (below : y < M) : A x ≤ A y := by
    have xbelow : x < M := by omega
    by_cases someLegal : ∃ s, Legal S x s
    · obtain ⟨s, hs, payoff1, _⟩ := game.selected x someLegal
      have hsy : Legal S y s := ⟨hs.1, Nat.le_trans hs.2 order⟩
      have pref := (game.preferred y s hsy).1
      rw [short_second (x-s) (by omega), Nat.add_zero] at payoff1
      omega
    · have zero := (game.terminal x someLegal).1
      omega
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases small : h < M
    · have bh := short_second h small
      refine ⟨?_, ?_, ?_, by omega⟩
      · intro t ht hlo hhi
        have zero : t = 0 := by
          by_cases same : t = 0
          · exact same
          · have lie := Nat.le_of_dvd (Nat.pos_of_ne_zero same) ht
            omega
        subst t
        constructor
        · intro _
          refine ⟨bh, Nat.zero_le _, ?_⟩
          intro s hs le
          have pref := (game.preferred h s ⟨hs, by omega⟩).1
          rw [short_second (h-s) (by omega), Nat.add_zero] at pref
          omega
        · omega
      · intro s hs le
        exact ⟨short_mono (h-(M-s)) h (by omega) small,
          by rw [short_second _ (by omega), bh]⟩
      · intro s hs
        have pref := (game.preferred h s hs).1
        have zero := short_second (h-s) (by omega)
        simp only [Margin, zero, bh]
        rw [zero, Nat.add_zero] at pref
        omega
    · have large : M ≤ h := by omega
      have lower_second (s : Nat) (hs : S s) : A (h-M) ≤ A (h-s) := by
        obtain ⟨pos, le⟩ := bounds s hs
        have smaller := (ih (h-s) (by omega)).2.1 s hs (by omega)
        rw [show h-s-(M-s) = h-M by omega] at smaller
        exact smaller.1
      have strict_case (s : Nat) (hs : S s) (improved : M+B (h-M) < s+B (h-s)) :
          A (h-s) = A (h-M) := by
        obtain ⟨pos, le⟩ := bounds s hs
        exact strict_improvement_same_second Mpos pos le hs (by omega)
          (ih (h-M) (by omega)).1 (ih (h-s) (by omega)).1 (total (h-s)) improved
      obtain ⟨anchor, margin_best⟩ := anchored_step game large largest lower_second strict_case
      have new_band : Band S M A B h := by
        intro t ht hlo hhi
        constructor
        · intro low
          have t_ge : M ≤ t := by
            by_cases zero : t = 0
            · omega
            · exact Nat.le_of_dvd (Nat.pos_of_ne_zero zero) ht
          have ht' : M ∣ t-M := Nat.dvd_sub ht (Nat.dvd_refl M)
          have previous :=
            ((ih (h-M) (by omega)).1 (t-M) ht' (by omega) (by omega)).2 (by omega)
          have bh : B h = t := by omega
          have big := (game.preferred h M ⟨largest, large⟩).1
          refine ⟨bh, by omega, ?_⟩
          intro s hs le
          have pos := (bounds s hs).1
          have b_child :=
            ((ih (h-s) (by omega)).1 t ht (by omega) (by omega)).1 (by omega)
          have pref := (game.preferred h s ⟨hs, by omega⟩).1
          omega
        · intro high
          have from_low :=
            ((ih (h-M) (by omega)).1 t ht (by omega) (by omega)).1 (by omega)
          have lower := (game.preferred h M ⟨largest, large⟩).1
          obtain ⟨chosen, hc, pay, _⟩ := game.selected h ⟨M, largest, large⟩
          obtain ⟨pos, le⟩ := bounds chosen hc.1
          obtain ⟨child_low, child_high⟩ :=
            (ih (h-chosen) (by omega)).1 t ht (by omega) (by omega)
          have av : A h = t+M := by
            by_cases low : h-chosen < 2*t+M
            · obtain ⟨bchild, _, _⟩ := child_low low
              omega
            · obtain ⟨achild, _, _⟩ := child_high (by omega)
              have tchild := total (h-chosen)
              have hc_le := hc.2
              omega
          refine ⟨av, by omega, ?_⟩
          intro s hs le'
          have excellent := from_low.2.2 s hs (by omega)
          omega
      refine ⟨new_band, ?_, margin_best, fun _ => anchor⟩
      intro s hs le
      by_cases zero : M-s = 0
      · simp [zero]
      have xlt : h-(M-s) < h := by omega
      by_cases cross : h-(M-s) < M
      · have hupper : h < 2*M := by
          have pos := (bounds s hs).1
          omega
        have a_high := (new_band 0 (Nat.dvd_zero M) (by omega) (by omega)).2 (by omega)
        have earlier := total (h-(M-s))
        have bhx := short_second _ cross
        omega
      have x_large : M ≤ h-(M-s) := by omega
      have anchor_x := (ih (h-(M-s)) xlt).2.2.2 x_large
      obtain ⟨chosen, hc, pay, _⟩ := game.selected (h-(M-s)) ⟨M, largest, x_large⟩
      have pos := (bounds chosen hc.1).1
      have child_co := (ih (h-chosen) (by omega)).2.1 s hs (by have := hc.2; omega)
      have child_eq : h-chosen-(M-s) = h-(M-s)-chosen := by omega
      rw [child_eq] at child_co
      have pref := (game.preferred h chosen ⟨hc.1, by have := hc.2; omega⟩).1
      have child_co_M := (ih (h-M) (by omega)).2.1 s hs (by omega)
      have child_eq_M : h-M-(M-s) = h-(M-s)-M := by omega
      rw [child_eq_M] at child_co_M
      omega

private theorem base_zero_agreement {S M A B z} (game : AvA S A B) (score : Score S z)
    (largest : S M) (bounds : ∀ s, S s → 0 < s ∧ s ≤ M)
    (base : ∀ n, n < M → B n = 0) :
    ∀ h, z h = Margin A B h :=
  margin_eq_score (fun s hs => (bounds s hs).1) game score
    (fun h => (base_zero_invariants game largest bounds base h).2.2.1)

theorem short_move_invariants {S M A B} (game : AvA S A B) (largest : S M)
    (bounds : ∀ s, S s → 0 < s ∧ s ≤ M ∧ M ≤ 2*s) (h : Nat) :
    Band S M A B h ∧ MonotoneShifts S M A B h ∧
      (∀ s, Legal S h s → (s : Int) - Margin A B (h-s) ≤ Margin A B h) ∧
      (M ≤ h → B h = A (h-M)) := by
  apply base_zero_invariants game largest (fun s hs => ⟨(bounds s hs).1, (bounds s hs).2.1⟩)
  intro n below
  by_cases available : ∃ s, Legal S n s
  · obtain ⟨s, hs, _, payoff⟩ := game.selected n available
    rw [payoff]
    apply (game.terminal (n-s) ?_).1
    rintro ⟨u, hu⟩
    have first := (bounds s hs.1).2.2
    have second := (bounds u hu.1).2.2
    have sle := hs.2
    have ule := hu.2
    omega
  · exact (game.terminal n available).2

end ShortMove

namespace ShortMove

variable {α : Type u}

private def table (step : Array α → Nat → α) (n : Nat) : Array α :=
  (List.range n).foldl
    (fun values i => values.push (step values i))
    (List.toArray ([] : List α))

private def value (step : Array α → Nat → α) (terminal : α) (n : Nat) : α :=
  ((table step (n + 1))[n]?).getD terminal

private theorem table_succ (step : Array α → Nat → α) (n : Nat) :
    table step (n + 1) = (table step n).push (step (table step n) n) := by
  simp only [table, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

private theorem table_size (step : Array α → Nat → α) (n : Nat) :
    (table step n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [table_succ, Array.size_push, ih]

private theorem table_prefix (step : Array α → Nat → α) (terminal : α)
    (n k : Nat) (hk : k < n) :
    ((table step n)[k]?).getD terminal = value step terminal k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hkn : k < n
    · have hne : k ≠ n := by omega
      have hne' : n ≠ k := by omega
      have hnlt : ¬ n < k := by omega
      rw [table_succ]
      simpa [Array.getElem?_push, table_size, hkn, hne, hne', hnlt]
        using ih hkn
    · have he : k = n := by omega
      subst k
      rfl

private theorem value_step (step : Array α → Nat → α) (terminal : α) (n : Nat) :
    value step terminal n = step (table step n) n := by
  unfold value
  rw [table_succ]
  rw [Array.getElem?_push, table_size, ite_eq_left (show n = n from rfl), Option.getD_some]

end ShortMove

namespace ShortMove

private def legalMoves (moves : List Nat) (heap : Nat) : List Nat :=
  moves.filter (fun step => decide (0 < step ∧ step ≤ heap))

private def scoreFinish : List Int → Int
  | [] => 0
  | first :: rest => rest.foldl max first

private theorem scoreFold (first : Int) (rest : List Int) :
    (∃ selected ∈ first :: rest, rest.foldl max first = selected) ∧
    (∀ candidate ∈ first :: rest, candidate ≤ rest.foldl max first) := by
  induction rest generalizing first with
  | nil => simp
  | cons next rest inductionHypothesis =>
    obtain ⟨⟨selected, member, equation⟩, bound⟩ := inductionHypothesis (max first next)
    have choice : max first next = first ∨ max first next = next := by omega
    constructor
    · refine ⟨selected, ?_, equation⟩
      simp only [List.mem_cons] at member ⊢
      rcases member with same | member
      · rcases choice with choice | choice <;> simp_all
      · exact Or.inr (Or.inr member)
    · intro candidate member
      simp only [List.mem_cons] at member
      rcases member with rfl | rfl | member
      · exact le_trans (le_max_left candidate next) (bound (max candidate next) (by simp))
      · exact le_trans (le_max_right first candidate) (bound (max first candidate) (by simp))
      · exact bound candidate (by simp [member])

private theorem scoreFinish_spec {scores : List Int} (nonempty : scores ≠ []) :
    (∃ selected ∈ scores, scoreFinish scores = selected) ∧
    (∀ candidate ∈ scores, candidate ≤ scoreFinish scores) := by
  cases scores with
  | nil => exact False.elim (nonempty rfl)
  | cons first rest => exact scoreFold first rest

private def scoreStep (moves : List Nat) (values : Array Int) (heap : Nat) : Int :=
  scoreFinish ((legalMoves moves heap).map
    (fun (step : Nat) => (step : Int) - ((values[heap-step]?).getD 0)))

/-- The zero-sum score computed by filling the score table in increasing heap order. -/
def scoreAt (moves : List Nat) (heap : Nat) : Int := value (scoreStep moves) 0 heap

private theorem mem_legal {moves heap step} (positive : ∀ other ∈ moves, 0 < other) :
    step ∈ legalMoves moves heap ↔ Legal (fun other => other ∈ moves) heap step := by
  unfold legalMoves Legal
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun member => ⟨member.1, member.2.2⟩,
    fun member => ⟨member.1, positive step member.1, member.2⟩⟩

private def payoffPreferred (best candidate : Nat × Nat) : Prop :=
  candidate.1 ≤ best.1 ∧ (candidate.1 = best.1 → best.2 ≤ candidate.2)

private theorem payoffPreferred_trans {best middle candidate : Nat × Nat}
    (first : payoffPreferred best middle) (second : payoffPreferred middle candidate) :
    payoffPreferred best candidate := by
  unfold payoffPreferred at *
  omega

private def payoffChoose (first next : Nat × Nat) : Nat × Nat :=
  if next.1 ≤ first.1 ∧ (next.1 = first.1 → first.2 ≤ next.2) then first else next

private theorem payoffChoose_spec (first next : Nat × Nat) :
    (payoffChoose first next = first ∨ payoffChoose first next = next) ∧
    payoffPreferred (payoffChoose first next) first ∧
    payoffPreferred (payoffChoose first next) next := by
  unfold payoffChoose
  split
  · refine ⟨Or.inl rfl, ?_, ?_⟩ <;> unfold payoffPreferred <;> omega
  · refine ⟨Or.inr rfl, ?_, ?_⟩ <;> unfold payoffPreferred <;> omega

private def payoffFinish : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | first :: rest => rest.foldl payoffChoose first

private theorem payoffFold (first : Nat × Nat) (rest : List (Nat × Nat)) :
    (∃ selected ∈ first :: rest, rest.foldl payoffChoose first = selected) ∧
    (∀ candidate ∈ first :: rest,
      payoffPreferred (rest.foldl payoffChoose first) candidate) := by
  induction rest generalizing first with
  | nil => simp [payoffPreferred]
  | cons next rest inductionHypothesis =>
    obtain ⟨⟨selected, member, equation⟩, bound⟩ :=
      inductionHypothesis (payoffChoose first next)
    obtain ⟨choice, firstPreferred, nextPreferred⟩ := payoffChoose_spec first next
    constructor
    · refine ⟨selected, ?_, equation⟩
      simp only [List.mem_cons] at member ⊢
      rcases member with same | member
      · rcases choice with choice | choice <;> simp_all
      · exact Or.inr (Or.inr member)
    · intro candidate member
      simp only [List.mem_cons] at member
      rcases member with rfl | rfl | member
      · exact payoffPreferred_trans
          (bound (payoffChoose candidate next) (by simp)) firstPreferred
      · exact payoffPreferred_trans
          (bound (payoffChoose first candidate) (by simp)) nextPreferred
      · exact bound candidate (by simp [member])

private theorem payoffFinish_spec {payoffs : List (Nat × Nat)} (nonempty : payoffs ≠ []) :
    (∃ selected ∈ payoffs, payoffFinish payoffs = selected) ∧
    (∀ candidate ∈ payoffs, payoffPreferred (payoffFinish payoffs) candidate) := by
  cases payoffs with
  | nil => exact False.elim (nonempty rfl)
  | cons first rest => exact payoffFold first rest

private def payoffStep (moves : List Nat) (values : Array (Nat × Nat))
    (heap : Nat) : Nat × Nat :=
  payoffFinish ((legalMoves moves heap).map (fun step =>
    let child := (values[heap-step]?).getD (0, 0)
    (step + child.2, child.1)))

private def payoffAt (moves : List Nat) (heap : Nat) : Nat × Nat :=
  value (payoffStep moves) (0, 0) heap

/-- The mover's payoff under antagonistic play. -/
def firstAt (moves : List Nat) (heap : Nat) : Nat := (payoffAt moves heap).1

/-- The opponent's payoff under antagonistic play. -/
def secondAt (moves : List Nat) (heap : Nat) : Nat := (payoffAt moves heap).2

private theorem payoffAt_step (moves : List Nat) (heap : Nat) :
    (firstAt moves heap, secondAt moves heap) =
      payoffFinish ((legalMoves moves heap).map (fun step =>
        (step + secondAt moves (heap-step), firstAt moves (heap-step)))) := by
  change value (payoffStep moves) (0, 0) heap = _
  rw [value_step]
  unfold payoffStep
  apply congrArg payoffFinish
  apply List.map_congr_left
  intro step member
  have range := of_decide_eq_true (List.mem_filter.mp member).2
  change (step + (((table (payoffStep moves) heap)[heap-step]?).getD (0, 0)).2,
    (((table (payoffStep moves) heap)[heap-step]?).getD (0, 0)).1) =
    (step + (value (payoffStep moves) (0, 0) (heap-step)).2,
      (value (payoffStep moves) (0, 0) (heap-step)).1)
  rw [table_prefix (payoffStep moves) (0, 0) heap (heap-step) (by omega)]

/-- For positive moves, the payoff table satisfies the antagonistic payoff recurrence. -/
theorem actual_avA (moves : List Nat) (positive : ∀ step ∈ moves, 0 < step) :
    AvA (fun step => step ∈ moves) (firstAt moves) (secondAt moves) := by
  have choices (heap : Nat) (available : ∃ step, Legal (fun step => step ∈ moves) heap step) :
      (∃ step, Legal (fun step => step ∈ moves) heap step ∧
        (firstAt moves heap, secondAt moves heap) =
          (step + secondAt moves (heap-step), firstAt moves (heap-step))) ∧
      (∀ step, Legal (fun step => step ∈ moves) heap step →
        payoffPreferred (firstAt moves heap, secondAt moves heap)
          (step + secondAt moves (heap-step), firstAt moves (heap-step))) := by
    let payoffs := (legalMoves moves heap).map (fun step =>
      (step + secondAt moves (heap-step), firstAt moves (heap-step)))
    have nonempty : payoffs ≠ [] := by
      obtain ⟨step, legal⟩ := available
      have member : (step + secondAt moves (heap-step), firstAt moves (heap-step)) ∈ payoffs :=
        List.mem_map.mpr ⟨step, (mem_legal positive).2 legal, rfl⟩
      intro empty
      simp only [empty, List.not_mem_nil] at member
    obtain ⟨⟨selected, member, equation⟩, bound⟩ := payoffFinish_spec nonempty
    constructor
    · obtain ⟨step, legal, rfl⟩ := List.mem_map.mp member
      exact ⟨step, (mem_legal positive).1 legal, (payoffAt_step moves heap).trans equation⟩
    · intro step legal
      have preferred := bound _ (List.mem_map.mpr ⟨step, (mem_legal positive).2 legal, rfl⟩)
      change payoffPreferred (payoffFinish ((legalMoves moves heap).map (fun step =>
        (step + secondAt moves (heap-step), firstAt moves (heap-step))))) _ at preferred
      rw [← payoffAt_step moves heap] at preferred
      exact preferred
  constructor
  · intro heap unavailable
    have empty : legalMoves moves heap = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro step member
      exact unavailable ⟨step, (mem_legal positive).1 member⟩
    have terminal : (firstAt moves heap, secondAt moves heap) = (0, 0) := by
      rw [payoffAt_step, empty]
      rfl
    exact ⟨congrArg Prod.fst terminal, congrArg Prod.snd terminal⟩
  · intro heap available
    obtain ⟨step, legal, equation⟩ := (choices heap available).1
    exact ⟨step, legal, congrArg Prod.fst equation, congrArg Prod.snd equation⟩
  · intro heap step legal
    exact (choices heap ⟨step, legal⟩).2 step legal

private theorem scoreAt_step (moves : List Nat) (heap : Nat) :
    scoreAt moves heap = scoreFinish ((legalMoves moves heap).map
      (fun (step : Nat) => (step : Int) - scoreAt moves (heap-step))) := by
  unfold scoreAt
  rw [value_step]
  unfold scoreStep
  apply congrArg scoreFinish
  apply List.map_congr_left
  intro step member
  have range := of_decide_eq_true (List.mem_filter.mp member).2
  change (step : Int) - ((table (scoreStep moves) heap)[heap-step]?).getD 0 =
    (step : Int) - value (scoreStep moves) 0 (heap-step)
  rw [table_prefix (scoreStep moves) 0 heap (heap-step) (by omega)]

/-- For positive moves, the score table satisfies the zero-sum recurrence. -/
theorem actual_score (moves : List Nat) (positive : ∀ step ∈ moves, 0 < step) :
    Score (fun step => step ∈ moves) (scoreAt moves) := by
  have choices (heap : Nat) (available : ∃ step, Legal (fun step => step ∈ moves) heap step) :
      (∃ step, Legal (fun step => step ∈ moves) heap step ∧
        scoreAt moves heap = (step : Int) - scoreAt moves (heap-step)) ∧
      (∀ step, Legal (fun step => step ∈ moves) heap step →
        (step : Int) - scoreAt moves (heap-step) ≤ scoreAt moves heap) := by
    let scores := (legalMoves moves heap).map (fun (step : Nat) => (step : Int) - scoreAt moves (heap-step))
    have nonempty : scores ≠ [] := by
      obtain ⟨step, legal⟩ := available
      have member : (step : Int) - scoreAt moves (heap-step) ∈ scores :=
        List.mem_map.mpr ⟨step, (mem_legal positive).2 legal, rfl⟩
      intro empty
      simp only [empty, List.not_mem_nil] at member
    obtain ⟨⟨selected, member, equation⟩, bound⟩ := scoreFinish_spec nonempty
    constructor
    · obtain ⟨step, legal, rfl⟩ := List.mem_map.mp member
      exact ⟨step, (mem_legal positive).1 legal, (scoreAt_step moves heap).trans equation⟩
    · intro step legal
      calc
        (step : Int) - scoreAt moves (heap-step) ≤ scoreFinish scores :=
          bound _ (List.mem_map.mpr ⟨step, (mem_legal positive).2 legal, rfl⟩)
        _ = scoreAt moves heap := (scoreAt_step moves heap).symm
  constructor
  · intro heap unavailable
    rw [scoreAt_step]
    have empty : legalMoves moves heap = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro step member
      exact unavailable ⟨step, (mem_legal positive).1 member⟩
    rw [empty]
    rfl
  · intro heap available
    exact (choices heap available).1
  · intro heap step legal
    exact (choices heap ⟨step, legal⟩).2 step legal

end ShortMove
namespace ShortMove

private theorem three_move_zero_base {a b c : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b,c]) A B)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hba : b ≤ 2*a) (hca : c ≤ a+b) :
    ∀ n, n < c → B n = 0 := by
  have terminal_below (n : Nat) (below : n < a) : A n = 0 ∧ B n = 0 := by
    apply game.terminal
    rintro ⟨s, hs, le⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have below_b (n : Nat) (below : n < b) : B n = 0 := by
    by_cases available : ∃ s, Legal (fun s => s ∈ [a,b,c]) n s
    · obtain ⟨s, ⟨hs, le⟩, _, payoff⟩ := game.selected n available
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      have same : s = a := by rcases hs with rfl | rfl | rfl <;> omega
      subst s
      rw [payoff, (terminal_below (n-a) (by omega)).1]
    · exact (game.terminal n available).2
  intro n below
  by_cases small : n < b
  · exact below_b n small
  have legal_b : Legal (fun s => s ∈ [a,b,c]) n b := ⟨by simp, by omega⟩
  obtain ⟨s, ⟨hs, le⟩, first, second⟩ := game.selected n ⟨b, legal_b⟩
  have preferred := (game.preferred n b legal_b).1
  have child_b := terminal_below (n-b) (by omega)
  rw [child_b.2, Nat.add_zero] at preferred
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · have child_a := below_b (n-s) (by omega)
    rw [child_a, Nat.add_zero] at first
    omega
  · rw [second, child_b.1]
  · omega

/-- Score agreement when the middle move is at most twice the smallest and the largest
move is at most the sum of the two smaller moves. -/
theorem three_move_sum_bound_agreement {a b c : Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hba : b ≤ 2*a) (hca : c ≤ a+b) :
    ∀ h, scoreAt [a,b,c] h = Margin (firstAt [a,b,c]) (secondAt [a,b,c]) h := by
  have bounds (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s ∧ s ≤ c := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have positive (s : Nat) (hs : s ∈ [a,b,c]) := (bounds s hs).1
  exact base_zero_agreement (actual_avA _ positive) (actual_score _ positive)
    (by simp) bounds (three_move_zero_base (actual_avA _ positive) ha hab hbc hba hca)

end ShortMove

end D5.S3.Combinatorics.Games.SubtractionGameConjectureSixteen
