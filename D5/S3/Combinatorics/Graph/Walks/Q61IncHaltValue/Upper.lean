/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltValue/Upper
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltValue/Upper
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite-horizon upper bound for the increment-halt value and the first zero-loss return. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltLossCertificate
import D5.S3.Combinatorics.Graph.Walks.Q61FiniteIntermarkCap
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.OfMap

/-! Exact offline value for the literal increment–halt compiler, in the original
score units. The finite check for the short guarded returns is the hypothesis
`FiniteUpperCheck`. Both Alice's walks and Bob's minimization use the physical
edge sequences. -/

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

theorem quad_eval (a b : ℤ) :
    quadReal ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
  simp [quadReal, Zsqrtd.toReal, Zsqrtd.lift_apply_apply]

private theorem quad_eval_min (a b : Quad) :
    quadReal (min a b) = min (quadReal a) (quadReal b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (quadReal_mono h)]
  · rw [min_eq_right h, min_eq_right (quadReal_mono h)]

private theorem sqrt_bounds : (7 / 5 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  exact ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)⟩

private theorem d_bounds : 0 < d ∧ d < 1 / 3 := by
  unfold d
  constructor <;> linarith only [sqrt_bounds.1, sqrt_bounds.2]

/-- The three period rates on the nonnegative reward half-line. -/
def positiveRate (e : ℝ) : ℝ := max (e / 19) (max ((e - d) / 9) ((e - 5 / 3) / 2))

def value (e : ℝ) : ℝ := if 0 ≤ e then positiveRate e else 0

theorem rate_lines (e : ℝ) :
    e / 19 ≤ positiveRate e ∧ (e - d) / 9 ≤ positiveRate e ∧
      (e - 5 / 3) / 2 ≤ positiveRate e :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem value_of_nonpos {e : ℝ} (he : e ≤ 0) : value e = 0 := by
  rcases he.lt_or_eq with h | rfl
  · simp [value, h.not_ge]
  · have h : (0 - d) / 9 ≤ (0 : ℝ) := by linarith only [d_bounds.1]
    have h' : ((0 : ℝ) - 5 / 3) / 2 ≤ 0 := by norm_num
    rw [value, if_pos (show (0 : ℝ) ≤ 0 from le_rfl), positiveRate,
      zero_div, max_eq_left (max_le h h')]

def firstBreakpoint : ℝ := 19 * d / 10

def secondBreakpoint : ℝ := (73 - 20 * Real.sqrt 2) / 21

theorem secondBreakpoint_eq : secondBreakpoint = (15 - 2 * d) / 7 := by
  unfold secondBreakpoint d
  ring

theorem breakpoint_order :
    0 < firstBreakpoint ∧ firstBreakpoint < 5 / 3 ∧ 5 / 3 < secondBreakpoint := by
  rw [secondBreakpoint_eq]
  unfold firstBreakpoint
  exact ⟨by linarith only [d_bounds.1], by linarith only [d_bounds.2],
    by linarith only [d_bounds.2]⟩

/-- The three affine pieces and both of their exact crossing points. -/
theorem value_piecewise (e : ℝ) :
    value e = if e ≤ 0 then 0 else if e ≤ firstBreakpoint then e / 19
      else if e ≤ secondBreakpoint then (e - d) / 9 else (e - 5 / 3) / 2 := by
  by_cases h0 : e ≤ 0
  · rw [value_of_nonpos h0, if_pos h0]
  rw [value, if_pos (le_of_lt (lt_of_not_ge h0)), if_neg h0, positiveRate]
  have hfirst : firstBreakpoint = 19 * d / 10 := rfl
  have hsecond := secondBreakpoint_eq
  by_cases h1 : e ≤ firstBreakpoint
  · have hlow : (e - d) / 9 ≤ e / 19 := by linarith only [h1, hfirst]
    have hshort : (e - 5 / 3) / 2 ≤ e / 19 := by
      linarith only [h1, breakpoint_order.2.1, show 0 ≤ e from le_of_lt (lt_of_not_ge h0)]
    rw [if_pos h1, max_eq_left (max_le hlow hshort)]
  · rw [if_neg h1]
    have hmid : e / 19 ≤ (e - d) / 9 := by linarith only [lt_of_not_ge h1, hfirst]
    by_cases h2 : e ≤ secondBreakpoint
    · have hshort : (e - 5 / 3) / 2 ≤ (e - d) / 9 := by linarith only [h2, hsecond]
      rw [if_pos h2, max_eq_left hshort, max_eq_right hmid]
    · have hright : (e - d) / 9 ≤ (e - 5 / 3) / 2 := by
        linarith only [lt_of_not_ge h2, hsecond]
      rw [if_neg h2, max_eq_right hright, max_eq_right (hmid.trans hright)]

theorem scores_append (M : Edge → Payoff) (x : Score) (a b : List Edge) :
    endpointScores M x (a ++ b) = endpointScores M (endpointScores M x a) b := by
  simp only [endpointScores, List.foldl_append]

private theorem mean_shift (x : Score) (c : ℝ) :
    meanScore (fun j => x j + c) = meanScore x + c := by
  unfold meanScore
  ring

private theorem mean_const (c : ℝ) : meanScore (fun _ => c) = c := by
  unfold meanScore
  ring

private theorem diagonal_bound (f : Edge) :
    assignmentCost (matrix f) (Equiv.refl _) ≤ 0 := by
  cases f with
  | connector s t =>
    norm_num [assignmentCost, Fin.sum_univ_three, matrix, scaledMatrix, eval, tripleMatrix]
  | guarded op i =>
    cases h : (branches op).get i with
    | mk x y =>
      simp [assignmentCost, Fin.sum_univ_three, matrix, scaledMatrix, eval, tripleMatrix, h]
      <;> linarith

private theorem raw_step_mean (f : Edge) (x : Score) :
    meanScore (endpointUpdate (matrix f) x) ≤ meanScore x :=
  sub_nonneg.mp (returnLoss_nonneg (diagonal_bound f) x)

private theorem rewarded_mean (e : ℝ) (x : Score) (word : List Edge) :
    meanScore (endpointScores (A e) x word) ≤
      meanScore x + (markCount marked word : ℝ) * e :=
  rewarded_word_mean_le raw_step_mean x word

private theorem raw_mean (x : Score) (word : List Edge) :
    meanScore (endpointScores matrix x word) ≤ meanScore x := by
  induction word using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton a f ih =>
    rw [endpointScores_snoc]
    exact (raw_step_mean f _).trans ih

private theorem payoff_le_mean (e : ℝ) (word : List Edge) :
    matrixMinimum (A e) word ≤ meanScore (endpointScores (A e) (fun _ => 0) word) := by
  rw [matrixMinimum_eq_inf]
  let x := endpointScores (A e) (fun _ => 0) word
  have h (j : Fin 3) := Finset.inf'_le x (Finset.mem_univ j)
  change Finset.univ.inf' Finset.univ_nonempty x ≤ meanScore x
  unfold meanScore
  linarith only [h 0, h 1, h 2]

private theorem connector_entry (s t : Phase) (i j : Fin 3) :
    matrix (.connector s t) i j = -1 := by
  norm_num [matrix, scaledMatrix, eval, tripleMatrix]

private def least (x : Score) : ℝ := Finset.univ.inf' Finset.univ_nonempty x

private theorem least_le (x : Score) (j : Fin 3) : least x ≤ x j :=
  Finset.inf'_le x (Finset.mem_univ j)

theorem least_const (c : ℝ) : least (fun _ => c) = c := by
  apply le_antisymm (least_le _ 0)
  exact Finset.le_inf' Finset.univ_nonempty _ fun _ _ => le_rfl

theorem connector_update (s t : Phase) (x : Score) :
    endpointUpdate (matrix (.connector s t)) x = fun _ => least x - 1 := by
  funext j
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3)) x
  change least x = x i at hi
  apply le_antisymm
  · rw [hi, sub_eq_add_neg]
    simpa only [connector_entry] using endpointUpdate_le (matrix (.connector s t)) x i j
  · unfold endpointUpdate
    apply Finset.le_inf' Finset.univ_nonempty _
    intro k _
    rw [connector_entry, sub_eq_add_neg]
    exact add_le_add_left (least_le x k) _

private theorem connector_mean (s t : Phase) (x : Score) :
    meanScore (endpointUpdate (matrix (.connector s t)) x) ≤ meanScore x - 1 := by
  rw [connector_update, mean_const]
  unfold meanScore
  linarith only [least_le x 0, least_le x 1, least_le x 2]

private theorem zero_column_gap (op : Operation) (i : Fin (branches op).length)
    (hs : (instruction op).source ≠ .p) :
    matrix (.guarded op i) 1 0 + 2 ≤ matrix (.guarded op i) 0 0 := by
  have hlo : (2 : Quad) ≤ ((branches op).get i).1.lower := by
    cases op <;> first | exact (hs rfl).elim | (revert i; decide +kernel)
  have h := quadReal_mono hlo
  have hreal : (2 : ℝ) ≤ quadReal ((branches op)[i.val]).1.lower := by
    simpa using h
  simp [matrix, scaledMatrix, eval, tripleMatrix] <;> linarith only [hreal]

/-- The first guarded edge after landing outside P loses at least another
two thirds from the connector's scalar output. The edge may be the mark. -/
private theorem outside_scalar_mean (op : Operation) (i : Fin (branches op).length)
    (hs : (instruction op).source ≠ .p) (c : ℝ) :
    meanScore (endpointUpdate (matrix (.guarded op i)) (fun _ => c)) ≤ c - 2 / 3 := by
  let M := matrix (.guarded op i)
  let x : Score := fun _ => c
  have hdiag := diagonal_bound (.guarded op i)
  change assignmentCost M (Equiv.refl _) ≤ 0 at hdiag
  simp only [assignmentCost, Fin.sum_univ_three, Equiv.refl_apply] at hdiag
  have hgap := zero_column_gap op i hs
  change M 1 0 + 2 ≤ M 0 0 at hgap
  have h0 : endpointUpdate M x 0 ≤ c + M 1 0 := endpointUpdate_le M x 1 0
  have h1 : endpointUpdate M x 1 ≤ c + M 1 1 := endpointUpdate_le M x 1 1
  have h2 : endpointUpdate M x 2 ≤ c + M 2 2 := endpointUpdate_le M x 2 2
  change meanScore (endpointUpdate M x) ≤ c - 2 / 3
  unfold meanScore
  linarith only [hdiag, hgap, h0, h1, h2]

private theorem mark_target {f : Edge} (hf : marked f = true) : graph.target f = .p := by
  cases f with
  | connector s t => contradiction
  | guarded op i => cases op <;> first | rfl | contradiction

private theorem close_row_data :
    ∀ (i : Fin (branches .close).length) (r : Fin 3),
      let M := tripleMatrix (.guarded .close i)
      M r 0 = min (M r 1) (M r 2) ∧
        M r 1 ≤ M r 2 + 6 ∧ M r 2 ≤ M r 1 + 6 := by decide +kernel

private theorem close_columns (i : Fin (branches .close).length) :
    MarkedColumns (matrix (.guarded .close i)) := by
  intro r
  let M := tripleMatrix (.guarded .close i)
  change (1 / 3 : ℝ) * quadReal (M r 0) =
    min ((1 / 3 : ℝ) * quadReal (M r 1)) ((1 / 3 : ℝ) * quadReal (M r 2))
  have hrow : M r 0 = min (M r 1) (M r 2) := (close_row_data i r).1
  rw [hrow, quad_eval_min]
  rcases le_total (quadReal (M r 1)) (quadReal (M r 2)) with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h (by norm_num))]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h (by norm_num))]

private theorem output_compare (M : Payoff) (x : Score) (j k : Fin 3) (c : ℝ)
    (h : ∀ i, M i j ≤ M i k + c) :
    endpointUpdate M x j ≤ endpointUpdate M x k + c := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3))
    (fun i => x i + M i k)
  change endpointUpdate M x k = x i + M i k at hi
  linarith only [hi, endpointUpdate_le M x i j, h i]

private def MarkInput (x : Score) : Prop :=
  ∃ v y, y ∈ Set.Icc (-2 : ℝ) 2 ∧ x = incomingScore v y

/-- Every literal mark gives the two-coordinate input of the short-loss checker. -/
private theorem after_mark (e : ℝ) (x : Score) (pre : List Edge) {f : Edge}
    (hf : marked f = true) : MarkInput (endpointScores (A e) x (pre ++ [f])) := by
  cases f with
  | connector s t => contradiction
  | guarded op i =>
    cases op <;> try contradiction
    rw [endpointScores_snoc]
    let M := matrix (.guarded .close i)
    let z := endpointScores (A e) x pre
    let R := A e (.guarded .close i)
    have hr (r c : Fin 3) : R r c = M r c + e := rfl
    have hp : MarkedColumns R := (close_columns i).add_reward e
    have h₁₂ (r : Fin 3) : R r 1 ≤ R r 2 + 2 := by
      have h := quadReal_mono (close_row_data i r).2.1
      rw [map_add, map_ofNat] at h
      rw [hr, hr]
      change (1 / 3 : ℝ) * _ + e ≤ (1 / 3 : ℝ) * _ + e + 2
      linarith only [h]
    have h₂₁ (r : Fin 3) : R r 2 ≤ R r 1 + 2 := by
      have h := quadReal_mono (close_row_data i r).2.2
      rw [map_add, map_ofNat] at h
      rw [hr, hr]
      change (1 / 3 : ℝ) * _ + e ≤ (1 / 3 : ℝ) * _ + e + 2
      linarith only [h]
    let u := endpointUpdate R z
    refine ⟨u 2, u 1 - u 2, ⟨?_, ?_⟩, ?_⟩
    · change -2 ≤ u 1 - u 2
      linarith only [show u 2 ≤ u 1 + 2 from output_compare R z 2 1 2 h₂₁]
    · change u 1 - u 2 ≤ 2
      linarith only [show u 1 ≤ u 2 + 2 from output_compare R z 1 2 2 h₁₂]
    · change u = incomingScore (u 2) (u 1 - u 2)
      have heq : u 2 + (u 1 - u 2) = u 1 := by ring
      funext j
      fin_cases j <;> simp [incomingScore, embed, heq, show u 0 = min (u 1) (u 2)
        from hp.score_zero z]

private def Guarded : Edge → Prop
  | .guarded _ _ => True
  | .connector _ _ => False

private theorem unmarked_snoc {a : List Edge} {f : Edge}
    (ha : Unmarked marked a) (hf : marked f = false) : Unmarked marked (a ++ [f]) := by
  unfold Unmarked markCount at *
  simp [List.countP_append, ha, hf]

private theorem mark_count_snoc {a : List Edge} {f : Edge}
    (ha : Unmarked marked a) (hf : marked f = true) : markCount marked (a ++ [f]) = 1 := by
  unfold Unmarked markCount at *
  simp [List.countP_append, ha, hf]

private theorem unmarked_guarded {a : List Edge} (ha : Unmarked marked a)
    (hg : ∀ f ∈ a, Guarded f) : ∀ f ∈ a, UnmarkedGuarded f := by
  intro f hf
  have hcount : a.countP marked = 0 := ha
  have h := List.countP_eq_zero.mp hcount f hf
  have hg' := hg f hf
  cases f with
  | connector s t => exact hg'
  | guarded op i =>
    intro he
    subst op
    simp [marked] at h

/-- A guarded prefix has no connector, or admits a split immediately after
its last connector. The suffix carries its actual starting phase. -/
private theorem split_connector {s t : Phase} (w : graph.Walk s t) :
    (∀ f ∈ w.edges, Guarded f) ∨
      ∃ (a : List Edge) (origin landing : Phase) (rest : graph.Walk landing t),
        w.edges = (a ++ [.connector origin landing]) ++ rest.edges ∧
          (∀ f ∈ rest.edges, Guarded f) := by
  induction w with
  | nil => exact Or.inl (by simp [EdgeGraph.Walk.edges])
  | concat pre f hs ih =>
    cases f with
    | connector u v =>
      exact Or.inr ⟨pre.edges, u, v, .nil, by simp [EdgeGraph.Walk.edges],
        by simp [EdgeGraph.Walk.edges]⟩
    | guarded op i =>
      rcases ih with hall | ⟨a, u, v, rest, heq, hg⟩
      · exact Or.inl (by
          intro f hf
          simp only [EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton] at hf
          rcases hf with hp | rfl
          · exact hall f hp
          · trivial)
      · refine Or.inr ⟨a, u, v, rest.concat (.guarded op i) hs, ?_, ?_⟩
        · simp only [EdgeGraph.Walk.edges_concat, heq, List.append_assoc]
        · intro f hf
          simp only [EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton] at hf
          rcases hf with hp | rfl
          · exact hg f hp
          · trivial

private theorem end_eq_of_zero_length {s t : Phase} (w : graph.Walk s t)
    (hw : w.length = 0) : t = s := by
  cases w with
  | nil => rfl
  | concat pre f hf => simp at hw

private theorem guarded_start_loss {s t : Phase} (w : graph.Walk s t)
    (hs : s ≠ .p) (hg : ∀ f ∈ w.edges, Guarded f) (hn : 0 < w.length) (c : ℝ) :
    meanScore (endpointScores matrix (fun _ => c) w.edges) ≤ c - 2 / 3 := by
  induction w with
  | nil => simp at hn
  | concat pre f hf ih =>
    rw [EdgeGraph.Walk.edges_concat, endpointScores_snoc]
    by_cases hp : 0 < pre.length
    · exact (raw_step_mean f _).trans (ih (fun g hg' => hg g (by simp [hg'])) hp)
    · have he := end_eq_of_zero_length pre (Nat.eq_zero_of_not_pos hp)
      have he' : pre.edges = [] := List.length_eq_zero_iff.mp
        (pre.edges_length.trans (Nat.eq_zero_of_not_pos hp))
      have hguard := hg f (by simp)
      cases f with
      | connector u v => exact False.elim hguard
      | guarded op i =>
        have hsource : (instruction op).source ≠ .p := fun h => hs ((hf.trans he).symm.trans h)
        rw [he']
        exact outside_scalar_mean op i hsource c

private theorem guarded_return_of_prefix {t : Phase} (pre : graph.Walk .p t)
    (hu : Unmarked marked pre.edges) (hg : ∀ f ∈ pre.edges, Guarded f)
    {f : Edge} (hs : graph.source f = t) (hm : marked f = true) :
    ShortReturn (pre.concat f hs).length (pre.concat f hs).edges := by
  cases f with
  | connector u v => contradiction
  | guarded op i =>
    cases op <;> try contradiction
    have ht : t = .cleanup := hs.symm
    subst t
    exact ShortReturn.ofWalk pre (unmarked_guarded hu hg) i

private theorem target_ramp (n : ℕ) (h9 : 9 ≤ n) (h18 : n ≤ 18) :
    quadReal (target n) ≤ -9 * (19 - (n : ℝ)) * d / 10 := by
  have hq : (10 : Quad) * target n ≤
      (-3 : Quad) * ((19 : Quad) - (n : Quad)) * (⟨-14, 10⟩ : Quad) := by
    interval_cases n <;> decide +kernel
  have h := quadReal_mono hq
  simp only [map_mul, map_neg, map_sub, map_ofNat, map_natCast, quad_eval] at h
  unfold d
  push_cast at h
  nlinarith only [h]

private theorem ramp_rate {e n : ℝ} (h9 : 9 ≤ n) (h19 : n ≤ 19) :
    e - (19 - n) * d / 10 ≤ n * positiveRate e := by
  by_cases he : e ≤ 19 * d / 10
  · have h := mul_nonneg (sub_nonneg.mpr h19)
      (show 0 ≤ d / 10 - e / 19 by linarith only [he])
    calc
      e - (19 - n) * d / 10 ≤ n * (e / 19) := by nlinarith only [h]
      _ ≤ n * positiveRate e := mul_le_mul_of_nonneg_left (rate_lines e).1 (by linarith)
  · have h := mul_nonneg (sub_nonneg.mpr h9)
      (show 0 ≤ e / 9 - 19 * d / 90 by linarith only [lt_of_not_ge he])
    calc
      e - (19 - n) * d / 10 ≤ n * ((e - d) / 9) := by nlinarith only [h]
      _ ≤ n * positiveRate e := mul_le_mul_of_nonneg_left (rate_lines e).2.1 (by linarith)

private theorem connector_piece (e : ℝ) (he : 0 ≤ e) (x : Score)
    {t : Phase} (pre : graph.Walk .p t) (hu : Unmarked marked pre.edges)
    {f : Edge} (hs : graph.source f = t) (hm : marked f = true)
    (a : List Edge) (origin landing : Phase) (rest : graph.Walk landing t)
    (h : pre.edges = (a ++ [.connector origin landing]) ++ rest.edges)
    (hg : ∀ g ∈ rest.edges, Guarded g) :
    meanScore (endpointScores (A e) x (pre.concat f hs).edges) ≤
      meanScore x + ((pre.concat f hs).length : ℝ) * positiveRate e := by
  let rest' := rest.concat f hs
  let y := endpointScores matrix x a
  have hn : 0 ≤ positiveRate e := (div_nonneg he (by norm_num)).trans (rate_lines e).1
  have hcount : markCount marked (pre.concat f hs).edges = 1 := mark_count_snoc hu hm
  have hguard : ∀ g ∈ rest'.edges, Guarded g := by
    intro g hg'
    simp only [rest', EdgeGraph.Walk.edges_concat, List.mem_append, List.mem_singleton] at hg'
    rcases hg' with hrest | heq
    · exact hg g hrest
    · rw [heq]
      cases f <;> first | trivial | contradiction
  have hlen : (pre.concat f hs).length = a.length + 1 + rest'.length := by
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_singleton, EdgeGraph.Walk.edges_length] at hl
    simp only [rest', EdgeGraph.Walk.length_concat]
    omega
  have hstep : meanScore (endpointUpdate (matrix (.connector origin landing)) y) ≤ meanScore x - 1 :=
    (connector_mean origin landing y).trans (sub_le_sub_right (raw_mean x a) 1)
  have hscore : endpointScores matrix x (pre.concat f hs).edges =
      endpointScores matrix (endpointUpdate (matrix (.connector origin landing)) y) rest'.edges := by
    change endpointScores matrix x (pre.edges ++ [f]) =
      endpointScores matrix (endpointUpdate (matrix (.connector origin landing))
        (endpointScores matrix x a)) (rest.edges ++ [f])
    simp only [h, endpointScores_snoc, scores_append]
  rw [endpointScores_reward, mean_shift, hcount, Nat.cast_one, one_mul, hscore]
  by_cases hl : landing = .p
  · subst landing
    have hu' : Unmarked marked rest.edges := by
      unfold Unmarked markCount at hu ⊢
      rw [h, List.countP_append] at hu
      omega
    have h9 := (guarded_return_of_prefix rest hu' hg hs hm).length_ge_nine
    have h10 : 10 ≤ (pre.concat f hs).length := by
      change 9 ≤ rest'.length at h9
      omega
    have hN : (9 : ℝ) ≤ ((pre.concat f hs).length : ℝ) := by
      have h9' : 9 ≤ (pre.concat f hs).length := by omega
      exact_mod_cast h9'
    have hr := raw_mean (endpointUpdate (matrix (.connector origin .p)) y) rest'.edges
    have hline : e - d ≤ 9 * positiveRate e := by linarith only [(rate_lines e).2.1]
    linarith only [hstep, hr, d_bounds.2, hline, mul_le_mul_of_nonneg_right hN hn]
  · have hr := guarded_start_loss rest' hl hguard (by simp [rest']) (least y - 1)
    rw [connector_update] at hstep ⊢
    rw [mean_const] at hstep
    have hN : (2 : ℝ) ≤ ((pre.concat f hs).length : ℝ) := by
      exact_mod_cast (show 2 ≤ (pre.concat f hs).length by
        have hp : 0 < rest'.length := by simp [rest']
        omega)
    have hline : e - 5 / 3 ≤ 2 * positiveRate e := by linarith only [(rate_lines e).2.2]
    linarith only [hstep, hr, hline, mul_le_mul_of_nonneg_right hN hn]

/-- A complete intermark piece starts at P in a score produced by a mark. -/
private theorem intermark_mean (certificate : FiniteUpperCheck) (e : ℝ) (he : 0 ≤ e)
    {x : Score} (hx : MarkInput x) {t : Phase} (pre : graph.Walk .p t)
    (hu : Unmarked marked pre.edges) {f : Edge} (hs : graph.source f = t)
    (hm : marked f = true) :
    meanScore (endpointScores (A e) x (pre.concat f hs).edges) ≤
      meanScore x + ((pre.concat f hs).length : ℝ) * positiveRate e := by
  rcases split_connector pre with hg | ⟨a, origin, landing, rest, h, hg⟩
  · let w := pre.concat f hs
    have hret : ShortReturn w.length w.edges := guarded_return_of_prefix pre hu hg hs hm
    have h9 := hret.length_ge_nine
    have hc : markCount marked w.edges = 1 := mark_count_snoc hu hm
    change meanScore (endpointScores (A e) x w.edges) ≤
      meanScore x + (w.length : ℝ) * positiveRate e
    by_cases h18 : w.length ≤ 18
    · obtain ⟨v, y, hy, rfl⟩ := hx
      have hf := (shortReturn_table certificate w.length h9 h18).1 _ v y hret hy
      unfold physicalGain at hf
      have ht := target_ramp w.length h9 h18
      have hr := ramp_rate (e := e) (n := (w.length : ℝ))
        (by exact_mod_cast h9) (by exact_mod_cast (show w.length ≤ 19 by omega))
      rw [endpointScores_reward, mean_shift, hc, Nat.cast_one, one_mul]
      nlinarith only [hf, ht, hr]
    · have hN : (19 : ℝ) ≤ (w.length : ℝ) := by
        exact_mod_cast (show 19 ≤ w.length by omega)
      have hn : 0 ≤ positiveRate e := (div_nonneg he (by norm_num)).trans (rate_lines e).1
      have hline : e ≤ 19 * positiveRate e := by linarith only [(rate_lines e).1]
      rw [endpointScores_reward, mean_shift, hc, Nat.cast_one, one_mul]
      linarith only [raw_mean x w.edges, hline, mul_le_mul_of_nonneg_right hN hn]
  · exact connector_piece e he x pre hu hs hm a origin landing rest h hg

/-- Before length 19, every physical single-mark return from zero spends
strictly positive unrewarded mean. -/
private theorem short_single_mark_loss (certificate : FiniteUpperCheck) {t : Phase}
    (w : graph.Walk .p t) (hm : FinalMark marked w.edges) (hn : w.length < 19) :
    meanScore (endpointScores matrix (fun _ => 0) w.edges) < 0 := by
  obtain ⟨a, g, hword, hu, hg⟩ := hm
  cases w with
  | nil => simp [EdgeGraph.Walk.edges] at hword
  | concat pre f hf =>
    have hsplit : pre.edges ++ [f] = a ++ [g] := hword
    have hlen := congrArg List.length hsplit
    simp only [List.length_append, List.length_singleton] at hlen
    obtain ⟨hpre, hlast⟩ := List.append_inj hsplit (Nat.add_right_cancel hlen)
    have hfg : f = g := (List.cons.inj hlast).1
    have hm : marked f = true := hfg.symm ▸ hg
    have hu' : Unmarked marked pre.edges := hpre.symm ▸ hu
    rcases split_connector pre with hall | ⟨b, origin, landing, rest, hrest, _⟩
    · let z := pre.concat f hf
      change z.length < 19 at hn
      change meanScore (endpointScores matrix (fun _ => 0) z.edges) < 0
      have hret := guarded_return_of_prefix pre hu' hall hf hm
      have hn9 := hret.length_ge_nine
      have hn18 : z.length ≤ 18 := by omega
      have hraw := (shortReturn_table certificate z.length hn9 hn18).1 z.edges 0 0 hret
        (by constructor <;> norm_num)
      have hzero : incomingScore 0 0 = fun _ => (0 : ℝ) := by
        funext j
        fin_cases j <;> simp [incomingScore, embed]
      unfold physicalGain at hraw
      rw [hzero, mean_const] at hraw
      have ht := target_ramp z.length hn9 hn18
      have hs : 0 < (19 : ℝ) - (z.length : ℝ) :=
        sub_pos.mpr (by exact_mod_cast hn)
      nlinarith only [hraw, ht, mul_pos hs d_bounds.1]
    · let y := endpointScores matrix (fun _ => 0) b
      let u := endpointUpdate (matrix (.connector origin landing)) y
      have hb := raw_mean (fun _ => 0) b
      rw [mean_const] at hb
      have hc : meanScore u ≤ meanScore y - 1 := connector_mean origin landing y
      have hr := raw_mean u (rest.edges ++ [f])
      change meanScore (endpointScores matrix (fun _ => 0) (pre.edges ++ [f])) < 0
      simp only [hrest, endpointScores_snoc, scores_append]
      rw [← endpointScores_snoc matrix u rest.edges f]
      change meanScore y ≤ 0 at hb
      linarith only [hb, hc, hr]

/-- Length 19 is attained by the original zero-to-zero period and is
minimal for a P-to-P return with a single final mark. -/
theorem shortest_zero_loss_return (certificate : FiniteUpperCheck) :
    (∃ w : graph.Walk .p .p, w.length = 19 ∧ FinalMark marked w.edges ∧
      endpointScores matrix (fun _ => 0) w.edges = fun _ => (0 : ℝ)) ∧
    ∀ w : graph.Walk .p .p, FinalMark marked w.edges →
      0 ≤ meanScore (endpointScores matrix (fun _ => 0) w.edges) → 19 ≤ w.length := by
  constructor
  · have hl : (periodWalk .nineteen).length = 19 := by
      rw [← (periodWalk .nineteen).edges_length]
      exact periodWord_length .nineteen
    refine ⟨periodWalk .nineteen, hl, ?_, period_zero .nineteen⟩
    change FinalMark marked (periodWord .nineteen)
    have hlast : (periodWord .nineteen).getLast?.map marked = some true := by decide +kernel
    cases h : (periodWord .nineteen).getLast? with
    | none => simp [h] at hlast
    | some f =>
      have hf : marked f = true := by simpa [h] using hlast
      obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp h
      have hcount := periodWord_marks .nineteen
      rw [hpre, markCount, List.countP_append] at hcount
      have hfCount : [f].countP marked = 1 := by simp [hf]
      refine ⟨pre, f, hpre, ?_, hf⟩
      change pre.countP marked = 0
      omega
  · intro w hw hmean
    by_contra! h
    exact (not_lt_of_ge hmean) (short_single_mark_loss certificate w hw h)

private structure MarkedPrefix (e : ℝ) {s t : Phase} (w : graph.Walk s t) where
  prefixEdges : List Edge
  tail : graph.Walk .p t
  split : w.edges = prefixEdges ++ tail.edges
  tail_unmarked : Unmarked marked tail.edges
  shape : MarkInput (endpointScores (A e) (fun _ => 0) prefixEdges)
  bound : meanScore (endpointScores (A e) (fun _ => 0) prefixEdges) ≤
    e + (prefixEdges.length : ℝ) * positiveRate e

private theorem walk_marked_prefix (certificate : FiniteUpperCheck) (e : ℝ) (he : 0 ≤ e)
    {s t : Phase} (w : graph.Walk s t) :
    Unmarked marked w.edges ∨ Nonempty (MarkedPrefix e w) := by
  have hn : 0 ≤ positiveRate e := (div_nonneg he (by norm_num)).trans (rate_lines e).1
  induction w with
  | nil => exact Or.inl rfl
  | concat pre f hf ih =>
    by_cases hm : marked f = true
    · let tail : graph.Walk .p (graph.target f) :=
        (EdgeGraph.Walk.nil : graph.Walk .p .p).castFinish (mark_target hm).symm
      have htail : tail.edges = [] := by simp [tail, EdgeGraph.Walk.edges]
      rcases ih with hu | hp
      · have hscore := rewarded_mean e (fun _ => 0) (pre.edges ++ [f])
        rw [mark_count_snoc hu hm, mean_const, Nat.cast_one, one_mul, zero_add] at hscore
        refine Or.inr ⟨⟨pre.edges ++ [f], tail, by simp [htail], ?_,
          after_mark e _ _ hm, ?_⟩⟩
        · rw [htail]
          rfl
        · exact hscore.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hn))
      · obtain ⟨p⟩ := hp
        let block := p.tail.concat f hf
        have hb := intermark_mean certificate e he p.shape p.tail p.tail_unmarked hf hm
        refine Or.inr ⟨⟨p.prefixEdges ++ block.edges, tail, ?_, ?_, ?_, ?_⟩⟩
        · simp only [EdgeGraph.Walk.edges_concat, p.split, htail, List.append_nil,
            block, List.append_assoc]
        · rw [htail]
          rfl
        · simpa only [block, EdgeGraph.Walk.edges_concat, List.append_assoc] using
            after_mark e (fun _ => 0) (p.prefixEdges ++ p.tail.edges) hm
        · rw [scores_append, List.length_append, Nat.cast_add, EdgeGraph.Walk.edges_length,
            add_mul]
          linarith only [hb, p.bound]
    · have hf' : marked f = false := Bool.eq_false_of_not_eq_true hm
      rcases ih with hu | hp
      · exact Or.inl (unmarked_snoc hu hf')
      · obtain ⟨p⟩ := hp
        refine Or.inr ⟨⟨p.prefixEdges, p.tail.concat f hf, ?_,
          unmarked_snoc p.tail_unmarked hf', p.shape, p.bound⟩⟩
        simp only [EdgeGraph.Walk.edges_concat, p.split, List.append_assoc]

theorem payoff_nonpos {e : ℝ} (he : e ≤ 0) (word : List Edge) :
    matrixMinimum (A e) word ≤ 0 := by
  have h := rewarded_mean e (fun _ => 0) word
  rw [mean_const, zero_add] at h
  exact (payoff_le_mean e word).trans (h.trans (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg _) he))

/-- The upper bound holds at every horizon and for every actual Alice walk. -/
theorem horizon_upper (certificate : FiniteUpperCheck) (e : ℝ) {s t : Phase}
    (w : graph.Walk s t) :
    matrixMinimum (A e) w.edges ≤ max e 0 + (w.length : ℝ) * value e := by
  by_cases he : 0 ≤ e
  · rw [max_eq_left he, value, if_pos he]
    have hn : 0 ≤ positiveRate e := (div_nonneg he (by norm_num)).trans (rate_lines e).1
    rcases walk_marked_prefix certificate e he w with hu | hp
    · have h := rewarded_mean e (fun _ => 0) w.edges
      change markCount marked w.edges = 0 at hu
      rw [hu, mean_const, Nat.cast_zero, zero_mul, add_zero] at h
      linarith only [payoff_le_mean e w.edges, h, he, mul_nonneg (Nat.cast_nonneg w.length) hn]
    · obtain ⟨p⟩ := hp
      have htail := rewarded_mean e (endpointScores (A e) (fun _ => 0) p.prefixEdges) p.tail.edges
      have hc : markCount marked p.tail.edges = 0 := p.tail_unmarked
      rw [hc, Nat.cast_zero, zero_mul, add_zero] at htail
      have hlen : p.prefixEdges.length ≤ w.length := by
        rw [← w.edges_length, p.split, List.length_append]
        omega
      have hlen' : (p.prefixEdges.length : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast hlen
      have hpay := payoff_le_mean e w.edges
      rw [p.split, scores_append] at hpay
      rw [p.split]
      linarith only [hpay, htail, p.bound, mul_le_mul_of_nonneg_right hlen' hn]
  · simpa only [max_eq_right (le_of_not_ge he), value_of_nonpos (le_of_not_ge he),
      mul_zero, zero_add] using payoff_nonpos (le_of_not_ge he) w.edges

end

end Q61IncHaltExactValue
