/- GID: D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two-endpoint reconstruction and strict cutoffs for three-score min-plus walks. -/
import D5.S3.Combinatorics.Graph.Walks.Q61OriginalReturnAxes
import D5.S3.Combinatorics.Graph.Walks.Q61ExactMarkedTwoState

/-! The endpoint and raw-mean calculations in §2 of
`q61-inc-halt-small-reward-proof.txt`. The scores keep all three original
Bob coordinates, in their original order. The replay uses three times the
physical score and the signed difference of columns 1 and 2. -/

namespace Q61EndpointEnvelope

open Maths MeyerovitchYoungQ61Complete
open Q61AssignmentGuards Q61QuadraticReturnBound Q61OriginalReturnAxes
open Q61ExactMarkedTwoState Q61MarkedReturnPayoff
open scoped BigOperators

noncomputable section

/-- The physical input `E(v + y, v)` at a marked boundary. -/
def incomingScore (v y : ℝ) : Score := embed ![v + y, v]

private theorem min_add_common (a b c : ℝ) : min a b + c = min (a + c) (b + c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add_left h c)]
  · rw [min_eq_right h, min_eq_right (add_le_add_left h c)]

private theorem incomingScore_nonneg (v y : ℝ) (hy : 0 ≤ y) :
    incomingScore v y = axisScore 1 v y := by
  have h : v ≤ v + y := by linarith only [hy]
  funext j
  fin_cases j
  · change min (v + y) v = v + 0
    rw [min_eq_right h, add_zero]
  · rfl
  · exact (add_zero v).symm

private theorem incomingScore_nonpos (v y : ℝ) (hy : y ≤ 0) :
    incomingScore v y = axisScore 2 (v + y) (-y) := by
  have h : v + y ≤ v := by linarith only [hy]
  funext j
  fin_cases j
  · change min (v + y) v = v + y + 0
    rw [min_eq_left h, add_zero]
  · exact (add_zero (v + y)).symm
  · change v = v + y + -y
    ring

/-- A physical marked-boundary score has the signed parametrization on
`[-2,2]` after any prefix ending in an original literal mark. -/
theorem rewardedClosing_incomingScore {E : Type*} (M : E → Payoff) (marked : E → Bool)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (reward : ℝ) (pre : List E) (f : E) (hf : marked f = true) (x : Score) :
    let out := endpointScores (rewardMatrices M marked reward) x (pre ++ [f])
    let y := signed (retain out)
    y ∈ Set.Icc (-2 : ℝ) 2 ∧ out = incomingScore (out 2) y := by
  dsimp only
  refine ⟨rewardedClosing_signed_mem M marked hreturn reward pre f hf x, ?_⟩
  let out := endpointScores (rewardMatrices M marked reward) x (pre ++ [f])
  change out = incomingScore (out 2) (signed (retain out))
  have hzero : out 0 = min (out 1) (out 2) := by
    dsimp only [out]
    rw [endpointScores_closingProduct]
    exact (originalClosingProduct_markedColumns M marked hreturn reward pre f hf).score_zero x
  have huv : out 2 + signed (retain out) = out 1 := by
    change out 2 + (out 1 - out 2) = out 1
    ring
  funext j
  fin_cases j
  · change out 0 = min (out 2 + signed (retain out)) (out 2)
    rw [huv, hzero]
  · exact huv.symm
  · rfl

/-- For every physical column, either retained input row can also use
source row zero. The two signs correspond to the two incoming axes. -/
theorem endpointUpdate_incomingScore (A : Payoff) (v y : ℝ) (j : Fin 3) :
    endpointUpdate A (incomingScore v y) j =
      min (y + min (A 0 j) (A 1 j)) (min (A 0 j) (A 2 j)) + v := by
  let a := min (A 0 j) (A 1 j)
  let b := min (A 0 j) (A 2 j)
  change _ = min (y + a) b + v
  rcases le_total 0 y with hy | hy
  · rw [incomingScore_nonneg v y hy, endpointUpdate_axis A 1 (by decide)]
    change v + min b (A 1 j + y) = min (y + a) b + v
    have h : b ≤ A 0 j + y := by
      dsimp only [b]
      linarith only [min_le_left (A 0 j) (A 2 j), hy]
    have ha : y + a = min (A 0 j + y) (A 1 j + y) := by
      rw [add_comm y a]
      exact min_add_common _ _ _
    rw [ha, min_comm (min (A 0 j + y) (A 1 j + y)) b, ← min_assoc,
      min_eq_left h, add_comm v]
  · rw [incomingScore_nonpos v y hy, endpointUpdate_axis A 2 (by decide)]
    change v + y + min a (A 2 j + -y) = min (y + a) b + v
    have h : y + a ≤ A 0 j := by
      dsimp only [a]
      linarith only [min_le_left (A 0 j) (A 1 j), hy]
    have hb : min (y + a) b = min (y + a) (A 2 j) := by
      dsimp only [b]
      rw [← min_assoc, min_eq_left h]
    rw [hb, add_comm (v + y), min_add_common a (A 2 j + -y) (v + y),
      min_add_common (y + a) (A 2 j) v,
      show a + (v + y) = y + a + v by ring,
      show A 2 j + -y + (v + y) = A 2 j + v by ring]

/-- A slope-one translate capped by a constant is determined on a closed
interval by its two endpoint values. The bounds allow a singleton. -/
theorem min_translate_reconstruct (a b : ℝ) {L U y : ℝ} (hL : L ≤ y) (hU : y ≤ U) :
    min (y + a) b = min (y - L + min (L + a) b) (min (U + a) b) := by
  symm
  calc
    min (y - L + min (L + a) b) (min (U + a) b) =
        min (min (y + a) (b + (y - L))) (min (U + a) b) := by
          rw [add_comm (y - L), min_add_common,
            show L + a + (y - L) = y + a by ring]
    _ = min (min (y + a) b) (min (b + (y - L)) (U + a)) := by ac_rfl
    _ = min (y + a) b := by
      apply min_eq_left
      exact le_min
        ((min_le_right (y + a) b).trans (by linarith only [hL]))
        ((min_le_left (y + a) b).trans (add_le_add_left hU a))

/-- The two readouts, in left-to-right interval order, reconstruct each
coordinate of the actual list update. -/
def endpointEnvelope (L : ℝ) (left right : Score) (y : ℝ) : Score :=
  fun j => min (y - L + left j) (right j)

theorem endpointScores_eq_envelope {E : Type*} (M : E → Payoff) (word : List E)
    (v : ℝ) {L U y : ℝ} (hy : y ∈ Set.Icc L U) :
    endpointScores M (incomingScore v y) word =
      endpointEnvelope L (endpointScores M (incomingScore v L) word)
        (endpointScores M (incomingScore v U) word) y := by
  funext j
  change _ = min (y - L + endpointScores M (incomingScore v L) word j)
    (endpointScores M (incomingScore v U) word j)
  cases word with
  | nil =>
    fin_cases j
    · change min (v + y) v = min (y - L + min (v + L) v) (min (v + U) v)
      simpa only [add_comm v] using min_translate_reconstruct v v hy.1 hy.2
    · change v + y = min (y - L + (v + L)) (v + U)
      rw [show y - L + (v + L) = v + y by ring, min_eq_left (add_le_add_right hy.2 v)]
    · change v = min (y - L + v) v
      have h : v ≤ y - L + v := by linarith only [hy.1]
      rw [min_eq_right h]
  | cons e tail =>
    let A := wordProduct M e tail
    simp only [endpointScores_eq_wordProduct, endpointUpdate_incomingScore, min_add_common,
      add_assoc]
    simpa only [min_add_common] using
      min_translate_reconstruct (min (A 0 j) (A 1 j) + v) (min (A 0 j) (A 2 j) + v)
        hy.1 hy.2

/-- Evaluate the pair after one more literal edge by updating each of its
three-coordinate vectors separately. -/
theorem endpointEnvelope_snoc {E : Type*} (M : E → Payoff) (pre : List E) (e : E)
    (v : ℝ) {L U y : ℝ} (hy : y ∈ Set.Icc L U) :
    endpointScores M (incomingScore v y) (pre ++ [e]) =
      endpointEnvelope L (endpointUpdate (M e) (endpointScores M (incomingScore v L) pre))
        (endpointUpdate (M e) (endpointScores M (incomingScore v U) pre)) y := by
  simpa only [endpointScores_snoc] using endpointScores_eq_envelope M (pre ++ [e]) v hy

theorem endpoint_readout_bounds {E : Type*} (M : E → Payoff) (word : List E)
    (v : ℝ) {L U : ℝ} (hLU : L ≤ U) (j : Fin 3) :
    let left := endpointScores M (incomingScore v L) word j
    let right := endpointScores M (incomingScore v U) word j
    left ≤ right ∧ right ≤ U - L + left := by
  have hL := congrFun (endpointScores_eq_envelope M word v (y := L) ⟨le_rfl, hLU⟩) j
  have hU := congrFun (endpointScores_eq_envelope M word v (y := U) ⟨hLU, le_rfl⟩) j
  dsimp only [endpointEnvelope] at hL hU
  exact ⟨hL.trans_le (min_le_right _ _), hU.trans_le (min_le_left _ _)⟩

/-- The six weak comparisons are equivalent to coordinatewise dominance
on the entire closed interval. Equality of pairs gives equality everywhere. -/
theorem endpointScores_le_iff_readouts {E : Type*} (M : E → Payoff)
    (drop keep : List E) (v : ℝ) {L U : ℝ} (hLU : L ≤ U) :
    (endpointScores M (incomingScore v L) drop ≤ endpointScores M (incomingScore v L) keep ∧
      endpointScores M (incomingScore v U) drop ≤ endpointScores M (incomingScore v U) keep) ↔
    (∀ y ∈ Set.Icc L U,
      endpointScores M (incomingScore v y) drop ≤ endpointScores M (incomingScore v y) keep) := by
  constructor
  · rintro ⟨hL, hU⟩ y hy
    rw [endpointScores_eq_envelope M drop v hy, endpointScores_eq_envelope M keep v hy]
    intro j
    exact min_le_min (add_le_add_right (hL j) (y - L)) (hU j)
  · intro h
    exact ⟨h L ⟨le_rfl, hLU⟩, h U ⟨hLU, le_rfl⟩⟩

/-- In a given column, strict domination at every input is equivalent to
strict domination at both of its endpoint readouts. -/
theorem endpointScores_lt_iff_readouts {E : Type*} (M : E → Payoff)
    (drop keep : List E) (v : ℝ) {L U : ℝ} (hLU : L ≤ U) (j : Fin 3) :
    (endpointScores M (incomingScore v L) drop j < endpointScores M (incomingScore v L) keep j ∧
      endpointScores M (incomingScore v U) drop j < endpointScores M (incomingScore v U) keep j) ↔
    (∀ y ∈ Set.Icc L U,
      endpointScores M (incomingScore v y) drop j < endpointScores M (incomingScore v y) keep j) := by
  constructor
  · rintro ⟨hL, hU⟩ y hy
    rw [endpointScores_eq_envelope M drop v hy, endpointScores_eq_envelope M keep v hy]
    let left := endpointScores M (incomingScore v L) keep j
    let right := endpointScores M (incomingScore v U) keep j
    change min (y - L + endpointScores M (incomingScore v L) drop j)
      (endpointScores M (incomingScore v U) drop j) < min (y - L + left) right
    rcases le_total (y - L + left) right with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans_lt (add_lt_add_right hL (y - L))
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans_lt hU
  · intro h
    exact ⟨h L ⟨le_rfl, hLU⟩, h U ⟨hLU, le_rfl⟩⟩

/-- The unnormalized replay gain is an output sum minus the input sum in
the same score units as the two readouts. -/
def replayGain (L : ℝ) (left right : Score) (y : ℝ) : ℝ :=
  (∑ j, endpointEnvelope L left right y j) - y - min y 0

/-- The replay's six candidate inputs, with coincident inputs counted once. -/
def replayBreakpoints (L U : ℝ) (left right : Score) : Finset ℝ :=
  insert L (insert 0 (insert U (Finset.univ.image fun j : Fin 3 => right j - (left j - L))))

private theorem min_affine_on_piece {lo hi a b : ℝ}
    (h : b - a ≤ lo ∨ hi ≤ b - a) :
    ∃ m c : ℝ, ∀ z ∈ Set.Icc lo hi, min (z + a) b = m * z + c := by
  rcases h with h | h
  · refine ⟨0, b, fun z hz => ?_⟩
    have hz' : b ≤ z + a := by linarith only [h, hz.1]
    rw [min_eq_right hz', zero_mul, zero_add]
  · refine ⟨1, a, fun z hz => ?_⟩
    have hz' : z + a ≤ b := by linarith only [h, hz.2]
    rw [min_eq_left hz', one_mul]

/-- The greatest candidate gain equals the greatest gain over the whole
interval. The same maximizing input witnesses both assertions. -/
theorem replayGain_maximum {L U : ℝ} (hL : L ≤ 0) (hU : 0 ≤ U) (left right : Score)
    (hread : ∀ j, left j ≤ right j ∧ right j ≤ U - L + left j) :
    ∃ z ∈ replayBreakpoints L U left right, z ∈ Set.Icc L U ∧
      (∀ t ∈ replayBreakpoints L U left right, replayGain L left right t ≤
        replayGain L left right z) ∧
      ∀ y ∈ Set.Icc L U, replayGain L left right y ≤ replayGain L left right z := by
  classical
  let cuts := replayBreakpoints L U left right
  let gain := replayGain L left right
  have hLc : L ∈ cuts := by simp [cuts, replayBreakpoints]
  have hUc : U ∈ cuts := by simp [cuts, replayBreakpoints]
  have h0c : 0 ∈ cuts := by simp [cuts, replayBreakpoints]
  have hkink (j : Fin 3) : right j - (left j - L) ∈ cuts := by
    have hj : right j - (left j - L) ∈
        Finset.univ.image (fun i : Fin 3 => right i - (left i - L)) :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    simp only [cuts, replayBreakpoints, Finset.mem_insert]
    exact Or.inr (Or.inr (Or.inr hj))
  have hcuts (z : ℝ) (hz : z ∈ cuts) : z ∈ Set.Icc L U := by
    simp only [cuts, replayBreakpoints, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | rfl | hz
    · exact ⟨le_rfl, hL.trans hU⟩
    · exact ⟨hL, hU⟩
    · exact ⟨hL.trans hU, le_rfl⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨by linarith only [(hread j).1], by linarith only [(hread j).2]⟩
  obtain ⟨z, hz, hmax⟩ :=
    Finset.exists_mem_eq_sup' (show cuts.Nonempty from ⟨L, hLc⟩) gain
  have hbest (t : ℝ) (ht : t ∈ cuts) : gain t ≤ gain z := by
    rw [← hmax]
    exact Finset.le_sup' gain ht
  refine ⟨z, hz, hcuts z hz, hbest, fun y hy => ?_⟩
  let lower := cuts.filter fun t => t ≤ y
  let upper := cuts.filter fun t => y ≤ t
  have hl : L ∈ lower := Finset.mem_filter.mpr ⟨hLc, hy.1⟩
  have hu : U ∈ upper := Finset.mem_filter.mpr ⟨hUc, hy.2⟩
  obtain ⟨lo, hlo, hlo_max⟩ :=
    Finset.exists_mem_eq_sup' (show lower.Nonempty from ⟨L, hl⟩) id
  obtain ⟨hi, hhi, hhi_min⟩ :=
    Finset.exists_mem_eq_inf' (show upper.Nonempty from ⟨U, hu⟩) id
  dsimp only [id] at hlo_max hhi_min
  have hlo' : lo ∈ cuts ∧ lo ≤ y := Finset.mem_filter.mp hlo
  have hhi' : hi ∈ cuts ∧ y ≤ hi := Finset.mem_filter.mp hhi
  have hpiece (t : ℝ) (ht : t ∈ cuts) : t ≤ lo ∨ hi ≤ t := by
    rcases le_total t y with ht' | ht'
    · left
      rw [← hlo_max]
      exact Finset.le_sup' id (show t ∈ lower from Finset.mem_filter.mpr ⟨ht, ht'⟩)
    · right
      rw [← hhi_min]
      exact Finset.inf'_le id (show t ∈ upper from Finset.mem_filter.mpr ⟨ht, ht'⟩)
  have hcol (j : Fin 3) : ∃ m c : ℝ, ∀ t ∈ Set.Icc lo hi,
      endpointEnvelope L left right t j = m * t + c := by
    have h := min_affine_on_piece (a := left j - L) (b := right j) (hpiece _ (hkink j))
    simpa only [endpointEnvelope, show ∀ t : ℝ, t - L + left j = t + (left j - L)
      from fun t => by ring] using h
  obtain ⟨m₀, c₀, hc₀⟩ := hcol 0
  obtain ⟨m₁, c₁, hc₁⟩ := hcol 1
  obtain ⟨m₂, c₂, hc₂⟩ := hcol 2
  have hzero : (0 : ℝ) - 0 ≤ lo ∨ hi ≤ 0 - 0 := by simpa only [sub_zero] using hpiece 0 h0c
  obtain ⟨mZ, cZ, hcZ⟩ := min_affine_on_piece (a := 0) (b := 0) hzero
  let m := m₀ + m₁ + m₂ - 1 - mZ
  let c := c₀ + c₁ + c₂ - cZ
  have hgain (t : ℝ) (ht : t ∈ Set.Icc lo hi) : gain t = m * t + c := by
    have hmin : min t 0 = mZ * t + cZ := by simpa only [add_zero] using hcZ t ht
    simp only [gain, replayGain, Fin.sum_univ_three, hc₀ t ht, hc₁ t ht, hc₂ t ht, hmin, m, c]
    ring
  have hy' : y ∈ Set.Icc lo hi := ⟨hlo'.2, hhi'.2⟩
  change gain y ≤ gain z
  rcases le_total 0 m with hm | hm
  · apply le_trans _ (hbest hi hhi'.1)
    rw [hgain y hy', hgain hi ⟨hlo'.2.trans hhi'.2, le_rfl⟩]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hhi'.2 hm) c
  · apply le_trans _ (hbest lo hlo'.1)
    rw [hgain y hy', hgain lo ⟨le_rfl, hlo'.2.trans hhi'.2⟩]
    exact add_le_add_left (mul_le_mul_of_nonpos_left hlo'.2 hm) c

/-- The score units used by the literal replay. -/
def tripleMatrices {E : Type*} (M : E → Payoff) : E → Payoff :=
  fun e i j => 3 * M e i j

private theorem endpointUpdate_triple (A : Payoff) (x : Score) (j : Fin 3) :
    endpointUpdate (fun i k => 3 * A i k) (fun i => 3 * x i) j =
      3 * endpointUpdate A x j := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3))
    (fun i => x i + A i j)
  change endpointUpdate A x j = x i + A i j at hi
  apply le_antisymm
  · have h := endpointUpdate_le (fun i k => 3 * A i k) (fun i => 3 * x i) i j
    change _ ≤ 3 * x i + 3 * A i j at h
    linarith only [h, hi]
  · change 3 * endpointUpdate A x j ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun k => 3 * x k + 3 * A k j)
    apply Finset.le_inf' Finset.univ_nonempty _
    intro k _
    linarith only [endpointUpdate_le A x k j]

private theorem endpointScores_triple {E : Type*} (M : E → Payoff) (x : Score) (word : List E) :
    endpointScores (tripleMatrices M) (fun i => 3 * x i) word =
      fun j => 3 * endpointScores M x word j := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre e ih =>
    rw [endpointScores_snoc, endpointScores_snoc, ih]
    funext j
    exact endpointUpdate_triple (M e) _ j

private theorem incomingScore_triple_add (v y : ℝ) :
    incomingScore 0 (3 * y) = fun j => 3 * incomingScore v y j + -(3 * v) := by
  funext j
  fin_cases j
  · change min (0 + 3 * y) 0 = 3 * min (v + y) v + -(3 * v)
    -- Translation and positive scaling preserve the same minimizing row.
    rcases le_total y 0 with hy | hy
    · have h₁ : 0 + 3 * y ≤ 0 := by linarith only [hy]
      have h₂ : v + y ≤ v := by linarith only [hy]
      rw [min_eq_left h₁, min_eq_left h₂]
      ring
    · have h₁ : 0 ≤ 0 + 3 * y := by linarith only [hy]
      have h₂ : v ≤ v + y := by linarith only [hy]
      rw [min_eq_right h₁, min_eq_right h₂]
      ring
  · change 0 + 3 * y = 3 * (v + y) + -(3 * v)
    ring
  · change 0 = 3 * v + -(3 * v)
    ring

private theorem replayScores_eq_triple {E : Type*} (M : E → Payoff) (word : List E)
    (v y : ℝ) :
    endpointScores (tripleMatrices M) (incomingScore 0 (3 * y)) word =
      fun j => 3 * endpointScores M (incomingScore v y) word j + -(3 * v) := by
  rw [incomingScore_triple_add v y, Q61TightWalkPayoff.endpointScores_add_const,
    endpointScores_triple]

/-- The two vectors propagated by the replay from `(-6,-6,0)` and
`(0,6,0)`, respectively. -/
def replayLeft {E : Type*} (M : E → Payoff) (word : List E) : Score :=
  endpointScores (tripleMatrices M) (incomingScore 0 (-6)) word

def replayRight {E : Type*} (M : E → Payoff) (word : List E) : Score :=
  endpointScores (tripleMatrices M) (incomingScore 0 6) word

/-- Strict comparisons at both replay inputs for a column give a strict
physical score comparison at every signed input in that column. -/
theorem endpointScores_lt_of_replayReadouts {E : Type*} (M : E → Payoff)
    (drop keep : List E) (j : Fin 3)
    (hL : replayLeft M drop j < replayLeft M keep j)
    (hU : replayRight M drop j < replayRight M keep j)
    (v : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    endpointScores M (incomingScore v y) drop j < endpointScores M (incomingScore v y) keep j := by
  have hY : 3 * y ∈ Set.Icc (-6 : ℝ) 6 :=
    ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  have h := (endpointScores_lt_iff_readouts (tripleMatrices M) drop keep
    0 (L := -6) (U := 6) (by norm_num) j).1 ⟨hL, hU⟩ (3 * y) hY
  rw [replayScores_eq_triple M drop v y, replayScores_eq_triple M keep v y] at h
  linarith only [h]

/-- The replay's signed input is `3*y`. Its raw gain is nine times
the physical mean gain for any incoming common score `v`. -/
theorem replayGain_eq_nine_meanGain {E : Type*} (M : E → Payoff) (word : List E)
    (v : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    replayGain (-6) (replayLeft M word) (replayRight M word) (3 * y) =
      9 * (meanScore (endpointScores M (incomingScore v y) word) -
        meanScore (incomingScore v y)) := by
  have hY : 3 * y ∈ Set.Icc (-6 : ℝ) 6 :=
    ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  have h := endpointScores_eq_envelope (tripleMatrices M) word 0 hY
  change endpointScores (tripleMatrices M) (incomingScore 0 (3 * y)) word =
    endpointEnvelope (-6) (replayLeft M word) (replayRight M word) (3 * y) at h
  unfold replayGain
  rw [← h, replayScores_eq_triple M word v y]
  have h0 := congrFun (incomingScore_triple_add v y) 0
  change min (0 + 3 * y) 0 = 3 * incomingScore v y 0 + -(3 * v) at h0
  rw [zero_add] at h0
  have h1 : incomingScore v y 1 = v + y := rfl
  have h2 : incomingScore v y 2 = v := rfl
  simp only [Fin.sum_univ_three, meanScore, h1, h2]
  linarith only [h0]

/-- The literal finite replay supplies an attaining input and an upper
bound at every physical marked-boundary input, in physical mean units. -/
theorem replayMaximum_physical {E : Type*} (M : E → Payoff) (word : List E) :
    ∃ Y ∈ replayBreakpoints (-6) 6 (replayLeft M word) (replayRight M word),
      Y / 3 ∈ Set.Icc (-2 : ℝ) 2 ∧
      (∀ Z ∈ replayBreakpoints (-6) 6 (replayLeft M word) (replayRight M word),
        replayGain (-6) (replayLeft M word) (replayRight M word) Z ≤
          replayGain (-6) (replayLeft M word) (replayRight M word) Y) ∧
      (∀ v, replayGain (-6) (replayLeft M word) (replayRight M word) Y =
        9 * (meanScore (endpointScores M (incomingScore v (Y / 3)) word) -
          meanScore (incomingScore v (Y / 3)))) ∧
      ∀ v y, y ∈ Set.Icc (-2 : ℝ) 2 →
        9 * (meanScore (endpointScores M (incomingScore v y) word) -
          meanScore (incomingScore v y)) ≤
        replayGain (-6) (replayLeft M word) (replayRight M word) Y := by
  have hread := endpoint_readout_bounds (tripleMatrices M) word 0
    (L := -6) (U := 6) (by norm_num)
  obtain ⟨Y, hYc, hY, hbest, hmax⟩ := replayGain_maximum (L := -6) (U := 6)
    (by norm_num) (by norm_num) (replayLeft M word) (replayRight M word) hread
  have hy : Y / 3 ∈ Set.Icc (-2 : ℝ) 2 :=
    ⟨by linarith only [hY.1], by linarith only [hY.2]⟩
  refine ⟨Y, hYc, hy, hbest, ?_, ?_⟩
  · intro v
    simpa only [show 3 * (Y / 3) = Y by ring] using replayGain_eq_nine_meanGain M word v hy
  · intro v y hy'
    rw [← replayGain_eq_nine_meanGain M word v hy']
    exact hmax (3 * y) ⟨by linarith only [hy'.1], by linarith only [hy'.2]⟩

/-- Same-phase prefixes in the same elapsed-length bucket can share a
physical suffix. Six comparisons in replay units suffice to replace
the discarded prefix, with no decrease in any physical terminal coordinate
or in the raw mean gain. -/
theorem pareto_prune {V E : Type*} {G : EdgeGraph V E} {s t u : V} (M : E → Payoff)
    (drop keep : G.Walk s t) (suffix : G.Walk t u)
    (hlen : drop.edges.length = keep.edges.length)
    (hL : replayLeft M drop.edges ≤ replayLeft M keep.edges)
    (hU : replayRight M drop.edges ≤ replayRight M keep.edges) :
    (drop.append suffix).edges.length = (keep.append suffix).edges.length ∧
    ∀ v y, y ∈ Set.Icc (-2 : ℝ) 2 →
      let x := incomingScore v y
      let a := endpointScores M x (drop.append suffix).edges
      let b := endpointScores M x (keep.append suffix).edges
      a ≤ b ∧ meanScore a - meanScore x ≤ meanScore b - meanScore x := by
  simp only [EdgeGraph.Walk.edges_append]
  refine ⟨by simp only [List.length_append, hlen], ?_⟩
  intro v y hy
  let x := incomingScore v y
  have hY : 3 * y ∈ Set.Icc (-6 : ℝ) 6 :=
    ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  have hscaled := (endpointScores_le_iff_readouts (tripleMatrices M) drop.edges keep.edges
    0 (L := -6) (U := 6) (by norm_num)).1 ⟨hL, hU⟩ (3 * y) hY
  rw [replayScores_eq_triple M drop.edges v y, replayScores_eq_triple M keep.edges v y] at hscaled
  have hpre : endpointScores M x drop.edges ≤ endpointScores M x keep.edges := by
    intro j
    have hj := hscaled j
    change 3 * endpointScores M x drop.edges j + -(3 * v) ≤
      3 * endpointScores M x keep.edges j + -(3 * v) at hj
    linarith only [hj]
  have hpost : endpointScores M x (drop.edges ++ suffix.edges) ≤
      endpointScores M x (keep.edges ++ suffix.edges) := by
    simpa only [endpointScores, List.foldl_append] using
      Q61TightWalkPayoff.endpointScores_mono M suffix.edges hpre
  refine ⟨hpost, ?_⟩
  unfold meanScore
  linarith only [hpost 0, hpost 1, hpost 2]

/-- The cutoff may use any upper bound on the prefix gain in replay units.
Every guarded completion through its closing mark has nonincreasing raw
mean before reward, so a strict cutoff remains strict for each eligible
terminal target. -/
theorem strict_cutoff_of_replay_bound {E : Type*} (M : E → Payoff)
    (hdiag : ∀ e, assignmentCost (M e) (Equiv.refl _) ≤ 0)
    (pre suffix : List E) {bound target : ℝ}
    (hbound : ∀ Y ∈ replayBreakpoints (-6) 6 (replayLeft M pre) (replayRight M pre),
      replayGain (-6) (replayLeft M pre) (replayRight M pre) Y ≤ bound)
    (hcut : bound < target) (v : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    9 * (meanScore (endpointScores M (incomingScore v y) (pre ++ suffix)) -
      meanScore (incomingScore v y)) < target := by
  obtain ⟨Y, hY, _, _, _, hmax⟩ := replayMaximum_physical M pre
  have hpre := (hmax v y hy).trans (hbound Y hY)
  have hsuffix := wordLoss_nonneg M hdiag (endpointScores M (incomingScore v y) pre) suffix
  have htotal := wordLoss_append M (incomingScore v y) pre suffix
  unfold wordLoss at hsuffix htotal
  linarith only [hpre, hsuffix, htotal, hcut]

/-- Equation (1) gives the bound by the length-19 zero-loss line and the
length-9 loss-`d` line for every reward. Lengths 9 through 18 are included,
as is the length-19 endpoint. -/
theorem rate_le_max_nine_nineteen {n : ℝ} (h₉ : 9 ≤ n) (h₁₉ : n ≤ 19)
    (d loss reward : ℝ) (hloss : (19 - n) * d / 10 ≤ loss) :
    (reward - loss) / n ≤ max (reward / 19) ((reward - d) / 9) := by
  let rate := max (reward / 19) ((reward - d) / 9)
  change (reward - loss) / n ≤ rate
  have h9 : reward - d ≤ rate * 9 :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 9)).mp (le_max_right _ _)
  have h19 : reward ≤ rate * 19 :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 19)).mp (le_max_left _ _)
  have hn : 0 < n := by linarith only [h₉]
  apply (div_le_iff₀ hn).mpr
  have hleft := mul_nonneg (sub_nonneg.mpr h₁₉) (sub_nonneg.mpr h9)
  have hright := mul_nonneg (sub_nonneg.mpr h₉) (sub_nonneg.mpr h19)
  nlinarith only [hleft, hright, hloss]

end

end Q61EndpointEnvelope
