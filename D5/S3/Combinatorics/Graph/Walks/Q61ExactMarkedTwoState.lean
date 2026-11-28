/- GID: D5/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61ExactMarkedTwoState
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.MetricSpace.HausdorffDistance]
   utility: none
   digest: Exact marked two-state compression and physical periodic cycle rates. -/
import D5.S3.Combinatorics.Graph.Walks.Q61OriginalReturnAxes
import D5.S3.Combinatorics.Graph.Walks.Q61FiniteIntermarkCap
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Exact two-state reduction of the original singleton-mark Q6.1 compiler.
Rows are Bob source states. The two retained columns are the original
columns 1 and 2, indexed here by `Fin 2`. -/

namespace Q61ExactMarkedTwoState

open Maths MeyerovitchYoungQ61Complete
open Q61AssignmentGuards Q61QuadraticReturnBound Q61OriginalReturnAxes
open Q61FiniteIntermarkCap Q61MarkedReturnPayoff
open Filter
open scoped Topology

noncomputable section

abbrev Score₂ := Fin 2 → ℝ
abbrev Payoff₂ := Matrix (Fin 2) (Fin 2) ℝ

/-- In every row, column zero is the minimum of the two retained columns. -/
def MarkedColumns (A : Payoff) : Prop :=
  ∀ i, A i 0 = min (A i 1) (A i 2)

private theorem min_add_right (a b d : ℝ) : min a b + d = min (a + d) (b + d) :=
  (min_add_add_right a b d).symm

private theorem add_min_left (d a b : ℝ) : d + min a b = min (d + a) (d + b) :=
  (min_add_add_left d a b).symm

private theorem endpointUpdate_three (A : Payoff) (x : Score) (j : Fin 3) :
    endpointUpdate A x j = min (x 0 + A 0 j) (min (x 1 + A 1 j) (x 2 + A 2 j)) := by
  apply le_antisymm
  · exact le_min (endpointUpdate_le A x 0 j)
      (le_min (endpointUpdate_le A x 1 j) (endpointUpdate_le A x 2 j))
  · unfold endpointUpdate
    apply Finset.le_inf' Finset.univ_nonempty _
    intro i _
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem inf_two (x : Score₂) :
    Finset.univ.inf' Finset.univ_nonempty x = min (x 0) (x 1) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le x (Finset.mem_univ 0)) (Finset.inf'_le x (Finset.mem_univ 1))
  · apply Finset.le_inf' Finset.univ_nonempty _
    intro i _
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem endpointUpdate_two (Q : Payoff₂) (x : Score₂) (j : Fin 2) :
    endpointUpdate Q x j = min (x 0 + Q 0 j) (x 1 + Q 1 j) :=
  inf_two (fun i => x i + Q i j)

theorem literalReturnMatrix_markedColumns (z : Fin 2 → ℝ) (hz : |z 0 - z 1| ≤ 1) :
    MarkedColumns (literalReturnMatrix z) := by
  have h12 : 0 ≤ 1 + z 0 - z 1 := by linarith only [(abs_le.mp hz).1]
  have h21 : 0 ≤ 1 + z 1 - z 0 := by linarith only [(abs_le.mp hz).2]
  have hentry (i j : Fin 3) :
      literalReturnMatrix z i j = -returnGuard z i + returnPenalty z i j := by
    simpa only [zero_add, zero_sub] using
      literalReturnMatrix_candidate z (fun _ => 0) i j
  intro i
  simp only [hentry, ← add_min_left]
  have hpenalty : returnPenalty z i 0 = min (returnPenalty z i 1) (returnPenalty z i 2) := by
    fin_cases i <;> simp [returnPenalty, h12, h21]
  rw [hpenalty]

theorem MarkedColumns.add_reward {A : Payoff} (hA : MarkedColumns A) (e : ℝ) :
    MarkedColumns (fun i j => A i j + e) := by
  intro i
  change A i 0 + e = min (A i 1 + e) (A i 2 + e)
  rw [hA i, min_add_right]

theorem MarkedColumns.score_zero {A : Payoff} (hA : MarkedColumns A) (x : Score) :
    endpointUpdate A x 0 = min (endpointUpdate A x 1) (endpointUpdate A x 2) := by
  rw [endpointUpdate_three A x 0, endpointUpdate_three A x 1, endpointUpdate_three A x 2,
    hA 0, hA 1, hA 2]
  simp only [add_min_left]
  ac_rfl

/-- An arbitrary left prefix preserves the row identity of the closing mark. -/
theorem MarkedColumns.mul_left {B : Payoff} (hB : MarkedColumns B) (A : Payoff) :
    MarkedColumns (minPlusMul A B) :=
  fun i => hB.score_zero (A i)

/-- The actual nonempty word product, written with its last letter explicit. -/
def closingProduct {E : Type*} (A : E → Payoff) (pre : List E) (f : E) : Payoff :=
  match pre with
  | [] => A f
  | e :: tail => wordProduct A e (tail ++ [f])

theorem endpointScores_closingProduct {E : Type*} (A : E → Payoff) (pre : List E)
    (f : E) (x : Score) :
    endpointScores A x (pre ++ [f]) = endpointUpdate (closingProduct A pre f) x := by
  cases pre with
  | nil => rfl
  | cons e tail => exact endpointScores_eq_wordProduct A e (tail ++ [f]) x

theorem closingProduct_markedColumns {E : Type*} (A : E → Payoff) (pre : List E) (f : E)
    (hf : MarkedColumns (A f)) : MarkedColumns (closingProduct A pre f) := by
  cases pre with
  | nil => exact hf
  | cons e tail =>
    simpa only [closingProduct, wordProduct, List.foldl_append, List.foldl_cons, List.foldl_nil]
      using hf.mul_left (wordProduct A e tail)

private theorem originalMark_columns {E : Type*} {M : E → Payoff} {marked : E → Bool}
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (reward : ℝ) {f : E} (hf : marked f = true) :
    MarkedColumns (rewardMatrices M marked reward f) := by
  obtain ⟨l, r, hM⟩ := hreturn f hf
  have hw : MarkedColumns (wrappedReturnMatrix l r) := by
    unfold wrappedReturnMatrix
    apply literalReturnMatrix_markedColumns
    cases l <;> cases r <;> norm_num [Q61ClosedCircleTransfer.cut]
  change MarkedColumns (fun i j => M f i j + if marked f then reward else 0)
  rw [if_pos hf, hM]
  exact hw.add_reward reward

/-- All three rows of any actual rewarded product ending in an original mark
obey the column identity, with no restriction on the preceding word. -/
theorem originalClosingProduct_markedColumns {E : Type*} (M : E → Payoff) (marked : E → Bool)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (reward : ℝ) (pre : List E) (f : E) (hf : marked f = true) :
    MarkedColumns (closingProduct (rewardMatrices M marked reward) pre f) :=
  closingProduct_markedColumns _ _ _ (originalMark_columns hreturn reward hf)

/-- The marked-boundary embedding `E(u,v) = (min(u,v),u,v)`. -/
def embed (x : Score₂) : Score := ![min (x 0) (x 1), x 0, x 1]

/-- Row `i` combines original source zero with original source `i+1`.
Every entry remains an ordinary finite real. -/
def reduce (A : Payoff) : Payoff₂ :=
  Matrix.of fun i j => min (A 0 j.succ) (A i.succ j.succ)

theorem endpointUpdate_embed_retained (A : Payoff) (x : Score₂) (j : Fin 2) :
    endpointUpdate A (embed x) j.succ = endpointUpdate (reduce A) x j := by
  rw [endpointUpdate_three, endpointUpdate_two]
  change min (min (x 0) (x 1) + A 0 j.succ)
      (min (x 0 + A 1 j.succ) (x 1 + A 2 j.succ)) =
    min (x 0 + min (A 0 j.succ) (A 1 j.succ)) (x 1 + min (A 0 j.succ) (A 2 j.succ))
  simp only [min_add_right, add_min_left]
  ac_rfl

theorem endpointUpdate_embed {A : Payoff} (hA : MarkedColumns A) (x : Score₂) :
    endpointUpdate A (embed x) = embed (endpointUpdate (reduce A) x) := by
  funext j
  fin_cases j
  · change endpointUpdate A (embed x) 0 =
        min (endpointUpdate (reduce A) x 0) (endpointUpdate (reduce A) x 1)
    rw [hA.score_zero, ← endpointUpdate_embed_retained A x 0,
      ← endpointUpdate_embed_retained A x 1, Fin.succ_zero_eq_one', Fin.succ_one_eq_two']
  · exact endpointUpdate_embed_retained A x 0
  · exact endpointUpdate_embed_retained A x 1

/-- A common reward shift commutes with compression. -/
theorem reduce_add_reward (A : Payoff) (e : ℝ) (i j : Fin 2) :
    reduce (fun r s => A r s + e) i j = reduce A i j + e := by
  change min (A 0 j.succ + e) (A i.succ j.succ + e) =
    min (A 0 j.succ) (A i.succ j.succ) + e
  exact (min_add_right _ _ _).symm

/-- Min-plus multiplication in the retained two-state graph. -/
def mul₂ (Q R : Payoff₂) : Payoff₂ :=
  Matrix.of fun i j => endpointUpdate R (Q i) j

theorem endpointUpdate_mul₂ (Q R : Payoff₂) (x : Score₂) :
    endpointUpdate R (endpointUpdate Q x) = endpointUpdate (mul₂ Q R) x := by
  funext j
  rw [endpointUpdate_two R, endpointUpdate_two (mul₂ Q R)]
  change min (endpointUpdate Q x 0 + R 0 j) (endpointUpdate Q x 1 + R 1 j) =
    min (x 0 + endpointUpdate R (Q 0) j) (x 1 + endpointUpdate R (Q 1) j)
  simp only [endpointUpdate_two, min_add_right, add_min_left, add_assoc]
  ac_rfl

/-- Compression agrees with composition at an intermediate marked boundary. -/
theorem reduce_mul {A : Payoff} (hA : MarkedColumns A) (B : Payoff) :
    reduce (minPlusMul A B) = mul₂ (reduce A) (reduce B) := by
  ext i j
  have hrow (k : Fin 3) : embed (fun s => A k s.succ) = A k := by
    funext s
    fin_cases s
    · exact (hA k).symm
    · rfl
    · rfl
  change min (endpointUpdate B (A 0) j.succ) (endpointUpdate B (A i.succ) j.succ) =
    endpointUpdate (reduce B) (reduce A i) j
  rw [← hrow 0, ← hrow i.succ, endpointUpdate_embed_retained, endpointUpdate_embed_retained]
  simp only [endpointUpdate_two, reduce, Matrix.of_apply, min_add_right]
  ac_rfl

/-- The literal terminal free payoff on an embedded score. -/
theorem inf_embed (x : Score₂) :
    Finset.univ.inf' Finset.univ_nonempty (embed x) = min (x 0) (x 1) := by
  apply le_antisymm
  · exact Finset.inf'_le (embed x) (Finset.mem_univ 0)
  · apply Finset.le_inf' Finset.univ_nonempty _
    intro i _
    fin_cases i
    · exact le_rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

private theorem embed_zero : embed (fun _ => 0) = (fun _ => 0) := by
  funext i
  fin_cases i <;> simp [embed]

private theorem scores_append {E W : Type*} [Fintype W] [Nonempty W]
    (A : E → Matrix W W ℝ) (x : W → ℝ) (pre post : List E) :
    endpointScores A x (pre ++ post) = endpointScores A (endpointScores A x pre) post := by
  simp only [endpointScores, List.foldl_append]

/-- Each pair describes one original piece by its prefix and its closing edge. -/
theorem endpointScores_markedPieces {E : Type*} (A : E → Payoff)
    (pieces : List (List E × E)) (x : Score₂)
    (h : ∀ s ∈ pieces, MarkedColumns (A s.2)) :
    endpointScores A (embed x) (pieces.flatMap (fun s => s.1 ++ [s.2])) =
      embed (endpointScores (fun s => reduce (closingProduct A s.1 s.2)) x pieces) := by
  induction pieces generalizing x with
  | nil => rfl
  | cons s pieces ih =>
    rw [List.flatMap_cons, scores_append, endpointScores_closingProduct,
      endpointUpdate_embed (closingProduct_markedColumns A s.1 s.2 (h s (by simp)))]
    exact ih _ (fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- Zero-start free payoff of the actual word is the minimum of the two
retained terminal scores. The physical edges are the original pieces. -/
theorem matrixMinimum_markedPieces {E : Type*} (M : E → Payoff) (marked : E → Bool)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (reward : ℝ) (pieces : List (List E × E)) (h : ∀ s ∈ pieces, marked s.2 = true) :
    matrixMinimum (rewardMatrices M marked reward) (pieces.flatMap (fun s => s.1 ++ [s.2])) =
      matrixMinimum
        (fun s => reduce (closingProduct (rewardMatrices M marked reward) s.1 s.2)) pieces := by
  rw [matrixMinimum_eq_inf, matrixMinimum_eq_inf, ← embed_zero,
    endpointScores_markedPieces _ _ _ (fun s hs => originalMark_columns hreturn reward (h s hs)),
    inf_embed, inf_two]

/-- The sign convention is original column 1 minus original column 2. -/
def signed (x : Score₂) : ℝ := x 0 - x 1

def center (x : Score₂) : ℝ := (x 0 + x 1) / 2

def retain (x : Score) : Score₂ := fun j => x j.succ

@[simp] theorem retain_embed (x : Score₂) : retain (embed x) = x := by
  funext j
  fin_cases j <;> rfl

theorem center_eq_free_add_abs (x : Score₂) :
    center x = min (x 0) (x 1) + |signed x| / 2 := by
  rcases le_total (x 0) (x 1) with h | h
  · rw [center, signed, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [center, signed, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- The sharp signed interval after a literal unperturbed mark. -/
theorem literalMark_signed_bounds (z : Fin 2 → ℝ) (hz : |z 0 - z 1| ≤ 1) (x : Score) :
    signed (retain (endpointUpdate (literalReturnMatrix z) x)) ∈
      Set.Icc (-(1 + z 0 - z 1)) (1 + z 1 - z 0) := by
  have hd₁₂ : 0 ≤ 1 + z 0 - z 1 := by linarith only [(abs_le.mp hz).1]
  have hd₂₁ : 0 ≤ 1 + z 1 - z 0 := by linarith only [(abs_le.mp hz).2]
  have hdiff (j k : Fin 3) (D : ℝ)
      (h : ∀ i, x i + literalReturnMatrix z i j ≤ x i + literalReturnMatrix z i k + D) :
      endpointUpdate (literalReturnMatrix z) x j ≤
        endpointUpdate (literalReturnMatrix z) x k + D := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3))
      (fun i => x i + literalReturnMatrix z i k)
    change endpointUpdate (literalReturnMatrix z) x k = x i + literalReturnMatrix z i k at hi
    rw [hi]
    exact (endpointUpdate_le _ _ i j).trans (h i)
  have h₁₂ := hdiff 1 2 (1 + z 1 - z 0) (by
    intro i
    simp only [literalReturnMatrix_candidate]
    fin_cases i <;> simp [returnPenalty] <;> linarith only [hd₁₂, hd₂₁])
  have h₂₁ := hdiff 2 1 (1 + z 0 - z 1) (by
    intro i
    simp only [literalReturnMatrix_candidate]
    fin_cases i <;> simp [returnPenalty] <;> linarith only [hd₁₂, hd₂₁])
  change -(1 + z 0 - z 1) ≤
      endpointUpdate (literalReturnMatrix z) x 1 - endpointUpdate (literalReturnMatrix z) x 2 ∧
    endpointUpdate (literalReturnMatrix z) x 1 - endpointUpdate (literalReturnMatrix z) x 2 ≤
      1 + z 1 - z 0
  exact ⟨by linarith only [h₂₁], by linarith only [h₁₂]⟩

/-- The marked-boundary interval depends on the actual closing guard.
The reward drops out of the signed coordinate. -/
theorem rewardedClosing_signed_bounds {E : Type*} (M : E → Payoff) (marked : E → Bool)
    (reward : ℝ) (pre : List E) (f : E) (hf : marked f = true)
    (l r : Bool) (hM : M f = wrappedReturnMatrix l r) (x : Score) :
    signed (retain (endpointScores (rewardMatrices M marked reward) x (pre ++ [f]))) ∈
      Set.Icc
        (-(1 + Q61ClosedCircleTransfer.cut l - Q61ClosedCircleTransfer.cut r))
        (1 + Q61ClosedCircleTransfer.cut r - Q61ClosedCircleTransfer.cut l) := by
  rw [endpointScores_reward]
  have hcancel (u : Score) (d : ℝ) :
      signed (retain (fun j => u j + d)) = signed (retain u) := by
    unfold signed retain
    ring
  rw [hcancel, endpointScores_snoc, hM]
  unfold wrappedReturnMatrix
  have hguard : |(![2 + Q61ClosedCircleTransfer.cut l, 2 + Q61ClosedCircleTransfer.cut r] : Score₂) 0 -
      (![2 + Q61ClosedCircleTransfer.cut l, 2 + Q61ClosedCircleTransfer.cut r] : Score₂) 1| ≤ 1 := by
    cases l <;> cases r <;> norm_num [Q61ClosedCircleTransfer.cut]
  have hb := literalMark_signed_bounds
    ![2 + Q61ClosedCircleTransfer.cut l, 2 + Q61ClosedCircleTransfer.cut r]
    hguard (endpointScores M x pre)
  have h₁₂ : 1 + (2 + Q61ClosedCircleTransfer.cut l) - (2 + Q61ClosedCircleTransfer.cut r) =
      1 + Q61ClosedCircleTransfer.cut l - Q61ClosedCircleTransfer.cut r := by ring
  have h₂₁ : 1 + (2 + Q61ClosedCircleTransfer.cut r) - (2 + Q61ClosedCircleTransfer.cut l) =
      1 + Q61ClosedCircleTransfer.cut r - Q61ClosedCircleTransfer.cut l := by ring
  change _ ∈ Set.Icc
      (-(1 + (2 + Q61ClosedCircleTransfer.cut l) - (2 + Q61ClosedCircleTransfer.cut r)))
      (1 + (2 + Q61ClosedCircleTransfer.cut r) - (2 + Q61ClosedCircleTransfer.cut l)) at hb
  rwa [h₁₂, h₂₁] at hb

theorem rewardedClosing_signed_mem {E : Type*} (M : E → Payoff) (marked : E → Bool)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (reward : ℝ) (pre : List E) (f : E) (hf : marked f = true) (x : Score) :
    signed (retain (endpointScores (rewardMatrices M marked reward) x (pre ++ [f]))) ∈
      Set.Icc (-2 : ℝ) 2 := by
  obtain ⟨l, r, hM⟩ := hreturn f hf
  have hb := rewardedClosing_signed_bounds M marked reward pre f hf l r hM x
  have h₁₂ : 1 + Q61ClosedCircleTransfer.cut l - Q61ClosedCircleTransfer.cut r ≤ 2 := by
    cases l <;> cases r <;> norm_num [Q61ClosedCircleTransfer.cut]
  have h₂₁ : 1 + Q61ClosedCircleTransfer.cut r - Q61ClosedCircleTransfer.cut l ≤ 2 := by
    cases l <;> cases r <;> norm_num [Q61ClosedCircleTransfer.cut]
  exact ⟨by linarith only [hb.1, h₁₂], hb.2.trans h₂₁⟩

def alpha (Q : Payoff₂) : ℝ := Q 1 0 - Q 0 0

def beta (Q : Payoff₂) : ℝ := Q 1 1 - Q 0 1

def zeroPenaltyInterval (Q : Payoff₂) : Set ℝ :=
  Set.Icc (min (alpha Q) (beta Q)) (max (alpha Q) (beta Q))

def clip (lo hi y : ℝ) : ℝ := max lo (min hi y)

def tau (Q : Payoff₂) : ℝ := min (Q 0 0 + Q 1 1) (Q 0 1 + Q 1 0) / 2

private theorem infDist_Icc_eq_abs_sub_clip {lo hi : ℝ} (h : lo ≤ hi) (y : ℝ) :
    Metric.infDist y (Set.Icc lo hi) = |y - clip lo hi y| := by
  have hc : clip lo hi y ∈ Set.Icc lo hi := ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩
  apply le_antisymm
  · simpa only [Real.dist_eq] using
      (Metric.infDist_le_dist_of_mem hc :
        Metric.infDist y (Set.Icc lo hi) ≤ dist y (clip lo hi y))
  · apply (Metric.le_infDist (show (Set.Icc lo hi).Nonempty from ⟨_, hc⟩)).mpr
    intro u hu
    obtain ⟨hlu, huh⟩ := Set.mem_Icc.mp hu
    rw [Real.dist_eq]
    rcases le_total y lo with hlo | hlo
    · have hc' : clip lo hi y = lo :=
        max_eq_left ((min_le_right hi y).trans hlo)
      rw [hc', abs_of_nonpos (sub_nonpos.mpr hlo),
        abs_of_nonpos (sub_nonpos.mpr (hlo.trans hlu))]
      linarith only [hlu]
    · rcases le_total y hi with hhi | hhi
      · have hc' : clip lo hi y = y := by rw [clip, min_eq_right hhi, max_eq_right hlo]
        simpa only [hc', sub_self, abs_zero] using (abs_nonneg (y - u))
      · have hc' : clip lo hi y = hi := by rw [clip, min_eq_left hhi, max_eq_right h]
        rw [hc', abs_of_nonneg (sub_nonneg.mpr hhi),
          abs_of_nonneg (sub_nonneg.mpr (huh.trans hhi))]
        linarith only [huh]

private theorem orderedThresholds {lo hi : ℝ} (h : lo ≤ hi) (y : ℝ) :
    min y hi - min y lo = clip lo hi y - lo ∧
    min y hi + min y lo - y = lo - Metric.infDist y (Set.Icc lo hi) := by
  rw [infDist_Icc_eq_abs_sub_clip h]
  rcases le_total y lo with hlo | hlo
  · have hyhi := hlo.trans h
    have hc : clip lo hi y = lo := by rw [clip, min_eq_right hyhi, max_eq_left hlo]
    rw [hc, abs_of_nonpos (sub_nonpos.mpr hlo), min_eq_left hyhi, min_eq_left hlo]
    constructor <;> ring
  · rcases le_total y hi with hhi | hhi
    · have hc : clip lo hi y = y := by rw [clip, min_eq_right hhi, max_eq_right hlo]
      rw [hc, sub_self, abs_zero, min_eq_left hhi, min_eq_right hlo]
      constructor <;> ring
    · have hc : clip lo hi y = hi := by rw [clip, min_eq_left hhi, max_eq_right h]
      rw [hc, abs_of_nonneg (sub_nonneg.mpr hhi), min_eq_right hhi, min_eq_right (h.trans hhi)]
      constructor <;> ring

private theorem endpointUpdate_two_threshold (Q : Payoff₂) (x : Score₂) (j : Fin 2) :
    endpointUpdate Q x j =
      x 1 + (Q 0 j + min (signed x) (Q 1 j - Q 0 j)) := by
  have h₀ : x 1 + (Q 0 j + signed x) = x 0 + Q 0 j := by
    unfold signed
    ring
  have h₁ : x 1 + (Q 0 j + (Q 1 j - Q 0 j)) = x 1 + Q 1 j := by ring
  rw [endpointUpdate_two, add_min_left (Q 0 j), add_min_left (x 1), h₀, h₁]

/-- Both sign formulas hold at equality of the thresholds. The centered
increment uses distance to the actual closed interval. -/
theorem normalForm (Q : Payoff₂) (x : Score₂) :
    (beta Q ≤ alpha Q →
      signed (endpointUpdate Q x) = clip (min (alpha Q) (beta Q))
        (max (alpha Q) (beta Q)) (signed x) + Q 0 0 - Q 1 1) ∧
    (alpha Q ≤ beta Q →
      signed (endpointUpdate Q x) = Q 1 0 - Q 0 1 -
        clip (min (alpha Q) (beta Q)) (max (alpha Q) (beta Q)) (signed x)) ∧
    center (endpointUpdate Q x) - center x =
      tau Q - Metric.infDist (signed x) (zeroPenaltyInterval Q) / 2 := by
  have h₀ := endpointUpdate_two_threshold Q x 0
  have h₁ := endpointUpdate_two_threshold Q x 1
  change endpointUpdate Q x 0 = x 1 + (Q 0 0 + min (signed x) (alpha Q)) at h₀
  change endpointUpdate Q x 1 = x 1 + (Q 0 1 + min (signed x) (beta Q)) at h₁
  have hy : signed (endpointUpdate Q x) =
      Q 0 0 - Q 0 1 + (min (signed x) (alpha Q) - min (signed x) (beta Q)) := by
    simp only [signed, h₀, h₁]
    ring
  have hh : center (endpointUpdate Q x) - center x =
      (Q 0 0 + Q 0 1 + (min (signed x) (alpha Q) + min (signed x) (beta Q) - signed x)) / 2 := by
    simp only [center, h₀, h₁, signed]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [min_eq_right h, max_eq_left h]
    have ht := (orderedThresholds h (signed x)).1
    have hb : beta Q = Q 1 1 - Q 0 1 := rfl
    linarith only [hy, ht, hb]
  · intro h
    rw [min_eq_left h, max_eq_right h]
    have ht := (orderedThresholds h (signed x)).1
    have ha : alpha Q = Q 1 0 - Q 0 0 := rfl
    linarith only [hy, ht, ha]
  · unfold tau zeroPenaltyInterval
    rcases le_total (beta Q) (alpha Q) with h | h
    · have hdiag : Q 0 0 + Q 1 1 ≤ Q 0 1 + Q 1 0 := by
        unfold alpha beta at h
        linarith only [h]
      rw [min_eq_right h, max_eq_left h, min_eq_left hdiag]
      have ht := (orderedThresholds h (signed x)).2
      have hb : beta Q = Q 1 1 - Q 0 1 := rfl
      linarith only [hh, ht, hb]
    · have hcross : Q 0 1 + Q 1 0 ≤ Q 0 0 + Q 1 1 := by
        unfold alpha beta at h
        linarith only [h]
      rw [min_eq_left h, max_eq_right h, min_eq_right hcross]
      have ht := (orderedThresholds h (signed x)).2
      have ha : alpha Q = Q 1 0 - Q 0 0 := rfl
      linarith only [hh, ht, ha]

/-- The closed interval contains precisely the inputs with zero penalty. -/
theorem zeroPenalty_iff (Q : Payoff₂) (y : ℝ) :
    Metric.infDist y (zeroPenaltyInterval Q) = 0 ↔ y ∈ zeroPenaltyInterval Q := by
  let lo := min (alpha Q) (beta Q)
  let hi := max (alpha Q) (beta Q)
  have h : lo ≤ hi := (min_le_left _ _).trans (le_max_left _ _)
  change Metric.infDist y (Set.Icc lo hi) = 0 ↔ y ∈ Set.Icc lo hi
  rw [infDist_Icc_eq_abs_sub_clip h, abs_eq_zero, sub_eq_zero]
  constructor
  · intro hy
    rw [hy]
    exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩
  · intro hy
    exact (show clip lo hi y = y by rw [clip, min_eq_right hy.2, max_eq_right hy.1]).symm

/-- The signed update and centered reward of the actual closing product. -/
theorem closingProduct_normalForm {E : Type*} (M : E → Payoff) (marked : E → Bool)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (reward : ℝ) (pre : List E) (f : E) (hf : marked f = true) (x : Score₂) :
    let Q := reduce (closingProduct (rewardMatrices M marked reward) pre f)
    let out := retain (endpointScores (rewardMatrices M marked reward) (embed x) (pre ++ [f]))
    (beta Q ≤ alpha Q →
      signed out = clip (min (alpha Q) (beta Q)) (max (alpha Q) (beta Q)) (signed x) +
        Q 0 0 - Q 1 1) ∧
    (alpha Q ≤ beta Q →
      signed out = Q 1 0 - Q 0 1 -
        clip (min (alpha Q) (beta Q)) (max (alpha Q) (beta Q)) (signed x)) ∧
    center out - center x = tau Q - Metric.infDist (signed x) (zeroPenaltyInterval Q) / 2 ∧
    signed out ∈ Set.Icc (-2 : ℝ) 2 := by
  dsimp only
  have hbound := rewardedClosing_signed_mem M marked hreturn reward pre f hf (embed x)
  have hcols := originalClosingProduct_markedColumns M marked hreturn reward pre f hf
  rw [endpointScores_closingProduct, endpointUpdate_embed hcols, retain_embed] at hbound ⊢
  obtain ⟨hpos, hneg, hcenter⟩ := normalForm
    (reduce (closingProduct (rewardMatrices M marked reward) pre f)) x
  exact ⟨hpos, hneg, hcenter, hbound⟩

/-- The two loops and the two-edge cycle exhaust the simple cycles. -/
def cycleMean₂ (Q : Payoff₂) : ℝ :=
  min (Q 0 0) (min (Q 1 1) ((Q 0 1 + Q 1 0) / 2))

private theorem cycleMean₂_eigenvector (Q : Payoff₂) :
    ∃ v : Score₂, endpointUpdate Q v = fun i => v i + cycleMean₂ Q := by
  let rate := cycleMean₂ Q
  have ha : rate ≤ Q 0 0 := min_le_left _ _
  have hd : rate ≤ Q 1 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hx : rate ≤ (Q 0 1 + Q 1 0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  change ∃ v : Score₂, endpointUpdate Q v = fun i => v i + rate
  have hat : rate = Q 0 0 ∨ rate = Q 1 1 ∨ rate = (Q 0 1 + Q 1 0) / 2 := by
    by_cases h : Q 0 0 ≤ min (Q 1 1) ((Q 0 1 + Q 1 0) / 2)
    · exact Or.inl (min_eq_left h)
    · have he : rate = min (Q 1 1) ((Q 0 1 + Q 1 0) / 2) :=
        min_eq_right (le_of_not_ge h)
      rcases le_total (Q 1 1) ((Q 0 1 + Q 1 0) / 2) with h' | h'
      · exact Or.inr (Or.inl (he.trans (min_eq_left h')))
      · exact Or.inr (Or.inr (he.trans (min_eq_right h')))
  have hfirst (ht : rate = Q 0 0 ∨ rate = (Q 0 1 + Q 1 0) / 2) :
      ∃ v : Score₂, endpointUpdate Q v = fun i => v i + rate := by
    refine ⟨![0, Q 0 1 - rate], ?_⟩
    funext j
    rw [endpointUpdate_two]
    fin_cases j
    · change min (0 + Q 0 0) (Q 0 1 - rate + Q 1 0) = 0 + rate
      simp only [zero_add]
      rcases ht with ht | ht
      · rw [min_eq_left (by linarith only [hx, ht]), ← ht]
      · rw [min_eq_right (by linarith only [ha, ht])]
        linarith only [ht]
    · change min (0 + Q 0 1) (Q 0 1 - rate + Q 1 1) = Q 0 1 - rate + rate
      rw [min_eq_left (by linarith only [hd])]
      ring
  rcases hat with ht | ht | ht
  · exact hfirst (Or.inl ht)
  · refine ⟨![Q 1 0 - rate, 0], ?_⟩
    funext j
    rw [endpointUpdate_two]
    fin_cases j
    · change min (Q 1 0 - rate + Q 0 0) (0 + Q 1 0) = Q 1 0 - rate + rate
      rw [min_eq_right (by linarith only [ha])]
      ring
    · change min (Q 1 0 - rate + Q 0 1) (0 + Q 1 1) = 0 + rate
      simp only [zero_add]
      rw [min_eq_right (by linarith only [hx, ht]), ← ht]
  · exact hfirst (Or.inr ht)

/-- The eight simple-cycle means of the complete three-state graph. -/
def cycleMean₃ (A : Payoff) : ℝ :=
  min (min (A 0 0) (min (A 1 1) (A 2 2)))
    (min (min ((A 0 1 + A 1 0) / 2) (min ((A 0 2 + A 2 0) / 2) ((A 1 2 + A 2 1) / 2)))
      (min ((A 0 1 + A 1 2 + A 2 0) / 3) ((A 0 2 + A 2 1 + A 1 0) / 3)))

private theorem predecessor_has_cycle :
    ∀ p₀ p₁ p₂ : Fin 3,
      p₀ = 0 ∨ p₁ = 1 ∨ p₂ = 2 ∨
      (p₀ = 1 ∧ p₁ = 0) ∨ (p₀ = 2 ∧ p₂ = 0) ∨ (p₁ = 2 ∧ p₂ = 1) ∨
      (p₀ = 2 ∧ p₁ = 0 ∧ p₂ = 1) ∨ (p₀ = 1 ∧ p₁ = 2 ∧ p₂ = 0) := by
  decide

private theorem cycleMean₃_of_eigenvector (A : Payoff) (v : Score) (rate : ℝ)
    (hv : endpointUpdate A v = fun i => v i + rate) : cycleMean₃ A = rate := by
  have hle (i j : Fin 3) : v j + rate ≤ v i + A i j := by
    calc
      v j + rate = endpointUpdate A v j := (congrFun hv j).symm
      _ ≤ v i + A i j := endpointUpdate_le A v i j
  have htight (j : Fin 3) : ∃ i, v j + rate = v i + A i j := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3))
      (fun i => v i + A i j)
    change endpointUpdate A v j = v i + A i j at hi
    rw [hv] at hi
    exact ⟨i, hi⟩
  apply le_antisymm
  · obtain ⟨p₀, h₀⟩ := htight 0
    obtain ⟨p₁, h₁⟩ := htight 1
    obtain ⟨p₂, h₂⟩ := htight 2
    simp only [cycleMean₃, min_le_iff]
    rcases predecessor_has_cycle p₀ p₁ p₂ with
      h | h | h | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · rw [h] at h₀
      exact Or.inl (Or.inl (by linarith only [h₀]))
    · rw [h] at h₁
      exact Or.inl (Or.inr (Or.inl (by linarith only [h₁])))
    · rw [h] at h₂
      exact Or.inl (Or.inr (Or.inr (by linarith only [h₂])))
    · rw [ha] at h₀
      rw [hb] at h₁
      exact Or.inr (Or.inl (Or.inl (by linarith only [h₀, h₁])))
    · rw [ha] at h₀
      rw [hb] at h₂
      exact Or.inr (Or.inl (Or.inr (Or.inl (by linarith only [h₀, h₂]))))
    · rw [ha] at h₁
      rw [hb] at h₂
      exact Or.inr (Or.inl (Or.inr (Or.inr (by linarith only [h₁, h₂]))))
    · rw [ha] at h₀
      rw [hb] at h₁
      rw [hc] at h₂
      exact Or.inr (Or.inr (Or.inl (by linarith only [h₀, h₁, h₂])))
    · rw [ha] at h₀
      rw [hb] at h₁
      rw [hc] at h₂
      exact Or.inr (Or.inr (Or.inr (by linarith only [h₀, h₁, h₂])))
  · simp only [cycleMean₃, le_min_iff]
    exact ⟨⟨by linarith only [hle 0 0], by linarith only [hle 1 1], by linarith only [hle 2 2]⟩,
      ⟨by linarith only [hle 0 1, hle 1 0], by linarith only [hle 0 2, hle 2 0],
        by linarith only [hle 1 2, hle 2 1]⟩,
      ⟨by linarith only [hle 0 1, hle 1 2, hle 2 0],
        by linarith only [hle 0 2, hle 2 1, hle 1 0]⟩⟩

private theorem embed_add_const (x : Score₂) (d : ℝ) :
    embed (fun i => x i + d) = fun j => embed x j + d := by
  funext j
  fin_cases j
  · exact (min_add_right _ _ _).symm
  · rfl
  · rfl

/-- The original complete three-state product and its reduction have the
same minimum cycle mean. An eigenvector of the reduction lifts to the original. -/
theorem cycleMean_reduce {A : Payoff} (hA : MarkedColumns A) :
    cycleMean₃ A = cycleMean₂ (reduce A) := by
  obtain ⟨v, hv⟩ := cycleMean₂_eigenvector (reduce A)
  apply cycleMean₃_of_eigenvector A (embed v)
  rw [endpointUpdate_embed hA, hv, embed_add_const]

/-- The reduced free-endpoint payoff after `n` copies of one whole product. -/
def periodPay (Q : Payoff₂) (n : ℕ) : ℝ :=
  matrixMinimum (fun _ : Unit => Q) (List.replicate n ())

private theorem periodScores_eigen (Q : Payoff₂) (v : Score₂) (rate : ℝ)
    (hv : endpointUpdate Q v = fun i => v i + rate) (n : ℕ) :
    endpointScores (fun _ : Unit => Q) v (List.replicate n ()) =
      fun j => v j + rate * (n : ℝ) := by
  induction n with
  | zero => simp [endpointScores]
  | succ n ih =>
    rw [List.replicate_succ]
    change endpointScores (fun _ : Unit => Q) (endpointUpdate Q v) (List.replicate n ()) = _
    rw [hv, Q61TightWalkPayoff.endpointScores_add_const, ih]
    funext j
    simp only [Nat.cast_succ]
    ring

private theorem periodPay_bounds (Q : Payoff₂) :
    ∃ C : ℝ, ∀ n : ℕ, cycleMean₂ Q * (n : ℝ) + C ≤ periodPay Q n ∧
      periodPay Q n ≤ cycleMean₂ Q * (n : ℝ) := by
  obtain ⟨v, hv⟩ := cycleMean₂_eigenvector Q
  let low := min (v 0) (v 1)
  let high := max (v 0) (v 1)
  refine ⟨low - high, fun n => ?_⟩
  have hvhigh (i : Fin 2) : v i ≤ high := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hvlow (i : Fin 2) : low ≤ v i := by
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  let A := fun _ : Unit => Q
  let w := List.replicate n ()
  have hl := Q61TightWalkPayoff.endpointScores_mono A w
    (show (fun i => v i + (-high)) ≤ (fun _ => (0 : ℝ)) from
      fun i => by linarith only [hvhigh i])
  have hu := Q61TightWalkPayoff.endpointScores_mono A w
    (show (fun _ => (0 : ℝ)) ≤ (fun i => v i + (-low)) from
      fun i => by linarith only [hvlow i])
  change endpointScores A (fun i => v i + (-high)) w ≤
    endpointScores A (fun _ => 0) w at hl
  change endpointScores A (fun _ => 0) w ≤
    endpointScores A (fun i => v i + (-low)) w at hu
  have hperiod : endpointScores A v w = fun i => v i + cycleMean₂ Q * (n : ℝ) :=
    periodScores_eigen Q v (cycleMean₂ Q) hv n
  rw [Q61TightWalkPayoff.endpointScores_add_const, hperiod] at hl hu
  have hl' := min_le_min (hl 0) (hl 1)
  have hu' := min_le_min (hu 0) (hu 1)
  simp only [← min_add_right] at hl' hu'
  change min (v 0) (v 1) + cycleMean₂ Q * (n : ℝ) + (-high) ≤ _ at hl'
  change _ ≤ min (v 0) (v 1) + cycleMean₂ Q * (n : ℝ) + (-low) at hu'
  have hm : periodPay Q n = min (endpointScores A (fun _ => 0) w 0)
      (endpointScores A (fun _ => 0) w 1) := by
    rw [periodPay, matrixMinimum_eq_inf, inf_two]
  rw [hm]
  change cycleMean₂ Q * (n : ℝ) + (min (v 0) (v 1) - high) ≤ _ ∧ _
  change _ ≤ min (v 0) (v 1) + cycleMean₂ Q * (n : ℝ) + (-min (v 0) (v 1)) at hu'
  exact ⟨by linarith only [hl'], by linarith only [hu']⟩

theorem periodPay_tendsto (Q : Payoff₂) :
    Tendsto (fun n : ℕ => periodPay Q n / (n : ℝ)) atTop (𝓝 (cycleMean₂ Q)) := by
  obtain ⟨C, hC⟩ := periodPay_bounds Q
  have hlo : Tendsto (fun n : ℕ => cycleMean₂ Q + C / (n : ℝ)) atTop (𝓝 (cycleMean₂ Q)) := by
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat C).const_add (cycleMean₂ Q)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
    have h := div_le_div_of_nonneg_right (hC n).1 hp.le
    simpa only [add_div, mul_div_cancel_right₀ _ hp.ne'] using h
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
    have h := div_le_div_of_nonneg_right (hC n).2 hp.le
    simpa only [mul_div_cancel_right₀ _ hp.ne'] using h

section Physical

variable {V E : Type*} {G : EdgeGraph V E} {P : V}

/-- Repeat a legal physical return at its actual phase. -/
def repeatWalk (w : G.Walk P P) : ℕ → G.Walk P P
  | 0 => .nil
  | n + 1 => w.append (repeatWalk w n)

theorem repeatWalk_length (w : G.Walk P P) (n : ℕ) :
    (repeatWalk w n).length = n * w.length := by
  induction n with
  | zero => simp [repeatWalk]
  | succ n ih =>
    rw [repeatWalk, EdgeGraph.Walk.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem capped_append {marked : E → Bool} {D : ℕ} {u v : List E}
    (hu : CappedBody marked D u) (hv : CappedBody marked D v) :
    CappedBody marked D (u ++ v) := by
  induction hv with
  | nil => simpa only [List.append_nil] using hu
  | snoc _ hlast hlen ih =>
    simpa only [List.append_assoc] using CappedBody.snoc ih hlast hlen

theorem repeatWalk_capped {marked : E → Bool} {D : ℕ} {w : G.Walk P P}
    (hw : CappedBody marked D w.edges) (n : ℕ) :
    CappedBody marked D (repeatWalk w n).edges := by
  induction n with
  | zero => exact CappedBody.nil
  | succ n ih =>
    rw [repeatWalk, EdgeGraph.Walk.edges_append]
    exact capped_append hw ih

private theorem capped_ends {marked : E → Bool} {D : ℕ} {u : List E}
    (hu : CappedBody marked D u) (hn : u ≠ []) :
    ∃ pre f, u = pre ++ [f] ∧ marked f = true := by
  cases hu with
  | nil => exact (hn rfl).elim
  | @snoc a b _ hlast _ =>
    obtain ⟨pre, f, rfl, _, hf⟩ := hlast
    exact ⟨a ++ pre, f, (List.append_assoc a pre [f]).symm, hf⟩

private theorem endpointScores_repeatWalk (A : E → Payoff) (w : G.Walk P P)
    {pre : List E} {f : E} (hw : w.edges = pre ++ [f]) (hf : MarkedColumns (A f))
    (n : ℕ) (x : Score₂) :
    endpointScores A (embed x) (repeatWalk w n).edges =
      embed (endpointScores (fun _ : Unit => reduce (closingProduct A pre f)) x
        (List.replicate n ())) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [repeatWalk, EdgeGraph.Walk.edges_append, scores_append, hw,
      endpointScores_closingProduct, endpointUpdate_embed (closingProduct_markedColumns A pre f hf),
      ih, List.replicate_succ]
    rfl

/-- The free-endpoint payoff of every actual repetition, including zero copies. -/
theorem matrixMinimum_repeatWalk (A : E → Payoff) (w : G.Walk P P)
    {pre : List E} {f : E} (hw : w.edges = pre ++ [f]) (hf : MarkedColumns (A f))
    (n : ℕ) :
    matrixMinimum A (repeatWalk w n).edges = periodPay (reduce (closingProduct A pre f)) n := by
  rw [periodPay, matrixMinimum_eq_inf, matrixMinimum_eq_inf, ← embed_zero,
    endpointScores_repeatWalk A w hw hf, inf_embed, inf_two]

theorem repeatWalk_rate_tendsto (A : E → Payoff) (w : G.Walk P P)
    {pre : List E} {f : E} (hw : w.edges = pre ++ [f]) (hf : MarkedColumns (A f)) :
    Tendsto (fun n : ℕ => matrixMinimum A (repeatWalk w n).edges /
        ((repeatWalk w n).length : ℝ)) atTop
      (𝓝 (cycleMean₂ (reduce (closingProduct A pre f)) / (w.length : ℝ))) := by
  have ht := (periodPay_tendsto (reduce (closingProduct A pre f))).div_const (w.length : ℝ)
  simpa only [div_div, repeatWalk_length, Nat.cast_mul, matrixMinimum_repeatWalk A w hw hf] using ht

/-- Periodic cycle means with the original legal walks and physical durations. -/
def cappedCycleRates (D : ℕ) (A : E → Payoff) (marked : E → Bool)
    (G : EdgeGraph V E) (P : V) : Set ℝ :=
  {r | ∃ (w : G.Walk P P) (pre : List E) (f : E),
    0 < w.length ∧ CappedBody marked D w.edges ∧ w.edges = pre ++ [f] ∧ marked f = true ∧
    r = cycleMean₂ (reduce (closingProduct A pre f)) / (w.length : ℝ)}

/-- The cap theorem's physical rates and the reduced periodic rates have the
same upper bounds. The comparison back uses physically legal capped repetitions. -/
theorem upperBounds_cappedCycleRates (D : ℕ) (M : E → Payoff) (marked : E → Bool)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (reward : ℝ) :
    upperBounds (cappedCycleRates D (rewardMatrices M marked reward) marked G P) =
      upperBounds (cappedRates D (rewardMatrices M marked reward) marked G P) := by
  let A := rewardMatrices M marked reward
  ext b
  constructor
  · intro hb r hr
    obtain ⟨w, hlen, hcap, rfl⟩ := hr
    have hn : w.edges ≠ [] := by
      intro hz
      have he := w.edges_length
      rw [hz] at he
      exact (Nat.ne_of_gt hlen) he.symm
    obtain ⟨pre, f, hw, hf⟩ := capped_ends hcap hn
    have hcols := originalMark_columns hreturn reward hf
    have hpay := matrixMinimum_repeatWalk A w hw hcols 1
    have hrep : (repeatWalk w 1).edges = w.edges := by
      simp [repeatWalk, EdgeGraph.Walk.edges_append, EdgeGraph.Walk.edges]
    rw [hrep] at hpay
    obtain ⟨_, hbnd⟩ := periodPay_bounds (reduce (closingProduct A pre f))
    have hb₁ := (hbnd 1).2
    rw [Nat.cast_one, mul_one] at hb₁
    exact (div_le_div_of_nonneg_right (hpay.le.trans hb₁) (Nat.cast_nonneg _)).trans
      (hb (show cycleMean₂ (reduce (closingProduct A pre f)) / (w.length : ℝ) ∈
        cappedCycleRates D A marked G P from ⟨w, pre, f, hlen, hcap, hw, hf, rfl⟩))
  · intro hb r hr
    obtain ⟨w, pre, f, hlen, hcap, hw, hf, rfl⟩ := hr
    have hcols := originalMark_columns hreturn reward hf
    apply le_of_tendsto (repeatWalk_rate_tendsto A w hw hcols)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hlen' : 0 < (repeatWalk w n).length := by
      rw [repeatWalk_length]
      exact Nat.mul_pos (show 0 < n from hn) hlen
    exact hb (show matrixMinimum A (repeatWalk w n).edges / ((repeatWalk w n).length : ℝ) ∈
      cappedRates D A marked G P from ⟨repeatWalk w n, hlen', repeatWalk_capped hcap n, rfl⟩)

/-- The cycle-mean expression for the value once the cap identifies it with
the least upper bound of the original physical rates. -/
theorem cappedCycleRates_isLUB (D : ℕ) (M : E → Payoff) (marked : E → Bool)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (reward value : ℝ)
    (hvalue : IsLUB (cappedRates D (rewardMatrices M marked reward) marked G P) value) :
    IsLUB (cappedCycleRates D (rewardMatrices M marked reward) marked G P) value := by
  change IsLeast (upperBounds (cappedCycleRates D (rewardMatrices M marked reward) marked G P))
    value
  rw [upperBounds_cappedCycleRates D M marked hreturn reward]
  exact hvalue

end Physical

end

end Q61ExactMarkedTwoState
