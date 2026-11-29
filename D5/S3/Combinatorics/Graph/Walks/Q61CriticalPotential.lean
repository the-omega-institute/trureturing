/- GID: D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61CriticalPotential
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Critical min-plus dual, physical horizon bounds and compact tight uncut paths. -/
import D5.S3.Combinatorics.Graph.Walks.Q61ExactMarkedTwoState
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Lipschitz

/-! The critical Bellman subsolution for physical marked returns.
The scores are those of the two retained endpoints, in play order. -/

namespace Q61CriticalPotential

open Maths MeyerovitchYoungQ61Complete Q61AssignmentGuards
open Q61ExactMarkedTwoState Q61FiniteIntermarkCap Q61MarkedReturnPayoff
open Q61ApproximateReturnStability Q61QuadraticReturnBound
open Set Filter
open scoped Topology

noncomputable section

variable {S : Type*}

def strip (R : ℝ) : Set ℝ := Icc (-R) R

def centeredScore (x : ℝ) : Score₂ := ![x / 2, -(x / 2)]

def wordPhase (A : S → Payoff₂) (x : ℝ) (w : List S) : ℝ :=
  signed (endpointScores A (centeredScore x) w)

def wordGain (A : S → Payoff₂) (x : ℝ) (w : List S) : ℝ :=
  center (endpointScores A (centeredScore x) w)

def duration (ell : S → ℝ) (w : List S) : ℝ := (w.map ell).sum

def excess (A : S → Payoff₂) (ell : S → ℝ) (c x : ℝ) (w : List S) : ℝ :=
  wordGain A x w - c * duration ell w

private theorem duration_append (ell : S → ℝ) (u w : List S) :
    duration ell (u ++ w) = duration ell u + duration ell w := by
  simp [duration, List.sum_append]

@[simp] private theorem duration_singleton (ell : S → ℝ) (s : S) :
    duration ell [s] = ell s := by simp [duration]

@[simp] private theorem wordPhase_nil (A : S → Payoff₂) (x : ℝ) :
    wordPhase A x [] = x := by
  change x / 2 - -(x / 2) = x
  ring

@[simp] private theorem wordGain_nil (A : S → Payoff₂) (x : ℝ) :
    wordGain A x [] = 0 := by
  change (x / 2 + -(x / 2)) / 2 = 0
  ring

@[simp] private theorem excess_nil (A : S → Payoff₂) (ell : S → ℝ) (c x : ℝ) :
    excess A ell c x [] = 0 := by simp [excess, duration]

private theorem centeredScore_zero : centeredScore 0 = fun _ => 0 := by
  funext i
  fin_cases i <;> norm_num [centeredScore]

/-- The centered increment includes the actual clipping penalty. -/
theorem step_gain (A : S → Payoff₂) (s : S) (x : ℝ) :
    wordGain A x [s] = tau (A s) - Metric.infDist x (zeroPenaltyInterval (A s)) / 2 := by
  have hs : signed (centeredScore x) = x := wordPhase_nil A x
  have hc : center (centeredScore x) = 0 := wordGain_nil A x
  have hf := (normalForm (A s) (centeredScore x)).2.2
  simpa only [wordGain, endpointScores, List.foldl_cons, List.foldl_nil, hs, hc, sub_zero]
    using hf

private theorem score_decompose (z : Score₂) :
    z = fun i => centeredScore (signed z) i + center z := by
  funext i
  fin_cases i
  · change z 0 = (z 0 - z 1) / 2 + (z 0 + z 1) / 2
    ring
  · change z 1 = -((z 0 - z 1) / 2) + (z 0 + z 1) / 2
    ring

private theorem word_append (A : S → Payoff₂) (x : ℝ) (u w : List S) :
    wordPhase A x (u ++ w) = wordPhase A (wordPhase A x u) w ∧
    wordGain A x (u ++ w) = wordGain A x u + wordGain A (wordPhase A x u) w := by
  let z := endpointScores A (centeredScore x) u
  have hz : endpointScores A (centeredScore x) (u ++ w) =
      fun i => endpointScores A (centeredScore (wordPhase A x u)) w i + wordGain A x u := by
    change endpointScores A (centeredScore x) (u ++ w) =
      fun i => endpointScores A (centeredScore (signed z)) w i + center z
    rw [show endpointScores A (centeredScore x) (u ++ w) = endpointScores A z w by
      simp only [endpointScores, List.foldl_append, z]]
    calc
      endpointScores A z w =
          endpointScores A (fun i => centeredScore (signed z) i + center z) w :=
        congrArg (fun y => endpointScores A y w) (score_decompose z)
      _ = _ := Q61TightWalkPayoff.endpointScores_add_const _ _ _ _
  constructor
  · change signed (endpointScores A (centeredScore x) (u ++ w)) =
      signed (endpointScores A (centeredScore (wordPhase A x u)) w)
    rw [hz]
    simp only [signed]
    ring
  · change Q61ExactMarkedTwoState.center (endpointScores A (centeredScore x) (u ++ w)) =
      wordGain A x u +
        Q61ExactMarkedTwoState.center (endpointScores A (centeredScore (wordPhase A x u)) w)
    rw [hz]
    simp only [Q61ExactMarkedTwoState.center]
    ring

private theorem excess_append (A : S → Payoff₂) (ell : S → ℝ) (c x : ℝ)
    (u w : List S) :
    excess A ell c x (u ++ w) =
      excess A ell c x u + excess A ell c (wordPhase A x u) w := by
  unfold excess
  rw [duration_append, (word_append A x u w).2]
  ring

private theorem wordPhase_mem (A : S → Payoff₂) {R x : ℝ}
    (hinv : ∀ s, MapsTo (fun x => wordPhase A x [s]) (strip R) (strip R))
    (hx : x ∈ strip R) (w : List S) : wordPhase A x w ∈ strip R := by
  induction w generalizing x with
  | nil => simpa using hx
  | cons s w ih =>
    rw [show s :: w = [s] ++ w from rfl, (word_append A x [s] w).1]
    exact ih (hinv s hx)

private theorem coord_abs (A : S → Payoff₂) (w : List S) (x y : ℝ) (i : Fin 2) :
    |endpointScores A (centeredScore x) w i - endpointScores A (centeredScore y) w i| ≤
      |x - y| / 2 := by
  apply endpointScores_abs_sub_le
  intro j
  fin_cases j
  · change |x / 2 - y / 2| ≤ |x - y| / 2
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] <;> exact le_rfl
  · change |-(x / 2) - -(y / 2)| ≤ |x - y| / 2
    rw [show -(x / 2) - -(y / 2) = -((x - y) / 2) by ring,
      abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] <;> exact le_rfl

theorem wordGain_half_lipschitz (A : S → Payoff₂) (w : List S) (x y : ℝ) :
    |wordGain A x w - wordGain A y w| ≤ |x - y| / 2 := by
  have h₀ := abs_le.mp (coord_abs A w x y 0)
  have h₁ := abs_le.mp (coord_abs A w x y 1)
  unfold wordGain Q61ExactMarkedTwoState.center
  exact abs_le.mpr ⟨by linarith only [h₀.1, h₁.1], by linarith only [h₀.2, h₁.2]⟩

private theorem matrixMinimum_eq_min (A : S → Payoff₂) (w : List S) :
    matrixMinimum A w =
      min (endpointScores A (fun _ => 0) w 0) (endpointScores A (fun _ => 0) w 1) := by
  let z := endpointScores A (fun _ => 0) w
  rw [matrixMinimum_eq_inf]
  change Finset.univ.inf' Finset.univ_nonempty z = min (z 0) (z 1)
  apply le_antisymm
  · exact le_min (Finset.inf'_le z (Finset.mem_univ 0))
      (Finset.inf'_le z (Finset.mem_univ 1))
  · apply Finset.le_inf' Finset.univ_nonempty _
    intro i _
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

private theorem payoff_nil (A : S → Payoff₂) : matrixMinimum A [] = 0 := by
  rw [matrixMinimum_eq_min]
  change min (0 : ℝ) 0 = 0
  exact min_self _

private theorem gain_zero (A : S → Payoff₂) (w : List S) :
    wordGain A 0 w = matrixMinimum A w + |wordPhase A 0 w| / 2 := by
  unfold wordGain wordPhase
  rw [centeredScore_zero, matrixMinimum_eq_min]
  exact center_eq_free_add_abs _

/-- The virtual start costs at most half its signed displacement. The final
free-endpoint correction is half the absolute signed terminal score. -/
theorem virtual_start_error (A : S → Payoff₂) {R : ℝ}
    (hinv : ∀ s, MapsTo (fun x => wordPhase A x [s]) (strip R) (strip R))
    (hR : 0 ≤ R) (x : ℝ) (w : List S) :
    matrixMinimum A w - |x| / 2 ≤ wordGain A x w ∧
      wordGain A x w ≤ matrixMinimum A w + (R + |x|) / 2 := by
  have hz : (0 : ℝ) ∈ strip R := ⟨neg_nonpos.mpr hR, hR⟩
  have hf : |wordPhase A 0 w| ≤ R := abs_le.mpr (wordPhase_mem A hinv hz w)
  have hl := abs_le.mp (wordGain_half_lipschitz A w x 0)
  rw [sub_zero] at hl
  have he := gain_zero A w
  exact ⟨by linarith only [hl.1, he, abs_nonneg (wordPhase A 0 w)],
    by linarith only [hl.2, he, hf]⟩

def potential (A : S → Payoff₂) (ell : S → ℝ) (c x : ℝ) : ℝ :=
  sSup (range (excess A ell c x))

def Subsolution (A : S → Payoff₂) (ell : S → ℝ) (R c : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ s x, x ∈ strip R →
    wordGain A x [s] + h (wordPhase A x [s]) ≤ c * ell s + h x

theorem potential_spec (A : S → Payoff₂) (ell : S → ℝ) {R c : ℝ}
    (hinv : ∀ s, MapsTo (fun x => wordPhase A x [s]) (strip R) (strip R))
    (hR : 0 ≤ R) (hc : ∀ w, matrixMinimum A w ≤ c * duration ell w) :
    (∀ x ∈ strip R, 0 ≤ potential A ell c x ∧ potential A ell c x ≤ R) ∧
      LipschitzWith (1 / 2) (potential A ell c) ∧
      Subsolution A ell R c (potential A ell c) := by
  have hbound (x : ℝ) (w : List S) : excess A ell c x w ≤ (R + |x|) / 2 := by
    unfold excess
    linarith only [(virtual_start_error A hinv hR x w).2, hc w]
  have hbdd (x : ℝ) : BddAbove (range (excess A ell c x)) := by
    refine ⟨(R + |x|) / 2, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hbound x w
  have hle (x : ℝ) (w : List S) : excess A ell c x w ≤ potential A ell c x :=
    le_csSup (hbdd x) (mem_range_self w)
  have hsup (x B : ℝ) (hB : ∀ w, excess A ell c x w ≤ B) : potential A ell c x ≤ B := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨w, rfl⟩
    exact hB w
  have hlip (x y : ℝ) : potential A ell c x ≤ potential A ell c y + |x - y| / 2 := by
    apply hsup
    intro w
    have he := (abs_le.mp (wordGain_half_lipschitz A w x y)).2
    have hw := hle y w
    unfold excess at hw ⊢
    linarith only [he, hw]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨by simpa using hle x [], (hsup x _ (hbound x)).trans ?_⟩
    have ha : |x| ≤ R := abs_le.mpr hx
    linarith only [ha]
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have hxy := hlip x y
    have hyx := hlip y x
    rw [abs_sub_comm y x] at hyx
    simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact abs_le.mpr ⟨by linarith only [hyx], by linarith only [hxy]⟩
  · intro s x _
    have hb : potential A ell c (wordPhase A x [s]) ≤
        potential A ell c x - excess A ell c x [s] := by
      apply hsup
      intro w
      have hw := hle x ([s] ++ w)
      rw [excess_append] at hw
      linarith only [hw]
    simp only [excess, duration_singleton] at hb
    linarith only [hb]

private theorem telescope {A : S → Payoff₂} {ell : S → ℝ} {R c : ℝ} {h : ℝ → ℝ}
    (hsub : Subsolution A ell R c h)
    (hinv : ∀ s, MapsTo (fun x => wordPhase A x [s]) (strip R) (strip R))
    {x : ℝ} (hx : x ∈ strip R) (w : List S) :
    excess A ell c x w ≤ h x - h (wordPhase A x w) := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [show s :: w = [s] ++ w from rfl, excess_append, (word_append A x [s] w).1]
    have hstep := hsub s x hx
    have htail := ih (hinv s hx)
    simp only [excess, duration_singleton] at htail ⊢
    linarith only [hstep, htail]

/-- Repeating one physical word removes the bounded error from telescoping. -/
theorem payoff_le_of_bounded_subsolution {A : S → Payoff₂} {ell : S → ℝ}
    {R c B : ℝ} {h : ℝ → ℝ} (hR : 0 ≤ R)
    (hinv : ∀ s, MapsTo (fun x => wordPhase A x [s]) (strip R) (strip R))
    (hb : ∀ x ∈ strip R, ∀ y ∈ strip R, h x - h y ≤ B)
    (hsub : Subsolution A ell R c h) (w : List S) :
    matrixMinimum A w ≤ c * duration ell w := by
  have hzero : (0 : ℝ) ∈ strip R := ⟨neg_nonpos.mpr hR, hR⟩
  have hbound (u : List S) : matrixMinimum A u ≤ c * duration ell u + B := by
    have hg := gain_zero A u
    have ht := (telescope hsub hinv hzero u).trans (hb 0 hzero _ (wordPhase_mem A hinv hzero u))
    unfold excess at ht
    linarith only [hg, ht, abs_nonneg (wordPhase A 0 u)]
  let repeatWord : ℕ → List S := Nat.rec [] (fun _ tail => w ++ tail)
  have hrep (n : ℕ) :
      (n : ℝ) * matrixMinimum A w ≤ matrixMinimum A (repeatWord n) ∧
        duration ell (repeatWord n) = (n : ℝ) * duration ell w := by
    induction n with
    | zero => simp [repeatWord, payoff_nil, duration]
    | succ n ih =>
      change (↑(n.succ) : ℝ) * matrixMinimum A w ≤ matrixMinimum A (w ++ repeatWord n) ∧
        duration ell (w ++ repeatWord n) = (↑(n.succ) : ℝ) * duration ell w
      rw [Nat.cast_succ, duration_append, ih.2]
      refine ⟨?_, by ring⟩
      calc
        ((n : ℝ) + 1) * matrixMinimum A w =
            matrixMinimum A w + (n : ℝ) * matrixMinimum A w := by ring
        _ ≤ matrixMinimum A w + matrixMinimum A (repeatWord n) := add_le_add_right ih.1 _
        _ ≤ _ := matrixMinimum_add_le_append A w (repeatWord n)
  by_contra! hbad
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (matrixMinimum A w - c * duration ell w))
  have hlarge := (div_lt_iff₀ (sub_pos.mpr hbad)).mp hn
  have hsmall := (hrep n).1.trans (hbound (repeatWord n))
  rw [(hrep n).2] at hsmall
  have heq : (n : ℝ) * (matrixMinimum A w - c * duration ell w) =
      (n : ℝ) * matrixMinimum A w - c * ((n : ℝ) * duration ell w) := by ring
  linarith only [hlarge, hsmall, heq]

def physicalRates (A : S → Payoff₂) (ell : S → ℝ) : Set ℝ :=
  {r | ∃ w : List S, w ≠ [] ∧ r = matrixMinimum A w / duration ell w}

private theorem duration_pos {ell : S → ℝ} (hell : ∀ s, 0 < ell s)
    {w : List S} (hw : w ≠ []) : 0 < duration ell w := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons s w ih =>
    rw [show s :: w = [s] ++ w from rfl, duration_append, duration_singleton]
    by_cases h : w = []
    · simpa [h, duration] using hell s
    · exact add_pos (hell s) (ih h)

private theorem rates_upper_iff (A : S → Payoff₂) (ell : S → ℝ) {c : ℝ}
    (hell : ∀ s, 0 < ell s) :
    c ∈ upperBounds (physicalRates A ell) ↔
      ∀ w, matrixMinimum A w ≤ c * duration ell w := by
  constructor
  · intro hc w
    by_cases hw : w = []
    · simp [hw, payoff_nil, duration]
    · exact (div_le_iff₀ (duration_pos hell hw)).mp (hc ⟨w, hw, rfl⟩)
  · rintro hc _ ⟨w, hw, rfl⟩
    exact (div_le_iff₀ (duration_pos hell hw)).mpr (hc w)

/-- On the signed strip, a half-Lipschitz potential varies by at most its radius. -/
private theorem potential_oscillation {h : ℝ → ℝ} {R : ℝ} (hlip : LipschitzWith (1 / 2) h)
    {x y : ℝ} (hx : x ∈ strip R) (hy : y ∈ strip R) : h x - h y ≤ R := by
  have hd : |x - y| ≤ 2 * R :=
    abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩
  have hh := (lipschitzWith_iff_dist_le_mul.mp hlip) x y
  simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hh
  linarith only [(abs_le.mp hh).2, hd]

theorem feasible_iff (A : S → Payoff₂) (ell : S → ℝ) {R c : ℝ} (hR : 0 ≤ R)
    (hinv : ∀ s, MapsTo (fun x => wordPhase A x [s]) (strip R) (strip R)) :
    (∃ h : ℝ → ℝ, LipschitzWith (1 / 2) h ∧ Subsolution A ell R c h) ↔
      ∀ w, matrixMinimum A w ≤ c * duration ell w := by
  constructor
  · rintro ⟨h, hlip, hsub⟩ w
    exact payoff_le_of_bounded_subsolution hR hinv
      (fun _ hx _ hy => potential_oscillation hlip hx hy) hsub w
  · intro hc
    obtain ⟨_, hlip, hsub⟩ := potential_spec A ell hinv hR hc
    exact ⟨_, hlip, hsub⟩

/-- The rate set itself determines the attained critical coefficient. -/
theorem critical_dual (A : S → Payoff₂) (ell : S → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hinv : ∀ s, MapsTo (fun x => wordPhase A x [s]) (strip R) (strip R))
    (hell : ∀ s, 0 < ell s) (hne : (physicalRates A ell).Nonempty)
    (hbdd : BddAbove (physicalRates A ell)) :
    IsLeast {c | ∃ h : ℝ → ℝ, LipschitzWith (1 / 2) h ∧ Subsolution A ell R c h}
      (sSup (physicalRates A ell)) := by
  have hV := isLUB_csSup hne hbdd
  refine ⟨(feasible_iff A ell hR hinv).mpr ((rates_upper_iff A ell hell).mp hV.1), ?_⟩
  intro c hc
  exact hV.2 ((rates_upper_iff A ell hell).mpr ((feasible_iff A ell hR hinv).mp hc))

section Uncut

variable {A : S → Payoff₂} {ell : S → ℝ} {R c : ℝ} {h : ℝ → ℝ}

/-- The closed admissible start set for the uncut version of a word. -/
def uncutStarts (A : S → Payoff₂) (R : ℝ) : List S → Set ℝ
  | [] => strip R
  | s :: w => (strip R ∩ zeroPenaltyInterval (A s)) ∩
      (fun x => wordPhase A x [s]) ⁻¹' uncutStarts A R w

private theorem uncut_mem {x : ℝ} {w : List S} (hx : x ∈ uncutStarts A R w) :
    x ∈ strip R := by
  cases w with
  | nil => exact hx
  | cons s w => exact hx.1.1

private theorem uncut_append {x : ℝ} (u w : List S)
    (hx : x ∈ uncutStarts A R (u ++ w)) :
    x ∈ uncutStarts A R u ∧ wordPhase A x u ∈ uncutStarts A R w := by
  induction u generalizing x with
  | nil => exact ⟨uncut_mem hx, by simpa using hx⟩
  | cons s u ih =>
    have hx' : (x ∈ strip R ∩ zeroPenaltyInterval (A s)) ∧
        wordPhase A x [s] ∈ uncutStarts A R (u ++ w) := hx
    obtain ⟨hpre, hpost⟩ := ih hx'.2
    refine ⟨⟨hx'.1, hpre⟩, ?_⟩
    rw [show s :: u = [s] ++ u from rfl, (word_append A x [s] u).1]
    exact hpost

theorem uncut_step_gain {s : S} {x : ℝ} (hx : x ∈ zeroPenaltyInterval (A s)) :
    wordGain A x [s] = tau (A s) := by
  rw [step_gain, (zeroPenalty_iff (A s) x).mpr hx, zero_div, sub_zero]

private theorem continuous_phase (A : S → Payoff₂) (w : List S) :
    Continuous (fun x => wordPhase A x w) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) (f := fun x => wordPhase A x w) ?_).continuous
  intro x y
  have h₀ := abs_le.mp (coord_abs A w x y 0)
  have h₁ := abs_le.mp (coord_abs A w x y 1)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, wordPhase, signed]
  exact abs_le.mpr ⟨by linarith only [h₀.1, h₁.2], by linarith only [h₀.2, h₁.1]⟩

private theorem continuous_gain (A : S → Payoff₂) (w : List S) :
    Continuous (fun x => wordGain A x w) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1 / 2) (f := fun x => wordGain A x w) ?_).continuous
  intro x y
  simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  linarith only [wordGain_half_lipschitz A w x y]

private theorem closed_uncut (A : S → Payoff₂) (R : ℝ) (w : List S) :
    IsClosed (uncutStarts A R w) := by
  induction w with
  | nil => exact isClosed_Icc
  | cons s w ih =>
    exact (isClosed_Icc.inter isClosed_Icc).inter (ih.preimage (continuous_phase A [s]))

def slack (A : S → Payoff₂) (ell : S → ℝ) (c : ℝ) (h : ℝ → ℝ) (x : ℝ)
    (w : List S) : ℝ :=
  h x - h (wordPhase A x w) - excess A ell c x w

private theorem slack_append (A : S → Payoff₂) (ell : S → ℝ) (c : ℝ) (h : ℝ → ℝ)
    (x : ℝ) (u w : List S) :
    slack A ell c h x (u ++ w) =
      slack A ell c h x u + slack A ell c h (wordPhase A x u) w := by
  unfold slack
  rw [(word_append A x u w).1, excess_append]
  ring

private theorem continuous_slack (hh : Continuous h) (w : List S) :
    Continuous (fun x => slack A ell c h x w) := by
  unfold slack excess
  exact (hh.sub (hh.comp (continuous_phase A w))).sub
    ((continuous_gain A w).sub continuous_const)

/-- Arbitrarily long uncut words approach the target coefficient in
physical time. This is the approximation property used when the uncut
asymptotic value equals the physical value. -/
def NearOptimalUncut (A : S → Payoff₂) (ell : S → ℝ) (R c : ℝ) : Prop :=
  ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ (w : List S) (x : ℝ),
    N ≤ w.length ∧ x ∈ uncutStarts A R w ∧
      -(ε * duration ell w) ≤ excess A ell c x w

private theorem duration_le_length {L : ℝ} (hL : ∀ s, ell s ≤ L) (w : List S) :
    duration ell w ≤ (w.length : ℝ) * L := by
  induction w with
  | nil => simp [duration]
  | cons s w ih =>
    have he := hL s
    simp only [duration, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] at ih ⊢
    linarith only [he, ih]

private theorem small_uncut_block
    (hinv : ∀ s, MapsTo (fun x => wordPhase A x [s]) (strip R) (strip R))
    (hsub : Subsolution A ell R c h)
    (hosc : ∀ x ∈ strip R, ∀ y ∈ strip R, h x - h y ≤ R)
    {L : ℝ} (hL : 0 < L) (hmax : ∀ s, ell s ≤ L)
    (hnear : NearOptimalUncut A ell R c) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : List S) (x : ℝ), w.length = m ∧ x ∈ uncutStarts A R w ∧
      slack A ell c h x w < ε := by
  by_contra! hbad
  have hblocks (k : ℕ) (w : List S) (x : ℝ) (hw : k * m ≤ w.length)
      (hx : x ∈ uncutStarts A R w) : (k : ℝ) * ε ≤ slack A ell c h x w := by
    induction k generalizing w x with
    | zero =>
      have ht := telescope hsub hinv (uncut_mem hx) w
      simp only [Nat.cast_zero, zero_mul, slack, sub_nonneg]
      exact ht
    | succ k ih =>
      let u := w.take m
      let v := w.drop m
      have hsplit : u ++ v = w := List.take_append_drop _ _
      have hu : u.length = m := List.length_take_of_le (by
        rw [Nat.succ_mul] at hw
        omega)
      have hv : k * m ≤ v.length := by
        have hs := congrArg List.length hsplit
        rw [List.length_append, hu] at hs
        rw [Nat.succ_mul] at hw
        omega
      have hx' : x ∈ uncutStarts A R (u ++ v) := hsplit.symm ▸ hx
      obtain ⟨hx₁, hx₂⟩ := uncut_append u v hx'
      have h₁ := hbad u x hu hx₁
      have h₂ := ih v (wordPhase A x u) hv hx₂
      rw [← hsplit, slack_append, Nat.cast_succ]
      linarith only [h₁, h₂]
  obtain ⟨K, hK⟩ := exists_nat_gt (R / (ε / 2))
  have hKm := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hK
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let δ := ε / (4 * (m : ℝ) * L)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨w, x, hlen, hx, he⟩ := hnear ((K + 1) * m) δ hδ
  let k := w.length / m
  have hk : K + 1 ≤ k := (Nat.le_div_iff_mul_le hm).mpr hlen
  have hk₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show K ≤ k by omega)
  have hn : w.length ≤ (k + 1) * m := by
    have heq : w.length % m + k * m = w.length := Nat.mod_add_div' _ _
    have hmod := Nat.mod_lt w.length hm
    rw [Nat.succ_mul]
    omega
  have hnR : (w.length : ℝ) ≤ ((k : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hn
  have htime : duration ell w ≤ (((k : ℝ) + 1) * (m : ℝ)) * L :=
    (duration_le_length hmax w).trans (mul_le_mul_of_nonneg_right hnR hL.le)
  have hscale : δ * ((((k : ℝ) + 1) * (m : ℝ)) * L) = ((k : ℝ) + 1) * ε / 4 := by
    dsimp [δ]
    field_simp [ne_of_gt hmR, ne_of_gt hL] <;> ring
  have hcost := mul_le_mul_of_nonneg_left htime hδ.le
  rw [hscale] at hcost
  have hupper := hosc x (uncut_mem hx) _
    (wordPhase_mem A hinv (uncut_mem hx) w)
  have hlow := hblocks k w x (Nat.div_mul_le_self _ _) hx
  have hdiff := mul_le_mul_of_nonneg_right hkK (show 0 ≤ ε / 2 by positivity)
  have hone := mul_le_mul_of_nonneg_right hk₁ hε.le
  unfold slack at hlow
  linarith only [hcost, he, hupper, hlow, hKm, hdiff, hone]

private def tightStarts (A : S → Payoff₂) (ell : S → ℝ) (R c : ℝ)
    (h : ℝ → ℝ) (w : List S) : Set ℝ :=
  uncutStarts A R w ∩ {x | slack A ell c h x w = 0}

private theorem tight_append
    (hinv : ∀ s, MapsTo (fun x => wordPhase A x [s]) (strip R) (strip R))
    (hsub : Subsolution A ell R c h) {x : ℝ} (u w : List S)
    (hx : x ∈ tightStarts A ell R c h (u ++ w)) :
    x ∈ tightStarts A ell R c h u ∧ wordPhase A x u ∈ tightStarts A ell R c h w := by
  obtain ⟨hu, hw⟩ := uncut_append u w hx.1
  have hs : slack A ell c h x (u ++ w) = 0 := hx.2
  rw [slack_append] at hs
  have h₁ : 0 ≤ slack A ell c h x u :=
    sub_nonneg.mpr (telescope hsub hinv (uncut_mem hu) u)
  have h₂ : 0 ≤ slack A ell c h (wordPhase A x u) w :=
    sub_nonneg.mpr (telescope hsub hinv (uncut_mem hw) w)
  refine ⟨⟨hu, ?_⟩, ⟨hw, ?_⟩⟩
  · change slack A ell c h x u = 0
    linarith only [hs, h₁, h₂]
  · change slack A ell c h (wordPhase A x u) w = 0
    linarith only [hs, h₁, h₂]

/-- Minimize total slack over the finite union of closed uncut start sets
at a fixed depth. Arbitrarily small block slack forces this minimum to be zero. -/
theorem tight_uncut_at_every_depth [Finite S]
    (hR : 0 ≤ R)
    (hinv : ∀ s, MapsTo (fun x => wordPhase A x [s]) (strip R) (strip R))
    (hsub : Subsolution A ell R c h) (hh : Continuous h)
    (hosc : ∀ x ∈ strip R, ∀ y ∈ strip R, h x - h y ≤ R)
    {L : ℝ} (hL : 0 < L) (hmax : ∀ s, ell s ≤ L)
    (hnear : NearOptimalUncut A ell R c) (m : ℕ) :
    ∃ (w : List S) (x : ℝ), w.length = m ∧ x ∈ uncutStarts A R w ∧
      slack A ell c h x w = 0 := by
  by_cases hm : m = 0
  · refine ⟨[], 0, by simp [hm], ⟨neg_nonpos.mpr hR, hR⟩, ?_⟩
    simp [slack]
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  let Words := {w : List S // w.length = m}
  letI : Finite Words := (List.finite_length_eq S m).to_subtype
  let K := ⋃ w : Words, (fun x => slack A ell c h x w.val) '' uncutStarts A R w.val
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ z ∈ K, z < ε := by
    obtain ⟨w, x, hw, hx, hs⟩ := small_uncut_block hinv hsub hosc hL hmax hnear hm' hε
    exact ⟨_, mem_iUnion.mpr ⟨⟨w, hw⟩, x, hx, rfl⟩, hs⟩
  have hcomp : IsCompact K := by
    apply isCompact_iUnion
    intro w
    exact (isCompact_Icc.of_isClosed_subset (closed_uncut A R w.val)
      (fun _ hx => uncut_mem hx)).image (continuous_slack hh w.val)
  obtain ⟨z, hz⟩ := hcomp.exists_isLeast (by
    obtain ⟨z, hz, _⟩ := hsmall 1 (by norm_num)
    exact ⟨z, hz⟩)
  obtain ⟨w, x, hx, hxs⟩ := mem_iUnion.mp hz.1
  refine ⟨w.val, x, w.property, hx, ?_⟩
  have hnonneg : 0 ≤ slack A ell c h x w.val :=
    sub_nonneg.mpr (telescope hsub hinv (uncut_mem hx) w.val)
  have hzle : z ≤ 0 := by
    by_contra! hp
    obtain ⟨z', hz', hlt⟩ := hsmall z hp
    exact (not_lt_of_ge (hz.2 hz')) hlt
  exact le_antisymm (hxs.le.trans hzle) hnonneg

/-- An infinite tight uncut path retains the original label at each step. -/
theorem infinite_tight_uncut [Finite S]
    (hR : 0 ≤ R)
    (hinv : ∀ s, MapsTo (fun x => wordPhase A x [s]) (strip R) (strip R))
    (hsub : Subsolution A ell R c h) (hlip : LipschitzWith (1 / 2) h)
    {L : ℝ} (hL : 0 < L) (hmax : ∀ s, ell s ≤ L)
    (hnear : NearOptimalUncut A ell R c) :
    ∃ (x : ℕ → ℝ) (s : ℕ → S), ∀ n,
      x n ∈ strip R ∩ zeroPenaltyInterval (A (s n)) ∧
      x (n + 1) = wordPhase A (x n) [s n] ∧
      tau (A (s n)) - c * ell (s n) = h (x n) - h (x (n + 1)) := by
  let K := fun n : ℕ =>
    ⋃ w : {w : List S // w.length = n}, tightStarts A ell R c h w.val
  have hk_mem {n : ℕ} {x : ℝ} :
      x ∈ K n ↔ ∃ w : List S, w.length = n ∧ x ∈ tightStarts A ell R c h w := by
    constructor
    · intro hx
      obtain ⟨w, hw⟩ := mem_iUnion.mp hx
      exact ⟨w.val, w.property, hw⟩
    · rintro ⟨w, hlen, hw⟩
      exact mem_iUnion.mpr ⟨⟨w, hlen⟩, hw⟩
  have hnest (n : ℕ) : K (n + 1) ⊆ K n := by
    intro x hx
    obtain ⟨w, hl, hw⟩ := hk_mem.mp hx
    let u := w.take n
    let v := w.drop n
    have hsplit : u ++ v = w := List.take_append_drop _ _
    have hx' : x ∈ tightStarts A ell R c h (u ++ v) := hsplit.symm ▸ hw
    exact hk_mem.mpr ⟨u, List.length_take_of_le (by omega), (tight_append hinv hsub u v hx').1⟩
  have hne (n : ℕ) : (K n).Nonempty := by
    obtain ⟨w, x, hlen, hx, he⟩ := tight_uncut_at_every_depth hR hinv hsub hlip.continuous
      (fun _ hx _ hy => potential_oscillation hlip hx hy) hL hmax hnear n
    exact ⟨x, hk_mem.mpr ⟨w, hlen, hx, he⟩⟩
  have hclosed (n : ℕ) : IsClosed (K n) := by
    letI : Finite {w : List S // w.length = n} := (List.finite_length_eq S n).to_subtype
    apply isClosed_iUnion_of_finite
    intro w
    exact (closed_uncut A R w.val).inter (isClosed_eq (continuous_slack hlip.continuous w.val)
      continuous_const)
  have hk0 : IsCompact (K 0) := by
    apply isCompact_Icc.of_isClosed_subset (hclosed 0)
    intro x hx
    obtain ⟨w, _, hw⟩ := hk_mem.mp hx
    exact uncut_mem hw.1
  let live := ⋂ n, K n
  obtain ⟨x₀, hx₀⟩ : live.Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hnest hne hk0 hclosed
  have hstep (x : live) : ∃ s : S,
      x.val ∈ tightStarts A ell R c h [s] ∧ wordPhase A x.val [s] ∈ live := by
    have hmore (n : ℕ) : ∃ s : S, x.val ∈ tightStarts A ell R c h [s] ∧
        wordPhase A x.val [s] ∈ K n := by
      obtain ⟨w, hlen, hw⟩ := hk_mem.mp (mem_iInter.mp x.property (n + 1))
      cases w with
      | nil => simp at hlen
      | cons s w =>
        have hs : x.val ∈ tightStarts A ell R c h ([s] ++ w) := hw
        obtain ⟨hs₁, hs₂⟩ := tight_append hinv hsub [s] w hs
        exact ⟨s, hs₁, hk_mem.mpr ⟨w, by simpa using hlen, hs₂⟩⟩
    have hf : ∃ᶠ n : ℕ in atTop, ∃ s : S, x.val ∈ tightStarts A ell R c h [s] ∧
        wordPhase A x.val [s] ∈ K n := (Eventually.of_forall hmore).frequently
    obtain ⟨s, hs⟩ := frequently_exists.mp hf
    obtain ⟨_, _, hs₁, _⟩ := frequently_atTop.mp hs 0
    refine ⟨s, hs₁, mem_iInter.mpr ?_⟩
    intro n
    obtain ⟨m, hm, _, hs₂⟩ := frequently_atTop.mp hs n
    exact (antitone_nat_of_succ_le hnest hm) hs₂
  let next (x : live) : live :=
    ⟨wordPhase A x.val [(hstep x).choose], (hstep x).choose_spec.2⟩
  let states : ℕ → live := Nat.rec ⟨x₀, hx₀⟩ (fun _ x => next x)
  refine ⟨fun n => (states n).val, fun n => (hstep (states n)).choose, ?_⟩
  intro n
  let x := (states n).val
  let s := (hstep (states n)).choose
  have htight : x ∈ tightStarts A ell R c h [s] := (hstep (states n)).choose_spec.1
  have hguard : x ∈ strip R ∩ zeroPenaltyInterval (A s) := htight.1.1
  have he : slack A ell c h x [s] = 0 := htight.2
  have hr := uncut_step_gain (A := A) (s := s) hguard.2
  change x ∈ strip R ∩ zeroPenaltyInterval (A s) ∧
    wordPhase A x [s] = wordPhase A x [s] ∧
    tau (A s) - c * ell s = h x - h (wordPhase A x [s])
  refine ⟨hguard, rfl, ?_⟩
  simp only [slack, excess, duration_singleton, hr] at he
  linarith only [he]

end Uncut

section Physical

variable {V E : Type*} {G : EdgeGraph V E} {P : V}

/-- A label is an original legal return to the marked phase, with just the
closing edge marked, and with its physical length within the intermark cap. -/
def ReturnLabel (G : EdgeGraph V E) (P : V) (marked : E → Bool) (D : ℕ) :=
  {p : List E × E // ∃ u : G.Walk P P, u.edges = p.1 ++ [p.2] ∧
    Unmarked marked p.1 ∧ marked p.2 = true ∧ u.length ≤ D}

variable {D : ℕ} {marked : E → Bool}

private theorem returnLabel_finite [Finite E] : Finite (ReturnLabel G P marked D) := by
  haveI : Finite {a : List E // a.length ≤ D} := (List.finite_length_le E D).to_subtype
  apply Finite.of_injective (f := fun s : ReturnLabel G P marked D =>
    (⟨s.val.1 ++ [s.val.2], by
      obtain ⟨u, hu, _, _, hd⟩ := s.property
      rw [← hu, u.edges_length]
      exact hd⟩ : {a : List E // a.length ≤ D}))
  intro s t h
  have he : s.val.1 ++ [s.val.2] = t.val.1 ++ [t.val.2] := congrArg Subtype.val h
  obtain ⟨hp, hf⟩ := List.append_inj' he rfl
  exact Subtype.ext (Prod.ext hp (by simpa using hf))

def returnMatrix (M : E → Payoff) (reward : ℝ) (s : ReturnLabel G P marked D) : Payoff₂ :=
  reduce (closingProduct (rewardMatrices M marked reward) s.val.1 s.val.2)

def returnDuration (s : ReturnLabel G P marked D) : ℝ :=
  ((s.val.1 ++ [s.val.2]).length : ℝ)

private theorem returnDuration_pos (s : ReturnLabel G P marked D) :
    0 < returnDuration s := by
  simp only [returnDuration, List.length_append, List.length_singleton, Nat.cast_add,
    Nat.cast_one]
  positivity

private theorem return_invariant (M : E → Payoff) (reward : ℝ)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (s : ReturnLabel G P marked D) (x : ℝ) : wordPhase (returnMatrix M reward) x [s] ∈ strip 2 := by
  obtain ⟨_, _, _, hf, _⟩ := s.property
  have hbound := rewardedClosing_signed_mem M marked hreturn reward s.val.1 s.val.2 hf
    (embed (centeredScore x))
  have hcols := originalClosingProduct_markedColumns M marked hreturn reward s.val.1 s.val.2 hf
  rw [endpointScores_closingProduct, endpointUpdate_embed hcols, retain_embed] at hbound
  exact hbound

/-- Split at the specified list boundary, even if edges recur. -/
private theorem split_walk {s t : V} (u : G.Walk s t) {a b : List E}
    (he : u.edges = a ++ b) :
    ∃ (v : V) (left : G.Walk s v) (right : G.Walk v t),
      left.edges = a ∧ right.edges = b := by
  induction u generalizing b with
  | nil =>
    have hab : a = [] ∧ b = [] := List.append_eq_nil_iff.mp he.symm
    obtain ⟨rfl, rfl⟩ := hab
    exact ⟨s, .nil, .nil, rfl, rfl⟩
  | @concat v u e hl ih =>
    induction b using List.reverseRecOn with
    | nil =>
      exact ⟨G.target e, u.concat e hl, .nil, by simpa using he, rfl⟩
    | append_singleton b f _ =>
      have hsplit : u.edges ++ [e] = (a ++ b) ++ [f] := by
        simpa only [EdgeGraph.Walk.edges_concat, List.append_assoc] using he
      obtain ⟨hu, hef⟩ := List.append_inj' hsplit rfl
      obtain ⟨z, left, right, ha, hb⟩ := ih hu
      refine ⟨z, left, right.concat e hl, ha, ?_⟩
      have hef' : e = f := by simpa using hef
      rw [EdgeGraph.Walk.edges_concat, hb, hef']

private theorem finish_of_snoc {s t : V} (u : G.Walk s t) {a : List E} {f : E}
    (he : u.edges = a ++ [f]) : t = G.target f := by
  cases u with
  | nil => simp [EdgeGraph.Walk.edges] at he
  | @concat v u e hl =>
    rw [EdgeGraph.Walk.edges_concat] at he
    obtain ⟨_, hef⟩ := List.append_inj' he rfl
    have hef' : e = f := by simpa using hef
    rw [hef']

private theorem capped_finish (htarget : ∀ f, marked f = true → G.target f = P)
    {t : V} (u : G.Walk P t) {a : List E} (hu : u.edges = a)
    (ha : CappedBody marked D a) : t = P := by
  cases ha with
  | nil =>
    cases u with
    | nil => rfl
    | concat l e h => simp [EdgeGraph.Walk.edges_concat] at hu
  | @snoc a b _ hlast _ =>
    obtain ⟨q, e, hb, _, he⟩ := hlast
    have hend := finish_of_snoc u (show u.edges = (a ++ q) ++ [e] by
      rw [hu, hb, List.append_assoc])
    exact hend.trans (htarget e he)

private def returnEdges (w : List (ReturnLabel G P marked D)) : List E :=
  w.flatMap (fun s => s.val.1 ++ [s.val.2])

private theorem returnEdges_walk (w : List (ReturnLabel G P marked D)) :
    ∃ u : G.Walk P P, u.edges = returnEdges w ∧ CappedBody marked D u.edges := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨.nil, rfl, CappedBody.nil⟩
  | append_singleton w s ih =>
    obtain ⟨u, hu, hc⟩ := ih
    obtain ⟨v, hv, hp, hf, hd⟩ := s.property
    refine ⟨u.append v, ?_, ?_⟩
    · simp [returnEdges, hu, hv]
    · rw [EdgeGraph.Walk.edges_append]
      exact CappedBody.snoc hc ⟨_, _, hv, hp, hf⟩ (v.edges_length.trans_le hd)

private theorem returnEdges_complete
    (htarget : ∀ f, marked f = true → G.target f = P)
    {a : List E} (ha : CappedBody marked D a) (u : G.Walk P P) (hu : u.edges = a) :
    ∃ w : List (ReturnLabel G P marked D), returnEdges w = a := by
  induction ha generalizing u with
  | nil => exact ⟨[], rfl⟩
  | @snoc a b ha hlast hlen ih =>
    obtain ⟨pre, f, hb, hp, hf⟩ := hlast
    obtain ⟨z, left, right, hl, hr⟩ := split_walk u hu
    have hz := capped_finish htarget left hl ha
    subst z
    obtain ⟨w, hw⟩ := ih left hl
    let label : ReturnLabel G P marked D := ⟨(pre, f), right, hr.trans hb, hp, hf, by
      rw [← right.edges_length, hr]
      exact hlen⟩
    refine ⟨w ++ [label], ?_⟩
    rw [returnEdges, List.flatMap_append, List.flatMap_singleton]
    change returnEdges w ++ (pre ++ [f]) = a ++ b
    exact congrArg₂ List.append hw hb.symm

private theorem return_duration (w : List (ReturnLabel G P marked D)) :
    duration returnDuration w = ((returnEdges w).length : ℝ) := by
  induction w with
  | nil => simp [duration, returnEdges]
  | cons s w ih =>
    change returnDuration s + duration returnDuration w = _
    rw [ih]
    have hcons : returnEdges (s :: w) = (s.val.1 ++ [s.val.2]) ++ returnEdges w := rfl
    rw [hcons, List.length_append, Nat.cast_add]
    rfl

private theorem return_payoff (M : E → Payoff) (reward : ℝ)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (w : List (ReturnLabel G P marked D)) :
    matrixMinimum (returnMatrix M reward) w =
      matrixMinimum (rewardMatrices M marked reward) (returnEdges w) := by
  have hm (p : List E × E) (hp : p ∈ w.map Subtype.val) : marked p.2 = true := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, _, _, hf, _⟩ := s.property
    exact hf
  have hp := matrixMinimum_markedPieces M marked hreturn reward (w.map Subtype.val) hm
  have he : (w.map Subtype.val).flatMap (fun p : List E × E => p.1 ++ [p.2]) =
      returnEdges w := by
    exact List.flatMap_map Subtype.val (fun p : List E × E => p.1 ++ [p.2]) w
  have hs :
      matrixMinimum (fun p : List E × E =>
        reduce (closingProduct (rewardMatrices M marked reward) p.1 p.2)) (w.map Subtype.val) =
      matrixMinimum (returnMatrix M reward) w := by
    simp only [matrixMinimum_eq_inf, endpointScores]
    exact congrArg (Finset.univ.inf' Finset.univ_nonempty) List.foldl_map
  rw [he, hs] at hp
  exact hp.symm

/-- Compression preserves the entire set of physical rates. -/
theorem returnRates_eq_capped (M : E → Payoff) (reward : ℝ)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (htarget : ∀ f, marked f = true → G.target f = P) :
    physicalRates (returnMatrix (G := G) (P := P) (D := D) (marked := marked) M reward)
      returnDuration = cappedRates D (rewardMatrices M marked reward) marked G P := by
  ext r
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, hu, hc⟩ := returnEdges_walk w
    have hd : duration returnDuration w = (u.length : ℝ) := by
      rw [return_duration, ← hu, u.edges_length]
    have hpos := duration_pos returnDuration_pos hw
    rw [hd] at hpos
    refine ⟨u, by exact_mod_cast hpos, hc, ?_⟩
    rw [return_payoff M reward hreturn, ← hu, hd]
  · rintro ⟨u, hu, hc, rfl⟩
    obtain ⟨w, hw⟩ := returnEdges_complete htarget hc u rfl
    have hd : duration returnDuration w = (u.length : ℝ) := by
      rw [return_duration, hw, u.edges_length]
    have hn : w ≠ [] := by
      intro he
      have hz : (u.length : ℝ) = 0 := by simpa [he, duration] using hd.symm
      exact (Nat.ne_of_gt hu) (by exact_mod_cast hz)
    refine ⟨w, hn, ?_⟩
    rw [return_payoff M reward hreturn, hw, hd]

private theorem cappedRates_bdd [Finite E] (A : E → Payoff) :
    BddAbove (cappedRates D A marked G P) := by
  let entries : Set ℝ := insert 0 (range (fun e : E => A e 0 0))
  have hb : BddAbove entries := ((finite_range _).insert 0).bddAbove
  let C := sSup entries
  have hentry (e : E) : A e 0 0 ≤ C := le_csSup hb (mem_insert_of_mem _ (mem_range_self e))
  have hscore (w : List E) : endpointScores A (fun _ => 0) w 0 ≤ (w.length : ℝ) * C := by
    induction w using List.reverseRecOn with
    | nil => simp [endpointScores]
    | append_singleton w e ih =>
      rw [endpointScores_snoc, List.length_append, List.length_singleton,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (endpointUpdate_le (A e) _ 0 0).trans (add_le_add ih (hentry e))
  refine ⟨C, ?_⟩
  rintro _ ⟨w, hw, _, rfl⟩
  have hlen : 0 < (w.length : ℝ) := by exact_mod_cast hw
  apply (div_le_iff₀ hlen).mpr
  rw [matrixMinimum_eq_inf]
  simpa only [w.edges_length, mul_comm C] using
    (Finset.inf'_le (endpointScores A (fun _ => 0) w.edges) (Finset.mem_univ 0)).trans
      (hscore w.edges)

/-- In the positive-return regime of the intermark-cap theorem, this is
the least feasible coefficient for every full, freely concatenable label. -/
theorem full_return_critical_dual [Finite E] {M : E → Payoff} {reward B : ℝ}
    (d : PositiveReturn G P M marked reward)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (htarget : ∀ f, marked f = true → G.target f = P) :
    let D := intermarkCap d.word.length (kStar d B)
    let A := returnMatrix (G := G) (P := P) (marked := marked) (D := D) M reward
    let Vcrit := sSup (cappedRates D (rewardMatrices M marked reward) marked G P)
    IsLeast {c | ∃ h : ℝ → ℝ, LipschitzWith (1 / 2) h ∧
      Subsolution A returnDuration 2 c h} Vcrit := by
  dsimp only
  let D := intermarkCap d.word.length (kStar d B)
  obtain ⟨pre, f, hw, hp, hf⟩ := d.final_mark
  have hlen' := d.word.edges_length
  rw [hw, List.length_append, List.length_singleton] at hlen'
  have hpos : 0 < d.word.length := by omega
  have hlen : d.word.length ≤ D := by
    dsimp only [D, intermarkCap]
    exact (show d.word.length ≤ 2 * d.word.length - 1 by omega).trans (le_max_left _ _)
  let label : ReturnLabel G P marked D := ⟨(pre, f), d.word, hw, hp, hf, hlen⟩
  let A := returnMatrix (G := G) (P := P) (marked := marked) (D := D) M reward
  have hn : (physicalRates A returnDuration).Nonempty :=
    ⟨_, [label], by simp, rfl⟩
  have heq := returnRates_eq_capped (D := D) M reward hreturn htarget
  have hb : BddAbove (physicalRates A returnDuration) := by
    rw [heq]
    exact cappedRates_bdd _
  rw [← heq]
  exact critical_dual A returnDuration (by norm_num : (0 : ℝ) ≤ 2)
    (fun s x _ => return_invariant M reward hreturn s x) returnDuration_pos hn hb

/-- If uncut physical returns approach the critical value, the critical
potential is tight along an infinite path using the original closed guards. -/
theorem full_return_critical_uncut [Finite E] {M : E → Payoff} {reward B : ℝ}
    (d : PositiveReturn G P M marked reward)
    (hreturn : ∀ f, marked f = true → ∃ l r, M f = wrappedReturnMatrix l r)
    (htarget : ∀ f, marked f = true → G.target f = P) :
    let D := intermarkCap d.word.length (kStar d B)
    let A := returnMatrix (G := G) (P := P) (marked := marked) (D := D) M reward
    let Vcrit := sSup (cappedRates D (rewardMatrices M marked reward) marked G P)
    NearOptimalUncut A returnDuration 2 Vcrit →
    ∃ (h : ℝ → ℝ) (x : ℕ → ℝ) (s : ℕ → ReturnLabel G P marked D),
      LipschitzWith (1 / 2) h ∧ Subsolution A returnDuration 2 Vcrit h ∧
      ∀ n, x n ∈ strip 2 ∩ zeroPenaltyInterval (A (s n)) ∧
        x (n + 1) = wordPhase A (x n) [s n] ∧
        tau (A (s n)) - Vcrit * returnDuration (s n) = h (x n) - h (x (n + 1)) := by
  dsimp only
  intro hnear
  let D := intermarkCap d.word.length (kStar d B)
  letI : Finite (ReturnLabel G P marked D) := returnLabel_finite
  obtain ⟨h, hlip, hsub⟩ := (full_return_critical_dual (B := B) d hreturn htarget).1
  have hmax (s : ReturnLabel G P marked D) : returnDuration s ≤ (D : ℝ) + 1 := by
    obtain ⟨u, hu, _, _, hd⟩ := s.property
    have hd' : (u.length : ℝ) ≤ D := by exact_mod_cast hd
    unfold returnDuration
    rw [← hu, u.edges_length]
    linarith only [hd']
  obtain ⟨x, s, htight⟩ := infinite_tight_uncut (by norm_num : (0 : ℝ) ≤ 2)
    (fun s x _ => return_invariant M reward hreturn s x) hsub hlip
    (by positivity : (0 : ℝ) < (D : ℝ) + 1) hmax hnear
  exact ⟨h, x, s, hlip, hsub, htight⟩

/-- The same coefficient is the least uniform asymptotic upper bound on the
original zero-start free-endpoint payoffs, over all legal horizon walks. -/
theorem full_return_critical_horizon [Finite E] {M : E → Payoff} {reward B : ℝ}
    (d : PositiveReturn G P M marked reward)
    (hrow : ∀ f i j k, M f i j - M f i k ≤ B)
    (hmean : ∀ f x, meanScore (endpointUpdate (M f) x) ≤ meanScore x)
    (htarget : ∀ f, marked f = true → G.target f = P)
    (he : 0 < reward) :
    let D := intermarkCap d.word.length (kStar d B)
    let A := rewardMatrices M marked reward
    IsLeast {c | ∃ C : ℝ, ∀ (s t : V) (u : G.Walk s t),
        matrixMinimum A u.edges ≤ c * (u.length : ℝ) + C}
      (sSup (cappedRates D A marked G P)) := by
  dsimp only
  let D := intermarkCap d.word.length (kStar d B)
  let A := rewardMatrices M marked reward
  let C₀ := reward + 4 * B / 3
  let rates := cappedRates D A marked G P
  let v := sSup rates
  obtain ⟨pre, f, hw, hp, hf⟩ := d.final_mark
  have hlen' := d.word.edges_length
  rw [hw, List.length_append, List.length_singleton] at hlen'
  have hpos : 0 < d.word.length := by omega
  have hlen : d.word.length ≤ D := by
    dsimp only [D, intermarkCap]
    exact (show d.word.length ≤ 2 * d.word.length - 1 by omega).trans (le_max_left _ _)
  have hc : CappedBody marked D d.word.edges := by
    have hmark : FinalMark marked d.word.edges := ⟨pre, f, hw, hp, hf⟩
    simpa only [List.nil_append] using
      CappedBody.snoc CappedBody.nil hmark (d.word.edges_length.trans_le hlen)
  have hmem : matrixMinimum A d.word.edges / (d.word.length : ℝ) ∈ rates :=
    ⟨d.word, hpos, hc, rfl⟩
  have hv : IsLUB rates v := isLUB_csSup ⟨_, hmem⟩ (cappedRates_bdd A)
  have hv₀ : 0 ≤ v :=
    (div_nonneg (d.gain_pos.le.trans d.gain_le) (Nat.cast_nonneg _)).trans (hv.1 hmem)
  change IsLeast {c | ∃ C : ℝ, ∀ (s t : V) (u : G.Walk s t),
    matrixMinimum A u.edges ≤ c * (u.length : ℝ) + C} v
  refine ⟨⟨C₀, ?_⟩, ?_⟩
  · intro s t u
    simpa only [C₀, add_assoc] using
      matrixMinimum_le_of_cappedRates d hrow hmean htarget he hv₀ hv.1 u
  · rintro c ⟨C, hC⟩
    apply hv.2
    rintro _ ⟨u, hu, _, rfl⟩
    have hlim : Tendsto (fun n : ℕ => (c * (n : ℝ) + C) / (n : ℝ)) atTop (𝓝 c) := by
      have ht := (tendsto_const_div_atTop_nhds_zero_nat C).const_add c
      rw [add_zero] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      simp only [add_div, mul_div_cancel_right₀ _ hn']
    exact loop_rate_le_value A u hu (fun q => hC _ _ q) hlim

end Physical

end

end Q61CriticalPotential
