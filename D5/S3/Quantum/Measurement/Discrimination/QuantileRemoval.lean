/- GID: D5/S3/Quantum/Measurement/Discrimination/QuantileRemoval
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/Discrimination/QuantileRemoval
   mirror-E: none(waiver:finite-ordered-readout-window)
   anchors: []
   utility: none
   digest: A dominating finite reliability law always supplies an exact-mean quantile window or an overshooting bottom window, with exact interpolation on each breakpoint interval. -/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Measurement.Discrimination.QuantileRemoval

open Finset Set
open scoped BigOperators

/-- The mass below one cumulative threshold within the slice [r,r+b]. -/
def clip (b r x : ℝ) : ℝ := min b (max 0 (x-r))

/-- A literal fractional extraction weight, not a selected integer rank. -/
def weight (s : ℕ → ℝ) (b r : ℝ) (i : ℕ) : ℝ :=
  clip b r (s (i+1)) - clip b r (s i)

def moment (n : ℕ) (s q : ℕ → ℝ) (b r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, weight s b r i * q i

def call (n : ℕ) (s q : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (s (i+1)-s i)*max 0 (q i-t)

theorem weight_nonnegative (s : ℕ → ℝ) (b r : ℝ) (i : ℕ)
    (hs : s i ≤ s (i+1)) : 0 ≤ weight s b r i := by
  unfold weight clip
  exact sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hs _)))

theorem weight_telescope (n : ℕ) (s : ℕ → ℝ) (b r : ℝ) :
    ∑ i ∈ Finset.range n, weight s b r i = clip b r (s n) - clip b r (s 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold weight
    ring

theorem total_window_mass (n : ℕ) (s : ℕ → ℝ) (b r : ℝ) (hs : s 0=0)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hend : r+b ≤ s n) :
    ∑ i ∈ Finset.range n, weight s b r i = b := by
  rw [weight_telescope,hs]
  unfold clip
  have h1 : 0 ≤ s n-r := by linarith
  have h2 : 0-r ≤ (0:ℝ) := by linarith
  rw [max_eq_right h1, max_eq_left h2, min_eq_right hb,
      min_eq_left (show b ≤ s n-r by linarith), sub_zero]

theorem moment_continuous (n : ℕ) (s q : ℕ → ℝ) (b : ℝ) :
    Continuous fun r => moment n s q b r := by
  unfold moment
  apply continuous_finsetSum
  intro i _
  unfold weight clip
  exact (((continuous_const.min (continuous_const.max
    (continuous_const.sub continuous_id)))).sub
    (continuous_const.min (continuous_const.max
    (continuous_const.sub continuous_id)))).mul continuous_const

/-- The top fraction yields the entire call premium at the crossing threshold.
Zero-width source atoms and ties are allowed. -/
theorem top_matches_call (n : ℕ) (s q : ℕ → ℝ) (b t : ℝ)
    (hs : s 0=0) (hb : 0 ≤ b) (hbn : b ≤ s n)
    (hmono : Monotone s)
    (hlow : ∀ i < n, q i < t → s (i+1) ≤ s n-b)
    (hhigh : ∀ i < n, t < q i → s n-b ≤ s i) :
    moment n s q b (s n-b) - b*t = call n s q t := by
  let r := s n-b
  have hm := total_window_mass n s b r hs hb (by dsimp [r]; linarith) (by dsimp [r]; linarith)
  change moment n s q b r - b*t = _
  have hbt := congrArg (fun x : ℝ => x*t) hm
  change (∑ i ∈ Finset.range n, weight s b r i)*t = b*t at hbt
  unfold moment call
  rw [← hbt, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have hin := mem_range.mp hi
  by_cases h0 : q i < t
  · have hmax : max 0 (q i-t)=0 := max_eq_left (by linarith)
    have he : s (i+1) ≤ r := hlow i hin h0
    have h₁ : s i-r ≤ 0 := by linarith [hmono (Nat.le_succ i)]
    have h₂ : s (i+1)-r ≤ 0 := by linarith
    simp [weight,clip,max_eq_left h₁,max_eq_left h₂,hmax]
  · by_cases h1 : t < q i
    · have he : r ≤ s i := hhigh i hin h1
      have hle : s (i+1) ≤ s n := hmono hin
      have hle' : s i ≤ s (i+1) := hmono (Nat.le_succ i)
      have h₁ : 0 ≤ s i-r := by linarith
      have h₂ : 0 ≤ s (i+1)-r := by linarith
      have h₃ : s i-r ≤ b := by dsimp [r]; linarith
      have h₄ : s (i+1)-r ≤ b := by dsimp [r]; linarith
      unfold weight clip
      rw [max_eq_right h₁,max_eq_right h₂,min_eq_right h₃,min_eq_right h₄,
        max_eq_right (sub_nonneg.mpr h1.le)]
      ring
    · have hq : q i=t := le_antisymm (le_of_not_gt h1) (le_of_not_gt h0)
      simp [hq]

/-- Complete one-window selection given a top call threshold. The output is
either the overshooting bottom window or a point with exactly the target
moment, including equality and zero-mass cases. -/
theorem choose_window (n : ℕ) (s q : ℕ → ℝ) (b y t : ℝ)
    (hs : s 0=0) (hb : 0 ≤ b) (hbn : b ≤ s n) (hmono : Monotone s)
    (hlow : ∀ i < n, q i < t → s (i+1) ≤ s n-b)
    (hhigh : ∀ i < n, t < q i → s n-b ≤ s i)
    (hcall : b*(y-t) ≤ call n s q t) :
    (b*y ≤ moment n s q b 0) ∨
      ∃ r ∈ Icc 0 (s n-b), moment n s q b r = b*y := by
  by_cases h : b*y ≤ moment n s q b 0
  · exact Or.inl h
  · right
    have hh := top_matches_call n s q b t hs hb hbn hmono hlow hhigh
    have ht : b*y ≤ moment n s q b (s n-b) := by linarith [hcall,hh]
    have hc := (moment_continuous n s q b).continuousOn
      (s := Icc 0 (s n-b))
    exact intermediate_value_Icc (by linarith) hc ⟨le_of_not_ge h,ht⟩

/-- The top slice always has a threshold for a sorted actual source. -/
theorem top_threshold (n : ℕ) (s q : ℕ → ℝ) (b : ℝ)
    (hn : 0 < n) (hs : s 0=0) (hb : 0 ≤ b) (hbn : b ≤ s n)
    (hms : Monotone s) (hmq : Monotone q) :
    ∃ t, (∀ i < n, q i < t → s (i+1) ≤ s n-b) ∧
      (∀ i < n, t < q i → s n-b ≤ s i) := by
  let r := s n-b
  have hex : ∃ k : ℕ, r ≤ s (k+1) := by
    refine ⟨n-1, ?_⟩
    rw [Nat.sub_add_cancel hn]
    dsimp [r]
    linarith
  let k := Nat.find hex
  have hk : r ≤ s (k+1) := Nat.find_spec hex
  have hleft : s k ≤ r := by
    by_cases hk0 : k=0
    · rw [hk0,hs]; dsimp [r]; linarith
    · have hlt : k-1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) (by decide)
      have hz := Nat.find_min hex hlt
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at hz
      exact (lt_of_not_ge hz).le
  refine ⟨q k, ?_, ?_⟩
  · intro i hi h
    have hlt : i < k := by
      by_contra! hbad
      exact (not_lt_of_ge (hmq hbad)) h
    exact (hms (Nat.succ_le_of_lt hlt)).trans hleft
  · intro i hi h
    have hlt : k < i := by
      by_contra! hbad
      exact (not_lt_of_ge (hmq hbad)) h
    exact hk.trans (hms (Nat.succ_le_of_lt hlt))

theorem choose_sorted_window (n : ℕ) (s q : ℕ → ℝ) (b y : ℝ)
    (hn : 0 < n) (hs : s 0=0) (hb : 0 ≤ b) (hbn : b ≤ s n)
    (hms : Monotone s) (hmq : Monotone q)
    (hdom : ∀ t, b*(y-t) ≤ call n s q t) :
    (b*y ≤ moment n s q b 0) ∨
      ∃ r ∈ Icc 0 (s n-b), moment n s q b r = b*y := by
  obtain ⟨t,hl,hh⟩ := top_threshold n s q b hn hs hb hbn hms hmq
  exact choose_window n s q b y t hs hb hbn hms hl hh (hdom t)

/-- On each interval that crosses neither a source threshold nor its
mass-shifted threshold, clipping is exactly affine. -/
theorem clip_affine (b x L R kappa : ℝ) (hb : 0 ≤ b) (hLR : L ≤ R)
    (h0 : 0 ≤ kappa) (h1 : kappa ≤ 1)
    (hx : x ≤ L ∨ R ≤ x) (hy : x-b ≤ L ∨ R ≤ x-b) :
    clip b ((1-kappa)*L+kappa*R) x = (1-kappa)*clip b L x+kappa*clip b R x := by
  let r := (1-kappa)*L+kappa*R
  have hL : L ≤ r := by dsimp [r]; nlinarith [mul_nonneg h0 (sub_nonneg.mpr hLR)]
  have hR : r ≤ R := by
    dsimp [r]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hLR)]
  change clip b r x = _
  rcases hx with hx | hx
  · unfold clip
    rw [max_eq_left (show x-r ≤ 0 by linarith),max_eq_left (show x-L ≤ 0 by linarith),
      max_eq_left (show x-R ≤ 0 by linarith),min_eq_right hb]
    ring
  · rcases hy with hy | hy
    · have h (v : ℝ) (ha : L ≤ v) (hz : v ≤ R) : clip b v x=x-v := by
        unfold clip
        rw [max_eq_right (show 0 ≤ x-v by linarith),min_eq_right (show x-v ≤ b by linarith)]
      rw [h r hL hR,h L le_rfl hLR,h R hLR le_rfl]
      dsimp [r]
      ring
    · have h (v : ℝ) (ha : L ≤ v) (hz : v ≤ R) : clip b v x=b := by
        unfold clip
        apply min_eq_left
        exact le_trans (show b ≤ x-v by linarith) (le_max_right _ _)
      rw [h r hL hR,h L le_rfl hLR,h R hLR le_rfl]
      ring

theorem moment_affine (n : ℕ) (s q : ℕ → ℝ) (b L R kappa : ℝ)
    (hb : 0 ≤ b) (hLR : L ≤ R) (h0 : 0 ≤ kappa) (h1 : kappa ≤ 1)
    (hx : ∀ i ≤ n, s i ≤ L ∨ R ≤ s i)
    (hy : ∀ i ≤ n, s i-b ≤ L ∨ R ≤ s i-b) :
    moment n s q b ((1-kappa)*L+kappa*R) =
      (1-kappa)*moment n s q b L+kappa*moment n s q b R := by
  unfold moment
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have k := mem_range.mp hi
  unfold weight
  rw [clip_affine b (s (i+1)) L R kappa hb hLR h0 h1 (hx _ k) (hy _ k),
    clip_affine b (s i) L R kappa hb hLR h0 h1 (hx _ k.le) (hy _ k.le)]
  ring

theorem clipped_width (b r x y : ℝ) (hxy : x ≤ y) :
    clip b r y-clip b r x ≤ y-x := by
  unfold clip
  have hh : max 0 (y-r) ≤ max 0 (x-r)+(y-x) := by
    apply max_le
    · linarith [le_max_left 0 (x-r)]
    · linarith [le_max_right 0 (x-r)]
  rcases le_total b (max 0 (x-r)) with h | h
  · rw [min_eq_left h]
    linarith [min_le_left b (max 0 (y-r))]
  · rw [min_eq_right h]
    linarith [min_le_right b (max 0 (y-r))]

theorem split_window (n : ℕ) (s : ℕ → ℝ) (b r : ℝ)
    (hs : s 0=0) (hb : 0 ≤ b) (hr : 0 ≤ r) (hend : r+b ≤ s n)
    (hm : Monotone s) :
    (∀ i, 0 ≤ weight s b r i ∧ 0 ≤ (s (i+1)-s i)-weight s b r i) ∧
      (∑ i ∈ Finset.range n, ((s (i+1)-s i)-weight s b r i)) = s n-b := by
  have raw : ∀ k : ℕ, ∑ i ∈ Finset.range k, (s (i+1)-s i) = s k-s 0 := by
    intro k
    induction k with
    | zero => simp
    | succ j ih => rw [sum_range_succ,ih]; ring
  refine ⟨fun i => ⟨weight_nonnegative s b r i (hm (Nat.le_succ i)),
    sub_nonneg.mpr (clipped_width b r _ _ (hm (Nat.le_succ i)))⟩, ?_⟩
  rw [sum_sub_distrib,raw,hs,total_window_mass n s b r hs hb hr hend]
  ring

theorem interpolate_window (n : ℕ) (s q : ℕ → ℝ) (b L R y : ℝ)
    (hb : 0 ≤ b) (hLR : L ≤ R)
    (hx : ∀ i ≤ n, s i ≤ L ∨ R ≤ s i)
    (hy : ∀ i ≤ n, s i-b ≤ L ∨ R ≤ s i-b)
    (ha : moment n s q b L ≤ y) (hz : y ≤ moment n s q b R) :
    (moment n s q b L = y) ∨
    let k := (y-moment n s q b L)/(moment n s q b R-moment n s q b L)
    0 ≤ k ∧ k ≤ 1 ∧ moment n s q b ((1-k)*L+k*R) = y := by
  by_cases h : moment n s q b L = y
  · exact Or.inl h
  · right
    dsimp
    let P := moment n s q b L
    let Q := moment n s q b R
    let k := (y-P)/(Q-P)
    have hD : 0 < Q-P := by dsimp [P,Q]; exact sub_pos.mpr ((lt_of_le_of_ne ha h).trans_le hz)
    have hk0 : 0 ≤ k := by
      apply div_nonneg _ hD.le
      exact sub_nonneg.mpr ha
    have hk1 : k ≤ 1 := by
      apply (div_le_iff₀ hD).mpr
      dsimp [P,Q]
      linarith
    have hcancel : k*(Q-P)=y-P := div_mul_cancel₀ _ hD.ne'
    refine ⟨hk0,hk1,?_⟩
    change moment n s q b ((1-k)*L+k*R)=y
    rw [moment_affine n s q b L R k hb hLR hk0 hk1 hx hy]
    change (1-k)*P+k*Q=y
    nlinarith only [hcancel]


end D5.S3.Quantum.Measurement.Discrimination.QuantileRemoval
