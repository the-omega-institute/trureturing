/- GID: D5/S3/Geometry/ProbabilityTransport/WindowAdaptiveBudget
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/WindowAdaptiveBudget
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Adaptive joint recovery with one exact reading per rate. -/

module

public import D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability
public import D5.S3.Geometry.ProbabilityTransport.AdaptiveOffsetBudget
import all D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability
import all D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay
import all D5.S3.Geometry.ProbabilityTransport.AdaptiveOffsetBudget
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A single extra reading at the first positive cell identifies the shared offset. -/

set_option autoImplicit false

public section

noncomputable section

open scoped Matrix
open D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability
open D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay (sinh_two_points mean offsetBound)
open D5.S3.Geometry.ProbabilityTransport.AdaptiveOffsetBudget (transcript)

namespace D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget

variable {n : ℕ}

@[expose] def coeff (rate : Fin n → ℝ) (t x : ℝ) (j : Fin n) : ℝ :=
  Real.log 2 / Real.sqrt 2 * Real.sinh (max 0 ((t + x) * rate j - Real.log 2))

theorem read_eq (rate p : Fin n → ℝ) (t x : ℝ) :
    coeff rate t x ⬝ᵥ p = finiteMean rate p x t := by
  simp only [dotProduct, coeff, finiteMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coeff_eq_zero {rate : Fin n → ℝ} {b x : ℝ} {i j : Fin n} (k : Fin 2)
    (hb : 0 < b) (hx : |x| ≤ b) (hr : ∀ l, 0 < rate l)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i)
    (hij : i < j) : coeff rate (pairedCommand rate b (i, k)) x j = 0 := by
  have htime := (command_bounds hb hx (rate := rate) (i, k)).2
  have hle : pairedCommand rate b (i, k) + x ≤ activation rate j :=
    htime.trans (by linarith [hgap i j hij])
  have ha := (le_div_iff₀ (hr j)).mp hle
  simp [coeff, max_eq_left (sub_nonpos.mpr ha)]

theorem active_arg_pos {rate : Fin n → ℝ} {b x : ℝ} {i j : Fin n} (k : Fin 2)
    (hb : 0 < b) (hx : |x| ≤ b) (hr : ∀ l, 0 < rate l)
    (horder : StrictAnti rate) (hji : j ≤ i) :
    0 < (pairedCommand rate b (i, k) + x) * rate j - Real.log 2 :=
  sub_pos.mpr ((div_lt_iff₀ (hr j)).mp
    (((activation_strict hr horder).monotone hji).trans_lt
      (command_bounds hb hx (rate := rate) (i, k)).1))

theorem own_coeff_pos {rate : Fin n → ℝ} {b x : ℝ} (i : Fin n) (k : Fin 2)
    (hb : 0 < b) (hx : |x| ≤ b) (hr : ∀ l, 0 < rate l)
    (horder : StrictAnti rate) : 0 < coeff rate (pairedCommand rate b (i, k)) x i := by
  have harg := active_arg_pos k hb hx hr horder (le_refl i)
  rw [coeff, max_eq_right harg.le]
  exact mul_pos gain_positive (Real.sinh_pos_iff.mpr harg)

private theorem pairedCommand_injective {rate : Fin n → ℝ} {b : ℝ} (hb : 0 < b)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i) :
    Function.Injective (pairedCommand rate b) := by
  have hlt (i j : Fin n) (k l : Fin 2) (h : i < j) :
      pairedCommand rate b (i, k) < pairedCommand rate b (j,l) := by
    have hk : (k.val : ℝ) ≤ 1 := by exact_mod_cast (show k.val ≤ 1 by omega)
    have hl : (0 : ℝ) ≤ l.val := by positivity
    have hki := mul_le_mul_of_nonneg_right hk hb.le
    have hlj := mul_nonneg hl hb.le
    unfold pairedCommand
    dsimp
    nlinarith [hgap i j h]
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact (hlt i j k l hij).ne h
    · exact (hlt j i l k hji).ne h.symm
  subst j
  change activation rate i + ((k.val : ℝ)+2)*b =
    activation rate i + ((l.val : ℝ)+2)*b at h
  have hkl : (k.val : ℝ) = l.val :=
    add_right_cancel (mul_right_cancel₀ hb.ne' (add_left_cancel h))
  exact congrArg (fun z => (i,z)) (Fin.ext (by exact_mod_cast hkl) : k = l)

private theorem gain_le_one : Real.log 2 / Real.sqrt 2 ≤ 1 := by
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
  simpa only [one_mul] using
    (show Real.log 2 ≤ Real.sqrt 2 from
      (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]).trans Real.one_lt_sqrt_two.le)

private theorem bounded_sinh_lipschitz (b t s : ℝ) (hs : s ∈ Set.Icc 0 1)
    (harg : ∀ z ∈ Set.Icc (-b) b, |(t + z) * s - Real.log 2| ≤ Real.log 3)
    {x y : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ b) :
    |(Real.log 2 / Real.sqrt 2) * Real.sinh ((t + x) * s - Real.log 2) -
      (Real.log 2 / Real.sqrt 2) * Real.sinh ((t + y) * s - Real.log 2)| ≤ 2 * |x - y| := by
  let g := Real.log 2 / Real.sqrt 2
  let a := fun z => (t + z) * s - Real.log 2
  let f := fun z => g * Real.sinh (a z)
  have hderiv (z : ℝ) : HasDerivAt f (g * (Real.cosh (a z) * s)) z := by
    have ha : HasDerivAt a s z := by
      simpa [a] using (((hasDerivAt_id z).const_add t).mul_const s).sub_const (Real.log 2)
    exact ((Real.hasDerivAt_sinh (a z)).comp z ha).const_mul g
  have hcs : Real.cosh (Real.log 3) ≤ 2 := by
    rw [Real.cosh_log (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hbound (z : ℝ) (hz : z ∈ Set.Icc (-b) b) : ‖g * (Real.cosh (a z) * s)‖ ≤ 2 := by
    have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hcosh : Real.cosh (a z) ≤ 2 :=
      (Real.cosh_le_cosh.2 (by rw [abs_of_nonneg hlog]; exact harg z hz)).trans hcs
    have hnon : 0 ≤ Real.cosh (a z) * s :=
      mul_nonneg (Real.cosh_pos _).le hs.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg gain_positive.le hnon)]
    calc
      g * (Real.cosh (a z) * s) ≤ Real.cosh (a z) * s := mul_le_of_le_one_left hnon gain_le_one
      _ ≤ Real.cosh (a z) := mul_le_of_le_one_right (Real.cosh_pos _).le hs.2
      _ ≤ 2 := hcosh
  have h := (convex_Icc (-b) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hderiv z).hasDerivWithinAt) hbound (abs_le.mp hy) (abs_le.mp hx)
  simpa only [Real.norm_eq_abs, f, a, g] using h

/-- Separated paired commands are distinct, with explicit coefficient bounds in the window. -/
theorem paired_command_bounds {rate : Fin n → ℝ} {b : ℝ} (hb : 0 < b)
    (hrange : ∀ j, 0 < rate j ∧ rate j ≤ 1)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i)
    (hwindow : ∀ i k x, |x| ≤ b → pairedCommand rate b (i, k) + x ≤ Real.log 3) :
    Function.Injective (pairedCommand rate b) ∧
    (∀ i k j x, |x| ≤ b →
      0 ≤ coeff rate (pairedCommand rate b (i, k)) x j ∧
        coeff rate (pairedCommand rate b (i, k)) x j ≤ 2) ∧
    (∀ i k j x y, |x| ≤ b → |y| ≤ b →
      |coeff rate (pairedCommand rate b (i, k)) x j -
        coeff rate (pairedCommand rate b (i, k)) y j| ≤ 2 * |x - y|) := by

  have hr (j) : 0 < rate j := (hrange j).1
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hsinh3 : Real.sinh (Real.log 3) ≤ 2 := by
    rw [Real.sinh_log (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have harg (i j : Fin n) (k : Fin 2) (x : ℝ) (hij : j ≤ i) (hx : |x| ≤ b) :
      0 ≤ (pairedCommand rate b (i, k) + x) * rate j - Real.log 2 ∧
        (pairedCommand rate b (i, k) + x) * rate j - Real.log 2 ≤ Real.log 3 := by
    have hactivation : activation rate j ≤ activation rate i := by
      rcases lt_or_eq_of_le hij with hj | rfl
      · linarith [hgap j i hj]
      · rfl
    have ht := (command_bounds hb hx (rate := rate) (i, k)).1
    have ha : 0 ≤ (pairedCommand rate b (i, k) + x) * rate j - Real.log 2 :=
      sub_nonneg.mpr ((div_le_iff₀ (hr j)).mp (hactivation.trans ht.le))
    have ht : 0 ≤ pairedCommand rate b (i, k) + x := by
      by_contra! hn
      have hm := mul_nonpos_of_nonpos_of_nonneg hn.le (hr j).le
      linarith [log_positive]
    refine ⟨ha, ?_⟩
    have hm := mul_le_of_le_one_right ht (hrange j).2
    linarith [hwindow i k x hx, log_positive]
  refine ⟨pairedCommand_injective hb hgap, ?_, ?_⟩
  · intro i k j x hx
    by_cases hji : j ≤ i
    · have ha := harg i j k x hji hx
      rw [coeff, max_eq_right ha.1]
      refine ⟨mul_nonneg gain_positive.le (Real.sinh_nonneg_iff.mpr ha.1), ?_⟩
      exact (mul_le_of_le_one_left (Real.sinh_nonneg_iff.mpr ha.1) gain_le_one).trans
        ((Real.sinh_le_sinh.mpr ha.2).trans hsinh3)
    · rw [coeff_eq_zero k hb hx hr hgap (lt_of_not_ge hji)]
      norm_num
  · intro i k j x y hx hy
    by_cases hji : j ≤ i
    · rw [coeff, coeff, max_eq_right (harg i j k x hji hx).1,
        max_eq_right (harg i j k y hji hy).1]
      exact bounded_sinh_lipschitz b (pairedCommand rate b (i, k)) (rate j)
        ⟨(hr j).le, (hrange j).2⟩
        (fun z hz => by
          have ha := harg i j k z hji (abs_le.mpr hz)
          rw [abs_of_nonneg ha.1]
          exact ha.2)
        hx hy
    · rw [coeff_eq_zero k hb hx hr hgap (lt_of_not_ge hji),
        coeff_eq_zero k hb hy hr hgap (lt_of_not_ge hji)]
      simp

private theorem leading_read {rate p : Fin n → ℝ} {b x : ℝ} (i : Fin n) (k : Fin 2)
    (hb : 0 < b) (hx : |x| ≤ b) (hr : ∀ l, 0 < rate l)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i)
    (hprev : ∀ j < i, p j = 0) :
    coeff rate (pairedCommand rate b (i, k)) x ⬝ᵥ p =
      coeff rate (pairedCommand rate b (i, k)) x i * p i := by
  simp only [dotProduct]
  apply Finset.sum_eq_single i
  · intro j _ hji
    by_cases hj : j < i
    · rw [hprev j hj, mul_zero]
    · rw [coeff_eq_zero k hb hx hr hgap (lt_of_le_of_ne (le_of_not_gt hj) hji.symm), zero_mul]
  · simp

private theorem mass_eq_of_prefix {rate p q : Fin n → ℝ} {b x : ℝ} (i : Fin n)
    (hb : 0 < b) (hx : |x| ≤ b) (hr : ∀ l, 0 < rate l) (horder : StrictAnti rate)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i)
    (hprev : ∀ j < i, p j = q j)
    (hrow : coeff rate (pairedCommand rate b (i, 0)) x ⬝ᵥ p =
      coeff rate (pairedCommand rate b (i, 0)) x ⬝ᵥ q) : p i = q i := by
  have hdiff : coeff rate (pairedCommand rate b (i, 0)) x ⬝ᵥ (fun j => p j - q j) = 0 := by
    dsimp only [dotProduct] at hrow ⊢
    simp_rw [mul_sub]
    rwa [Finset.sum_sub_distrib, sub_eq_zero]
  have hzeros : ∀ j < i, p j - q j = 0 := fun j hj => sub_eq_zero.mpr (hprev j hj)
  rw [leading_read i 0 hb hx hr hgap hzeros] at hdiff
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
    (own_coeff_pos i 0 hb hx hr horder).ne')

private def commandIndex (history : List ℝ) : ℕ × Fin 2 :=
  match history.findIdx? (fun z => decide (0 < z)) with
  | none => (history.length, 0)
  | some k => if history.length = k + 1 then (k, 1) else (history.length - 1, 0)

private def scanCommand (rate : Fin (n + 1) → ℝ) (b : ℝ) (history : List ℝ) : ℝ :=
  let i := commandIndex history
  pairedCommand rate b (⟨i.1 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩, i.2)

private theorem transcript_length (rate p : Fin (n + 1) → ℝ) (b x : ℝ) (m : ℕ) :
    (transcript (coeff rate) (scanCommand rate b) p x m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [transcript, ih]

private theorem transcript_take (rate p : Fin (n + 1) → ℝ) (b x : ℝ)
    {m M : ℕ} (hm : m ≤ M) :
    (transcript (coeff rate) (scanCommand rate b) p x M).take m =
      transcript (coeff rate) (scanCommand rate b) p x m := by
  induction M with
  | zero => simp [show m = 0 by omega, transcript]
  | succ M ih =>
    rcases eq_or_lt_of_le hm with hm | hm
    · subst m
      simp [transcript_length]
    · rw [transcript, List.take_append_of_le_length]
      · exact ih (by omega)
      · simpa [transcript_length] using Nat.le_of_lt_succ hm

private theorem find_first_positive {p : Fin (n + 1) → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∃ k : Fin (n + 1), 0 < p k ∧ ∀ j < k, p j = 0 := by
  classical
  let S := Finset.univ.filter fun i => 0 < p i
  have hS : S.Nonempty := by
    by_contra h
    have hzero (i : Fin (n + 1)) : p i = 0 := by
      apply le_antisymm _ (hp i)
      exact le_of_not_gt fun hi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    simp [hzero] at hp1
  refine ⟨S.min' hS, (Finset.mem_filter.mp (S.min'_mem hS)).2, ?_⟩
  intro j hj
  apply le_antisymm _ (hp j)
  exact le_of_not_gt fun hj' =>
    hj.not_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'⟩))

private theorem transcript_first {rate p : Fin (n + 1) → ℝ} {b x : ℝ} (k : Fin (n + 1))
    (hb : 0 < b) (hx : |x| ≤ b) (hr : ∀ j, 0 < rate j) (horder : StrictAnti rate)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i)
    (hk : 0 < p k) (hprev : ∀ j < k, p j = 0) (m : ℕ) :
    (transcript (coeff rate) (scanCommand rate b) p x m).findIdx? (fun z => decide (0 < z)) =
      if m ≤ k.val then none else some k.val := by
  induction m with
  | zero => simp [transcript]
  | succ m ih =>
    rw [transcript, List.findIdx?_append, ih]
    by_cases hm : m ≤ k.val
    · let i : Fin (n + 1) := ⟨m, hm.trans_lt k.isLt⟩
      have hcmd : scanCommand rate b (transcript (coeff rate) (scanCommand rate b) p x m) =
          pairedCommand rate b (i, 0) := by
        have hf : (transcript (coeff rate) (scanCommand rate b) p x m).findIdx?
            (fun z => decide (0 < z)) = none := by simpa only [ite_eq_left hm] using ih
        simp [scanCommand, commandIndex, hf, transcript_length, Nat.mod_eq_of_lt i.isLt, i]
      rw [hcmd, ite_eq_left hm, leading_read i 0 hb hx hr hgap
        (fun j hj => hprev j (show j.val < k.val from (show j.val < m from hj).trans_le hm))]
      rcases lt_or_eq_of_le hm with hlt | heq
      · have hz : p i = 0 := hprev i hlt
        simp [hz, show m + 1 ≤ k.val by omega]
      · have hik : i = k := Fin.ext heq
        have hv : 0 < coeff rate (pairedCommand rate b (i, 0)) x i * p i :=
          mul_pos (own_coeff_pos i 0 hb hx hr horder) (hik ▸ hk)
        simp [hv, transcript_length, heq]
    · have hm' : ¬m + 1 ≤ k.val := by omega
      simp [hm, hm']

private theorem read_at_step {rate p q : Fin (n + 1) → ℝ} {b x y : ℝ}
    (hsame : transcript (coeff rate) (scanCommand rate b) p x (n + 1) =
      transcript (coeff rate) (scanCommand rate b) q y (n + 1)) (m : ℕ) (hm : m < n + 1)
    (t : ℝ)
    (ht : scanCommand rate b (transcript (coeff rate) (scanCommand rate b) p x m) = t) :
    coeff rate t x ⬝ᵥ p = coeff rate t y ⬝ᵥ q := by
  have hs := congrArg (List.take (m + 1)) hsame
  rw [transcript_take rate p b x (by omega), transcript_take rate q b y (by omega),
    transcript, transcript] at hs
  have hpq := congrArg (List.take m) hsame
  rw [transcript_take rate p b x (by omega), transcript_take rate q b y (by omega)] at hpq
  rw [← hpq, ht] at hs
  exact List.singleton_inj.mp (List.append_inj_right hs rfl)

private theorem readout_for_row {rate p q : Fin (n + 1) → ℝ} {b x y : ℝ}
    (hsame : transcript (coeff rate) (scanCommand rate b) p x (n + 1) =
      transcript (coeff rate) (scanCommand rate b) q y (n + 1))
    (k : Fin (n + 1)) (hb : 0 < b) (hx : |x| ≤ b) (hr : ∀ j, 0 < rate j)
    (horder : StrictAnti rate)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i)
    (hk : 0 < p k) (hprev : ∀ j < k, p j = 0) (i : Fin (n + 1))
    (hi : i.val < n ∨ i ≤ k) :
    coeff rate (pairedCommand rate b (i, 0)) x ⬝ᵥ p =
      coeff rate (pairedCommand rate b (i, 0)) y ⬝ᵥ q := by
  have hfirst := transcript_first k hb hx hr horder hgap hk hprev
  by_cases hik : i ≤ k
  · apply read_at_step hsame i.val i.isLt
    have hf := hfirst i.val
    simp only [ite_eq_left (show i.val ≤ k.val from hik)] at hf
    simp [scanCommand, commandIndex, hf, transcript_length, Nat.mod_eq_of_lt i.isLt]
  · have hin := hi.resolve_right hik
    have hki : k.val < i.val := lt_of_not_ge hik
    apply read_at_step hsame (i.val + 1) (by omega)
    have hf := hfirst (i.val + 1)
    simp only [ite_eq_right (show ¬i.val + 1 ≤ k.val by omega)] at hf
    simp [scanCommand, commandIndex, hf, transcript_length,
      show i.val ≠ k.val by omega, Nat.mod_eq_of_lt i.isLt]

private theorem offset_eq_from_pair {rate p q : Fin (n + 1) → ℝ} {b x y : ℝ}
    (k : Fin (n + 1)) (hb : 0 < b) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hr : ∀ j, 0 < rate j) (horder : StrictAnti rate)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i)
    (hp : 0 < p k) (hq : 0 < q k) (hprevp : ∀ j < k, p j = 0)
    (hprevq : ∀ j < k, q j = 0)
    (hpair : ∀ a : Fin 2, coeff rate (pairedCommand rate b (k, a)) x ⬝ᵥ p =
      coeff rate (pairedCommand rate b (k, a)) y ⬝ᵥ q) : x = y := by
  have h (a : Fin 2) : p k * Real.sinh ((pairedCommand rate b (k, a) * rate k - Real.log 2) +
      x * rate k) = q k * Real.sinh ((pairedCommand rate b (k, a) * rate k - Real.log 2) +
      y * rate k) := by
    have hs := hpair a
    rw [leading_read k a hb hx hr hgap hprevp, leading_read k a hb hy hr hgap hprevq, coeff, coeff,
      max_eq_right (active_arg_pos a hb hx hr horder (le_refl k)).le,
      max_eq_right (active_arg_pos a hb hy hr horder (le_refl k)).le] at hs
    have harg (z : ℝ) : (pairedCommand rate b (k, a) + z) * rate k - Real.log 2 =
        (pairedCommand rate b (k, a) * rate k - Real.log 2) + z * rate k := by ring
    simp only [harg, mul_assoc] at hs
    simpa only [mul_comm (p k), mul_comm (q k)] using mul_left_cancel₀ gain_positive.ne' hs
  have hlt : pairedCommand rate b (k, 0) * rate k - Real.log 2 <
      pairedCommand rate b (k, 1) * rate k - Real.log 2 := by
    apply sub_lt_sub_right (mul_lt_mul_of_pos_right ?_ (hr k))
    simp [pairedCommand]
    linarith
  exact mul_right_cancel₀ (hr k).ne' (sinh_two_points hlt hp hq (h 0) (h 1))

private theorem last_mass {p : Fin (n + 1) → ℝ} (k : Fin (n + 1)) (hk : k.val = n)
    (hprev : ∀ j < k, p j = 0) (hp : ∑ j, p j = 1) : p k = 1 := by
  have hsum : (∑ j, p j) = p k := by
    apply Finset.sum_eq_single k
    · intro j _ hj
      apply hprev
      have hval : j.val ≠ k.val := fun h => hj (Fin.ext h)
      exact show j.val < k.val by omega
    · simp
  exact hsum.symm.trans hp

private theorem scan_identifies (rate : Fin (n + 1) → ℝ) (b : ℝ)
    (hb : 0 < b) (hr : ∀ j, 0 < rate j)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i)
    (p q : Fin (n + 1) → ℝ) (x y : ℝ) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hsame : transcript (coeff rate) (scanCommand rate b) p x (n + 1) =
      transcript (coeff rate) (scanCommand rate b) q y (n + 1)) :
    p = q ∧ x = y := by
  have horder : StrictAnti rate := by
    intro i j hij
    by_contra! h
    have hle : activation rate j ≤ activation rate i :=
      div_le_div_of_nonneg_left log_positive.le (hr i) h
    linarith [hgap i j hij]
  obtain ⟨k, hpk, hpzero⟩ := find_first_positive hp hp1
  obtain ⟨j, hqj, hqzero⟩ := find_first_positive hq hq1
  have hpFirst := transcript_first k hb hx hr horder hgap hpk hpzero
  have hqFirst := transcript_first j hb hy hr horder hgap hqj hqzero
  have hjk : j = k := by
    apply Fin.ext
    have h := congrArg (List.findIdx? (fun z : ℝ => decide (0 < z))) hsame
    rw [hpFirst, hqFirst, ite_eq_right (by omega), ite_eq_right (by omega)] at h
    exact (Option.some.inj h).symm
  subst j
  have hrow (i : Fin (n + 1)) (hi : i.val < n ∨ i ≤ k) :
      coeff rate (pairedCommand rate b (i, 0)) x ⬝ᵥ p =
      coeff rate (pairedCommand rate b (i, 0)) y ⬝ᵥ q :=
    readout_for_row hsame k hb hx hr horder hgap hpk hpzero i hi
  by_cases hk : k.val < n
  · have hsecond :
        coeff rate (pairedCommand rate b (k, 1)) x ⬝ᵥ p =
        coeff rate (pairedCommand rate b (k, 1)) y ⬝ᵥ q := by
      apply read_at_step hsame (k.val + 1) (by omega)
      have hf := hpFirst (k.val + 1)
      simp only [ite_eq_right (show ¬k.val + 1 ≤ k.val by omega)] at hf
      simp [scanCommand, commandIndex, hf, transcript_length, Nat.mod_eq_of_lt k.isLt]
    have hxy := offset_eq_from_pair k hb hx hy hr horder hgap hpk hqj hpzero hqzero (by
      intro i
      fin_cases i
      · exact hrow k (.inr le_rfl)
      · exact hsecond)
    subst y
    have hprefix (m : ℕ) (hm : m < n) :
        p ⟨m, by omega⟩ = q ⟨m, by omega⟩ := by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        let i : Fin (n + 1) := ⟨m, by omega⟩
        refine mass_eq_of_prefix i hb hx hr horder hgap ?_ (hrow i (.inl hm))
        intro a ha
        exact ih a.val ha (lt_trans ha hm)
    refine ⟨funext fun i => ?_, rfl⟩
    by_cases hi : i.val < n
    · exact hprefix i.val hi
    · have hdiff : (∑ j, (p j - q j)) = 0 := by
        rw [Finset.sum_sub_distrib, hp1, hq1, sub_self]
      have htotal : (∑ j, (p j - q j)) = p i - q i := by
        apply Finset.sum_eq_single i
        · intro j _ hj
          apply sub_eq_zero.mpr
          have hval : j.val ≠ i.val := fun h => hj (Fin.ext h)
          exact hprefix j.val (by omega)
        · simp
      exact sub_eq_zero.mp (htotal.symm.trans hdiff)
  · have hkl : k.val = n := by omega
    have hpm := last_mass k hkl hpzero hp1
    have hqm := last_mass k hkl hqzero hq1
    have hr0 := hrow k (.inr le_rfl)
    rw [leading_read k 0 hb hx hr hgap hpzero, leading_read k 0 hb hy hr hgap hqzero,
      hpm, hqm, mul_one, mul_one, coeff, coeff,
      max_eq_right (active_arg_pos 0 hb hx hr horder (le_refl k)).le,
      max_eq_right (active_arg_pos 0 hb hy hr horder (le_refl k)).le] at hr0
    have hargs := Real.sinh_injective (mul_left_cancel₀ gain_positive.ne' hr0)
    have htime : pairedCommand rate b (k, 0) + x = pairedCommand rate b (k, 0) + y :=
      mul_right_cancel₀ (hr k).ne' (by linarith)
    refine ⟨funext fun i => ?_, add_left_cancel htime⟩
    by_cases hi : i = k
    · simpa [hi] using hpm.trans hqm.symm
    · have hv : i.val ≠ k.val := fun h => hi (Fin.ext h)
      have hik : i < k := show i.val < k.val by omega
      rw [hpzero i hik, hqzero i hik]

private theorem paired_in_window (index : Fin 64 × Fin 2) {x : ℝ} (hx : |x| ≤ offsetBound) :
    Real.log 2 < pairedCommand sortedRate offsetBound index + x ∧
      pairedCommand sortedRate offsetBound index + x < Real.log 3 := by
  have hb : 0 < offsetBound := by norm_num [offsetBound]
  have htime := command_bounds (rate := sortedRate) hb hx index
  have hr := sorted_rate_positive index.1
  have hrate := D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay.rate_bounds
    (descendingOrder index.1)
  change (37 / 50 : ℝ) ≤ sortedRate index.1 ∧ sortedRate index.1 ≤ 1 at hrate
  have hlo : Real.log 2 ≤ activation sortedRate index.1 :=
    (le_div_iff₀ hr).mpr (mul_le_of_le_one_right log_positive.le hrate.2)
  have hhi : activation sortedRate index.1 ≤ (94 / 100 : ℝ) := by
    apply (div_le_iff₀ hr).mpr
    have hmul := mul_le_mul_of_nonneg_left hrate.1 (show (0 : ℝ) ≤ 94 / 100 by norm_num)
    linarith [Real.log_two_lt_d9]
  refine ⟨hlo.trans_lt htime.1, ?_⟩
  have ht : pairedCommand sortedRate offsetBound index + x ≤ (94 / 100 : ℝ) + 4 * offsetBound :=
    htime.2.trans (by linarith)
  refine ht.trans_lt ?_
  have hlog := Real.log_three_gt_d9
  norm_num [offsetBound]
  linarith

private theorem original_transcript (p : Fin 64 → ℝ) (x : ℝ) (m : ℕ) :
    transcript D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay.responseRow
      (scanCommand (n := 63) sortedRate offsetBound) p x m =
    transcript (coeff sortedRate) (scanCommand (n := 63) sortedRate offsetBound)
      (p ∘ descendingOrder) x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [transcript, transcript, ih, read_eq, sorted_mean]
    rfl

private theorem original_scan_identifies (p q : Fin 64 → ℝ) (x y : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1)
    (hx : |x| ≤ offsetBound) (hy : |y| ≤ offsetBound)
    (hsame : transcript D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay.responseRow
        (scanCommand (n := 63) sortedRate offsetBound) p x 64 =
      transcript D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay.responseRow
        (scanCommand (n := 63) sortedRate offsetBound) q y 64) : p = q ∧ x = y := by
  rw [original_transcript, original_transcript] at hsame
  have hb : 0 < offsetBound := by norm_num [offsetBound]
  obtain ⟨hpq, hxy⟩ := scan_identifies sortedRate offsetBound hb sorted_rate_positive
    (fun i j hij => (sorted_activation_gap i j hij).le)
    (p ∘ descendingOrder) (q ∘ descendingOrder) x y
    (fun j => hp (descendingOrder j)) (fun j => hq (descendingOrder j))
    ((descendingOrder.sum_comp p).trans hp1) ((descendingOrder.sum_comp q).trans hq1)
    hx hy hsame
  refine ⟨funext fun i => ?_, hxy⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply]
    using congrFun hpq (descendingOrder.symm i)

/-- The exact adaptive budget is at most one command per rate on the closed simplex. -/
theorem exists_scan_identifies (rate : Fin (n + 1) → ℝ) (b : ℝ)
    (hb : 0 < b) (hr : ∀ j, 0 < rate j)
    (hgap : ∀ i j, i < j → 4 * b ≤ activation rate j - activation rate i) :
    ∃ (coefficient : ℝ → ℝ → Fin (n + 1) → ℝ) (step : List ℝ → ℝ),
      (∀ t x p, coefficient t x ⬝ᵥ p = finiteMean rate p x t) ∧
      (∀ history, ∃ i : Fin (n + 1) × Fin 2, step history = pairedCommand rate b i) ∧
      ∀ (p q : Fin (n + 1) → ℝ) (x y : ℝ), (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) →
        (∑ j, p j) = 1 → (∑ j, q j) = 1 → |x| ≤ b → |y| ≤ b →
        transcript coefficient step p x (n + 1) = transcript coefficient step q y (n + 1) →
        p = q ∧ x = y := by
  refine ⟨coeff rate, scanCommand rate b, fun t x p => read_eq rate p t x, ?_, ?_⟩
  · intro history
    exact ⟨_, rfl⟩
  · exact scan_identifies rate b hb hr hgap

/-- Sixty-four exact adaptive commands in the first-prime window identify the original law. -/
theorem exists_three_clock_scan :
    ∃ (coefficient : ℝ → ℝ → Fin 64 → ℝ) (step : List ℝ → ℝ),
      (∀ t x p, coefficient t x ⬝ᵥ p = mean p x t) ∧
      (∀ history x, |x| ≤ offsetBound →
        Real.log 2 < step history + x ∧ step history + x < Real.log 3) ∧
      ∀ (p q : Fin 64 → ℝ) (x y : ℝ), (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ q j) →
        (∑ j, p j) = 1 → (∑ j, q j) = 1 → |x| ≤ offsetBound → |y| ≤ offsetBound →
        transcript coefficient step p x 64 = transcript coefficient step q y 64 →
        p = q ∧ x = y := by
  refine ⟨D5.S3.Geometry.ProbabilityTransport.ThreeClockDelay.responseRow,
    scanCommand (n := 63) sortedRate offsetBound, fun _ _ _ => rfl, ?_, original_scan_identifies⟩
  intro history x hx
  exact paired_in_window _ hx

end D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget
