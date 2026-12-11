/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorEvenBlocks
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorEvenBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For words in corner and central steps read backwards, u -> 2 + w u and u -> 2 / (1 + u), two inverse central steps send the closed disc |u (1 - w) - 2| <= 2 into its interior when |w| <= 1 and w != 1. Hence for an even word (blocks of central steps of even length), 0 <= rho <= 2 and theta > 1 with back(theta) > 2, no w in the closed unit disc reads back(theta); for an algebraic integer lam in (0, 1) an even word never joins two rationals rho in [0, 2] and r > 2, and every non-trivial rational address of lam has two consecutive corner steps separated by an odd number of central steps. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` sends `t > 2` to `lam * (t - 2)`
(corner step) and `t ≤ 2` to `2 / t - 1` (central step). Reading an orbit backwards along its word
of corner and central steps, with `w = 1 / lam`, the start is `back w ρ l` for the end point `ρ`.

**The disc.** For `‖w‖ ≤ 1` and `w ≠ 1` the closed disc `‖u (1 - w) - 2‖ ≤ 2` through `0` with
centre `2 / (1 - w)` is mapped into itself by the inverse corner step (in the coordinate
`u (1 - w) - 2` it is multiplication by `w`) and into its interior by two inverse central steps. A
single inverse central step maps it into the conjugate disc only.

**Even words.** An even word is built from corner steps and pairs of central steps. Along an even
word starting in `[0, 2]` the read stays in the disc. On the unit circle the disc meets the real
axis in `[0, 2]`; inside, the open mapping theorem pushes the largest real value read above `2` to
the circle, and at `w = 1` the read is smaller than at any `θ > 1`. So `back w ρ l` never equals
`back θ ρ l > 2` for `‖w‖ ≤ 1`.

**Integral multipliers.** For an algebraic integer `lam` in `(0, 1)`, a rational read `r > 2` along
an even word would hold at every conjugate, forcing every conjugate of `lam` into the open unit
disc, which Kronecker's theorem excludes. In a non-trivial rational address the word from the first
to the last corner step therefore cannot be even.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks

open Metric Set IntermediateField
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress

/-- Backward read along a word: `true` is a corner step, `false` a central step; the head of the
list is the first forward step (outermost map). The inverse of a corner step `t ↦ lam (t - 2)` is
`u ↦ 2 + w u` with `w = 1 / lam`, and the inverse of a central step `t ↦ 2 / t - 1` is
`u ↦ 2 / (1 + u)`. -/
def back {F : Type*} [Field F] (w ρ : F) : List Bool → F
  | [] => ρ
  | true :: l => 2 + w * back w ρ l
  | false :: l => 2 / (1 + back w ρ l)

/-- Even words: concatenations of the units `C` and `Z Z`. -/
inductive EvenWord : List Bool → Prop
  | nil : EvenWord []
  | corner {l : List Bool} : EvenWord l → EvenWord (true :: l)
  | central {l : List Bool} : EvenWord l → EvenWord (false :: false :: l)

/-- The polynomial certificate behind E0, in coordinates `u = p + q i`, `1 - w = x + y i`. -/
private theorem disc_key {p q x y : ℝ} (hN : 0 < x ^ 2 + y ^ 2) (hx : x ^ 2 + y ^ 2 ≤ 2 * x)
    (H : (p ^ 2 + q ^ 2) * (x ^ 2 + y ^ 2) ≤ 4 * (p * x - q * y)) :
    ((1 + p) ^ 2 + q ^ 2) * (x ^ 2 + y ^ 2) <
      2 * ((p ^ 2 + 4 * p + 3 + q ^ 2) * x - 2 * q * y) := by
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (p + 1) ^ 2 + q ^ 2 + 2) (sub_nonneg.2 hx),
    mul_pos hN (by positivity : (0 : ℝ) < p ^ 2 + q ^ 2 + 2)]

/-- Let `‖w‖ ≤ 1`, `w ≠ 1` and `u` in the closed disc `‖u (1 - w) - 2‖ ≤ 2` through `0` with centre
`2 / (1 - w)`. Then two inverse central steps are defined at `u` and send it into the open disc. -/
theorem disc_central_two {u w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) (hu : ‖u * (1 - w) - 2‖ ≤ 2) :
    1 + u ≠ 0 ∧ 1 + 2 / (1 + u) ≠ 0 ∧ ‖2 / (1 + 2 / (1 + u)) * (1 - w) - 2‖ < 2 := by
  have hd : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw1)
  have h0 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 hd
  have h1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have h2 : ‖u * (1 - w) - 2‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (u * (1 - w) - 2)]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1 h2
  rw [Complex.normSq_apply] at h0
  simp at h1 h2 h0
  set p := u.re
  set q := u.im
  have hN : 0 < (1 - w.re) ^ 2 + (-w.im) ^ 2 := by nlinarith
  have hx : (1 - w.re) ^ 2 + (-w.im) ^ 2 ≤ 2 * (1 - w.re) := by nlinarith
  have H : (p ^ 2 + q ^ 2) * ((1 - w.re) ^ 2 + (-w.im) ^ 2) ≤
      4 * (p * (1 - w.re) - q * (-w.im)) := by nlinarith
  have key := disc_key hN hx H
  have hu1 : 1 + u ≠ 0 := by
    intro h
    have hp : p = -1 := by
      have := congrArg Complex.re h; simp at this; simp only [p]; linarith
    have hq : q = 0 := by
      have := congrArg Complex.im h; simp at this; simp only [q]; linarith
    rw [hp, hq] at H
    nlinarith
  have hu3 : u + 3 ≠ 0 := by
    intro h
    have hp : p = -3 := by
      have := congrArg Complex.re h; simp at this; simp only [p]; linarith
    have hq : q = 0 := by
      have := congrArg Complex.im h; simp at this; simp only [q]; linarith
    rw [hp, hq] at H
    nlinarith
  have hden : 1 + 2 / (1 + u) ≠ 0 := by
    rw [show 1 + 2 / (1 + u) = (u + 3) / (1 + u) by field_simp; ring]
    exact div_ne_zero hu3 hu1
  refine ⟨hu1, hden, ?_⟩
  have hv : 2 / (1 + 2 / (1 + u)) * (1 - w) - 2 =
      (2 * (1 + u) * (1 - w) - 2 * (u + 3)) / (u + 3) := by
    have e : 2 / (1 + 2 / (1 + u)) = 2 * (1 + u) / (u + 3) := by
      rw [show (1 : ℂ) + 2 / (1 + u) = (u + 3) / (1 + u) by field_simp; ring,
        div_div_eq_mul_div]
    rw [e, eq_div_iff hu3]
    field_simp
  rw [hv, norm_div, div_lt_iff₀ (norm_pos_iff.2 hu3)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith [key]

/-- `back` commutes with ring homomorphisms between fields. -/
private theorem map_back {F F' : Type*} [Field F] [Field F'] (φ : F →+* F') (w ρ : F) :
    ∀ l : List Bool, φ (back w ρ l) = back (φ w) (φ ρ) l
  | [] => rfl
  | true :: l => by simp [back, map_back φ w ρ l, map_ofNat φ 2]
  | false :: l => by simp [back, map_div₀, map_back φ w ρ l, map_ofNat φ 2]

private theorem back_ofReal (x ρ : ℝ) (l : List Bool) :
    ((back x ρ l : ℝ) : ℂ) = back (x : ℂ) (ρ : ℂ) l :=
  map_back Complex.ofRealHom x ρ l

/-- Invariance of the disc `‖u * (1 - w) - 2‖ ≤ 2` along an even word. -/
private theorem back_inv {l : List Bool} (hl : EvenWord l) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ 1) : ‖back w (ρ : ℂ) l * (1 - w) - 2‖ ≤ 2 := by
  induction hl with
  | nil =>
    simp only [back]
    calc ‖(ρ : ℂ) * (1 - w) - 2‖ = ‖((ρ - 2 : ℝ) : ℂ) - (ρ : ℂ) * w‖ := by
          congr 1; push_cast; ring
      _ ≤ ‖((ρ - 2 : ℝ) : ℂ)‖ + ‖(ρ : ℂ) * w‖ := norm_sub_le _ _
      _ ≤ 2 := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonpos (by linarith), abs_of_nonneg hρ0]
          nlinarith
  | corner _ ih =>
    simp only [back]
    rw [show ∀ u : ℂ, (2 + w * u) * (1 - w) - 2 = w * (u * (1 - w) - 2) from fun u => by ring,
      norm_mul]
    calc ‖w‖ * _ ≤ 1 * 2 := mul_le_mul hw ih (norm_nonneg _) zero_le_one
      _ = 2 := by norm_num
  | central _ ih =>
    simp only [back]
    exact (disc_central_two hw hw1 ih).2.2.le

private theorem back_nonneg {x ρ : ℝ} (hx : 0 ≤ x) (hρ : 0 ≤ ρ) : ∀ l : List Bool, 0 ≤ back x ρ l
  | [] => hρ
  | true :: l => by
    simp only [back]; have := back_nonneg hx hρ l; positivity
  | false :: l => by
    simp only [back]; have := back_nonneg hx hρ l; positivity

private theorem central2_eq {v : ℝ} (hv : 0 ≤ v) :
    2 / (1 + 2 / (1 + v)) = (2 * v + 2) / (v + 3) := by
  have h1 : (1 + v) ≠ 0 := by positivity
  rw [show (1 : ℝ) + 2 / (1 + v) = (v + 3) / (1 + v) by field_simp; ring, div_div_eq_mul_div]
  ring

/-- On the real axis: `back 1 ≤ back θ`, and equality forces the value to be at most `2`. -/
private theorem back_mono {l : List Bool} (hl : EvenWord l) {ρ θ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2)
    (hθ : 1 < θ) : back 1 ρ l ≤ back θ ρ l ∧ (back 1 ρ l = back θ ρ l → back θ ρ l ≤ 2) := by
  induction hl with
  | nil => exact ⟨le_rfl, fun _ => hρ2⟩
  | @corner l _ ih =>
    simp only [back]
    have h1 := back_nonneg zero_le_one hρ0 l
    have hθl := back_nonneg (by linarith : (0 : ℝ) ≤ θ) hρ0 l
    obtain ⟨hle, _⟩ := ih
    refine ⟨by nlinarith, fun he => ?_⟩
    have : back θ ρ l = 0 := by nlinarith
    rw [this]; norm_num
  | @central l _ ih =>
    simp only [back]
    have h1 := back_nonneg zero_le_one hρ0 l
    have hθl := back_nonneg (by linarith : (0 : ℝ) ≤ θ) hρ0 l
    obtain ⟨hle, _⟩ := ih
    rw [central2_eq h1, central2_eq hθl]
    refine ⟨?_, fun _ => ?_⟩
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith

/-- The two denominators of a central pair are non-zero on the closed unit disc. -/
private theorem den_ne {l : List Bool} (hl : EvenWord l) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 + back w (ρ : ℂ) l ≠ 0 ∧ 1 + 2 / (1 + back w (ρ : ℂ) l) ≠ 0 := by
  by_cases hw1 : w = 1
  · subst hw1
    have hv := back_nonneg zero_le_one hρ0 l
    have e : back (1 : ℂ) (ρ : ℂ) l = ((back 1 ρ l : ℝ) : ℂ) := by
      rw [back_ofReal]; push_cast; rfl
    rw [e]
    constructor
    · exact_mod_cast (by positivity : (0 : ℝ) < 1 + back 1 ρ l).ne'
    · exact_mod_cast (by positivity : (0 : ℝ) < 1 + 2 / (1 + back 1 ρ l)).ne'
  · have := disc_central_two hw hw1 (back_inv hl hρ0 hρ2 hw hw1)
    exact ⟨this.1, this.2.1⟩

/-- Regularity: continuous on the closed disc, holomorphic on the open disc. -/
private theorem back_reg {l : List Bool} (hl : EvenWord l) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) :
    ContinuousOn (fun w : ℂ => back w (ρ : ℂ) l) (closedBall 0 1) ∧
      DifferentiableOn ℂ (fun w : ℂ => back w (ρ : ℂ) l) (ball 0 1) := by
  induction hl with
  | nil => exact ⟨continuousOn_const, differentiableOn_const _⟩
  | corner _ ih =>
    simp only [back]
    exact ⟨continuousOn_const.add (continuousOn_id.mul ih.1),
      (differentiableOn_const _).add (differentiableOn_id.mul ih.2)⟩
  | @central l hl ih =>
    simp only [back]
    have hne : ∀ w ∈ closedBall (0 : ℂ) 1,
        1 + back w (ρ : ℂ) l ≠ 0 ∧ 1 + 2 / (1 + back w (ρ : ℂ) l) ≠ 0 :=
      fun w hw => den_ne hl hρ0 hρ2 (mem_closedBall_zero_iff.1 hw)
    have hne' : ∀ w ∈ ball (0 : ℂ) 1,
        1 + back w (ρ : ℂ) l ≠ 0 ∧ 1 + 2 / (1 + back w (ρ : ℂ) l) ≠ 0 :=
      fun w hw => hne w (ball_subset_closedBall hw)
    exact ⟨continuousOn_const.div (continuousOn_const.add (continuousOn_const.div
        (continuousOn_const.add ih.1) fun w hw => (hne w hw).1)) fun w hw => (hne w hw).2,
      (differentiableOn_const _).div ((differentiableOn_const _).add
        ((differentiableOn_const _).div ((differentiableOn_const _).add ih.2)
          fun w hw => (hne' w hw).1)) fun w hw => (hne' w hw).2⟩

/-- Let `l` be an even word, `0 ≤ ρ ≤ 2`, `θ > 1` and `back θ ρ l > 2`. Then no `w` in the closed
unit disc reads `back θ ρ l` back along `l` from `ρ`. -/
theorem back_ne_of_evenWord {l : List Bool} (hl : EvenWord l) {ρ θ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2)
    (hθ : 1 < θ) (hr : 2 < back θ ρ l) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    back w (ρ : ℂ) l ≠ ((back θ ρ l : ℝ) : ℂ) := by
  intro hEq
  set r := back θ ρ l with hr_def
  set G : ℂ → ℂ := fun w => back w (ρ : ℂ) l with hG
  obtain ⟨hcont, hdiff⟩ := back_reg hl hρ0 hρ2
  have hG1 : G 1 = ((back 1 ρ l : ℝ) : ℂ) := by
    simp only [G]; rw [back_ofReal]; push_cast; rfl
  have hlt1 : back 1 ρ l < r := by
    obtain ⟨hle, heq⟩ := back_mono hl hρ0 hρ2 hθ
    rcases hle.lt_or_eq with h | h
    · exact h
    · exact absurd (heq h) (by linarith)
  set K := G '' closedBall 0 1 with hK_def
  have hK : IsCompact K := (isCompact_closedBall 0 1).image_of_continuousOn hcont
  set S := {t : ℝ | r ≤ t ∧ (t : ℂ) ∈ K} with hS_def
  have hS : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_Ici.inter (hK.isClosed.preimage Complex.continuous_ofReal)
    · obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
      rw [isBounded_iff_forall_norm_le]
      refine ⟨C, fun t ht => ?_⟩
      have := hC _ ht.2
      rwa [Complex.norm_real] at this
  have hne : S.Nonempty := ⟨r, le_rfl, w, mem_closedBall_zero_iff.2 hw, hEq⟩
  obtain ⟨t₀, ⟨ht₀r, w₁, hw₁, hGw₁⟩, hmax⟩ := hS.exists_isGreatest hne
  rcases (mem_closedBall_zero_iff.1 hw₁).lt_or_eq with hlt | heq
  · have han : AnalyticOnNhd ℂ G (ball 0 1) := hdiff.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | hopen
    · have hEqOn : EqOn G (fun _ => c) (closedBall 0 1) :=
        (show EqOn G (fun _ => c) (ball 0 1) from hc).of_subset_closure hcont continuousOn_const
          ball_subset_closedBall (by rw [closure_ball (0 : ℂ) one_ne_zero])
      have e1 := hEqOn (mem_closedBall_zero_iff.2 (by simp) : (1 : ℂ) ∈ closedBall 0 1)
      have e2 := hc w₁ (mem_ball_zero_iff.2 hlt)
      have e3 : ((back 1 ρ l : ℝ) : ℂ) = (t₀ : ℂ) := by
        rw [← hG1, ← hGw₁, e1, e2]
      have := Complex.ofReal_injective e3
      linarith
    · have ho := hopen (ball 0 1) subset_rfl isOpen_ball
      have hmem : (t₀ : ℂ) ∈ G '' ball 0 1 := ⟨w₁, mem_ball_zero_iff.2 hlt, hGw₁⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho _ hmem
      have hin : ((t₀ + ε / 2 : ℝ) : ℂ) ∈ G '' ball 0 1 := by
        apply hball
        rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        linarith
      obtain ⟨v, hv, hv'⟩ := hin
      have hS' : t₀ + ε / 2 ∈ S := ⟨by linarith, v, ball_subset_closedBall hv, hv'⟩
      have := hmax hS'
      linarith
  · by_cases hw11 : w₁ = 1
    · subst hw11
      rw [hG1] at hGw₁
      have := Complex.ofReal_injective hGw₁
      linarith
    · have hi := back_inv hl hρ0 hρ2 heq.le hw11
      change ‖G w₁ * (1 - w₁) - 2‖ ≤ 2 at hi
      rw [hGw₁] at hi
      have h2 : ‖(t₀ : ℂ) * (1 - w₁) - 2‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg ((t₀ : ℂ) * (1 - w₁) - 2)]
      have hn : ‖w₁‖ ^ 2 = 1 := by rw [heq]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at h2 hn
      simp at h2 hn
      have hre : w₁.re < 1 := by
        by_contra hc'
        have hc := not_lt.1 hc'
        have hre1 : w₁.re = 1 := by nlinarith
        have him : w₁.im = 0 := by nlinarith
        exact hw11 (Complex.ext (by simp [hre1]) (by simp [him]))
      have ht0 : 0 < t₀ := by linarith
      have hpos : 0 < t₀ * (1 - w₁.re) * (t₀ - 2) :=
        mul_pos (mul_pos ht0 (by linarith)) (by linarith)
      have h3 : t₀ ^ 2 * (w₁.re * w₁.re + w₁.im * w₁.im) = t₀ ^ 2 := by rw [hn]; ring
      nlinarith

/-- Let `lam` be an algebraic integer in `(0, 1)`, `l` an even word and `r`, `ρ` rationals with
`0 ≤ ρ ≤ 2 < r`. Then the backward read of `ρ` along `l` with `w = 1 / lam` is not `r`. -/
theorem evenWord_not_rational {lam : ℝ} (hint : IsIntegral ℤ lam) (h0 : 0 < lam) (h1 : lam < 1)
    {l : List Bool} (hl : EvenWord l) {r ρ : ℚ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) (hr : 2 < r) :
    back (1 / lam) (ρ : ℝ) l ≠ (r : ℝ) := by
  intro h
  set g := AdjoinSimple.gen ℚ lam
  have hQ : IsIntegral ℚ lam := hint.tower_top
  have : FiniteDimensional ℚ ℚ⟮lam⟯ := adjoin.finiteDimensional hQ
  have : NumberField ℚ⟮lam⟯ := ⟨⟩
  have hgi : IsIntegral ℤ g := by
    rw [← isIntegral_algebraMap_iff (A := ℚ⟮lam⟯) (B := ℝ)]
    rw [AdjoinSimple.algebraMap_gen]; exact hint
  have hg0 : g ≠ 0 := by
    intro hg
    have := AdjoinSimple.algebraMap_gen ℚ lam
    rw [show AdjoinSimple.gen ℚ lam = g from rfl, hg, map_zero] at this
    linarith
  have hK : back (1 / g) (ρ : ℚ⟮lam⟯) l = (r : ℚ⟮lam⟯) := by
    apply (algebraMap ℚ⟮lam⟯ ℝ).injective
    rw [map_back, map_div₀, map_one, AdjoinSimple.algebraMap_gen, map_ratCast, map_ratCast]
    exact h
  have hρ0' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ0
  have hρ2' : (ρ : ℝ) ≤ 2 := by exact_mod_cast hρ2
  have hθ : 1 < 1 / lam := by rw [lt_div_iff₀ h0]; linarith
  have hr' : 2 < back (1 / lam) (ρ : ℝ) l := by rw [h]; exact_mod_cast hr
  have hnorm : ∀ φ : ℚ⟮lam⟯ →+* ℂ, ‖φ g‖ ≤ 1 := by
    intro φ
    by_contra hc'
    have hc := not_le.1 hc'
    have hC := congrArg φ hK
    rw [map_back, map_div₀, map_one, map_ratCast, map_ratCast] at hC
    have hw : ‖1 / φ g‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (by linarith)]; exact hc.le
    apply back_ne_of_evenWord hl hρ0' hρ2' hθ hr' hw
    rw [h]
    push_cast
    exact hC
  obtain ⟨k, hk, hgk⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one
    (K := ℚ⟮lam⟯) (A := ℂ) hg0 hgi hnorm
  have := congrArg (algebraMap ℚ⟮lam⟯ ℝ) hgk
  rw [map_pow, AdjoinSimple.algebraMap_gen, map_one] at this
  have := pow_lt_one₀ h0.le h1 hk.ne'
  linarith

/-! ### Words read off an orbit -/

/-- The word of the first `m` steps of the orbit of `t`: `true` for a corner step. -/
private noncomputable def word (lam : ℝ) : ℝ → ℕ → List Bool
  | _, 0 => []
  | t, m + 1 => decide (2 < t) :: word lam (mirrorStep lam t) m

private theorem word_iter (lam u : ℝ) (i k : ℕ) :
    word lam ((mirrorStep lam)^[i] u) (k + 1) =
      decide (2 < (mirrorStep lam)^[i] u) :: word lam ((mirrorStep lam)^[i + 1] u) k := by
  rw [word, Function.iterate_succ_apply']

/-- Reading identity: the start of an orbit is read back from its `m`-th point along its word. -/
private theorem back_word {lam : ℝ} (hlam : lam ≠ 0) : ∀ (m : ℕ) (t : ℝ),
    t = back (1 / lam) ((mirrorStep lam)^[m] t) (word lam t m)
  | 0, t => by simp [word, back]
  | m + 1, t => by
    have ih := back_word hlam m (mirrorStep lam t)
    rw [Function.iterate_succ_apply, word]
    by_cases h : 2 < t
    · rw [decide_eq_true h, back, ← ih]
      simp only [mirrorStep, h, ite_true]
      field_simp
      ring
    · rw [decide_eq_false h, back, ← ih]
      simp only [mirrorStep, h, ite_false]
      rw [add_sub_cancel, div_div_eq_mul_div]
      ring

/-- An even number of central steps in front of an even word gives an even word. -/
private theorem evenWord_falses {lam u : ℝ} (m : ℕ) : ∀ (j s : ℕ),
    (∀ p < 2 * j, (mirrorStep lam)^[s + p] u ≤ 2) →
    EvenWord (word lam ((mirrorStep lam)^[s + 2 * j] u) m) →
    EvenWord (word lam ((mirrorStep lam)^[s] u) (2 * j + m))
  | 0, s, _, h => by simpa using h
  | j + 1, s, hc, h => by
    have h0 : ¬ 2 < (mirrorStep lam)^[s] u := not_lt.2 (by simpa using hc 0 (by omega))
    have h1 : ¬ 2 < (mirrorStep lam)^[s + 1] u := not_lt.2 (hc 1 (by omega))
    have ih := evenWord_falses m j (s + 2)
      (fun p hp => by
        have := hc (p + 2) (by omega); rwa [show s + (p + 2) = s + 2 + p by ring] at this)
      (by rwa [show s + 2 + 2 * j = s + 2 * (j + 1) by ring])
    rw [show 2 * (j + 1) + m = (2 * j + m) + 1 + 1 by ring, word_iter, word_iter,
      decide_eq_false h0, decide_eq_false h1]
    exact EvenWord.central ih

/-- If consecutive corner indices up to the corner index `e` are always an odd distance apart,
the word from any corner index `i ≤ e` through `e` is even. -/
private theorem evenWord_word {lam u : ℝ} {e : ℕ} (he : 2 < (mirrorStep lam)^[e] u)
    (hodd : ∀ a c, a < c → c ≤ e → 2 < (mirrorStep lam)^[a] u → 2 < (mirrorStep lam)^[c] u →
      (∀ i, a < i → i < c → (mirrorStep lam)^[i] u ≤ 2) → ¬ Even (c - a)) :
    ∀ k i, 2 < (mirrorStep lam)^[i] u → i + k = e →
      EvenWord (word lam ((mirrorStep lam)^[i] u) (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi hik
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [word_iter, decide_eq_true hi]
      exact EvenWord.corner EvenWord.nil
    classical
    have hex : ∃ c, i < c ∧ c ≤ e ∧ 2 < (mirrorStep lam)^[c] u := ⟨e, by omega, le_rfl, he⟩
    obtain ⟨hic, hce, hcT⟩ := Nat.find_spec hex
    set c := Nat.find hex with hc_def
    have hmin : ∀ j, i < j → j < c → (mirrorStep lam)^[j] u ≤ 2 := fun j hij hjc => by
      have := Nat.find_min hex hjc
      push Not at this
      exact this hij (by omega)
    obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 (hodd i c hic hce hi hcT hmin)
    have hrest := ih (e - c) (by omega) c hcT (by omega)
    have hfalse := evenWord_falses (lam := lam) (u := u) (e - c + 1) j (i + 1)
      (fun p hp => hmin _ (by omega) (by omega))
      (by rwa [show i + 1 + 2 * j = c by omega])
    rw [word_iter, decide_eq_true hi, show k = 2 * j + (e - c + 1) by omega]
    exact EvenWord.corner hfalse

/-! ### Central runs -/

/-- A run of central steps does not depend on the multiplier. -/
private theorem iterate_central_eq (lam u : ℝ) : ∀ m : ℕ,
    (∀ i < m, (mirrorStep lam)^[i] u ≤ 2) → (mirrorStep lam)^[m] u = (mirrorStep 0)^[m] u
  | 0, _ => rfl
  | m + 1, h => by
    have ih := iterate_central_eq lam u m (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    have hn : ¬ 2 < (mirrorStep lam)^[m] u := not_lt.2 h2
    simp only [mirrorStep, hn, ite_false]

/-- Central steps send rationals to rationals. -/
private theorem iterate_central_rat (lam : ℝ) (u : ℚ) : ∀ m : ℕ,
    (∀ i < m, (mirrorStep lam)^[i] (u : ℝ) ≤ 2) → ∃ ρ : ℚ, (mirrorStep lam)^[m] (u : ℝ) = ρ
  | 0, _ => ⟨u, rfl⟩
  | m + 1, h => by
    obtain ⟨ρ, hρ⟩ := iterate_central_rat lam u m (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    rw [Function.iterate_succ_apply', hρ]
    rw [hρ] at h2
    refine ⟨2 / ρ - 1, ?_⟩
    have hn : ¬ 2 < (ρ : ℝ) := not_lt.2 h2
    simp only [mirrorStep, hn, ite_false]
    push_cast; ring

/-- Central steps have rational preimages: if the end of a central run is rational, so is its
start. -/
private theorem central_run_rat (lam : ℝ) : ∀ (m : ℕ) (u : ℝ),
    (∀ i < m, (mirrorStep lam)^[i] u ≤ 2) → (∃ ρ : ℚ, (mirrorStep lam)^[m] u = ρ) →
      ∃ q : ℚ, u = q
  | 0, u, _, hρ => by
    obtain ⟨ρ, hρ⟩ := hρ; exact ⟨ρ, hρ⟩
  | m + 1, u, h, hρ => by
    have hu : u ≤ 2 := h 0 (by omega)
    have hstep : mirrorStep lam u = 2 / u - 1 := by
      simp only [mirrorStep, not_lt.2 hu, ite_false]
    obtain ⟨ρ', hρ'⟩ := central_run_rat lam m (mirrorStep lam u)
      (fun i hi => by have := h (i + 1) (by omega); rwa [Function.iterate_succ_apply] at this)
      (by rwa [← Function.iterate_succ_apply])
    rw [hstep] at hρ'
    have h2u : 2 / u = (ρ' : ℝ) + 1 := by linarith
    by_cases hz : (ρ' : ℝ) + 1 = 0
    · refine ⟨0, ?_⟩
      rw [hz] at h2u
      rcases div_eq_zero_iff.1 h2u with h | h
      · norm_num at h
      · simp [h]
    · refine ⟨2 / (ρ' + 1), ?_⟩
      have hu0 : u ≠ 0 := by
        intro hu0; rw [hu0, div_zero] at h2u; exact hz h2u.symm
      push_cast
      rw [← h2u]
      field_simp

/-! ### E2 modulo E1 -/

/-- The last step of `odd_central_block`, with the statement of `evenWord_not_rational` as a
hypothesis. -/
private theorem odd_central_block_of {lam : ℝ}
    (hE1 : 0 < lam → ∀ {l : List Bool}, EvenWord l → ∀ {r ρ : ℚ}, 0 ≤ ρ → ρ ≤ 2 → 2 < r →
      back (1 / lam) (ρ : ℝ) l ≠ (r : ℝ))
    (q : ℚ) (n : ℕ)
    (hn : (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2)
    (hq : ¬ (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2)) :
    ∃ a c : ℕ, a < c ∧ c < n ∧ Even (c - a) ∧ 2 < (mirrorStep lam)^[a] (q : ℝ) ∧
      2 < (mirrorStep lam)^[c] (q : ℝ) ∧ ∀ i, a < i → i < c → (mirrorStep lam)^[i] (q : ℝ) ≤ 2 := by
  set T : ℕ → ℝ := fun i => (mirrorStep lam)^[i] (q : ℝ) with hT
  have h0 : 0 < lam := by
    by_contra hle
    push Not at hle
    exact hq ((mirrorStep_hits_iff (Or.inl hle) q).1 ⟨n, hn⟩)
  have hTn : ∃ ρ : ℚ, T n = ρ := by
    rcases hn with h | h
    · exact ⟨1, by simp [T, h]⟩
    · exact ⟨2, by simp [T, h]⟩
  have hTn2 : T n ≤ 2 := by rcases hn with h | h <;> simp only [T, h] <;> norm_num
  have hTn0 : 0 < T n := by rcases hn with h | h <;> simp only [T, h] <;> norm_num
  have hshift : ∀ i k, (mirrorStep lam)^[i] (T k) = T (i + k) := fun i k => by
    simp only [T, Function.iterate_add_apply]
  -- a first corner step
  have hexA : ∃ a, a < n ∧ 2 < T a := by
    by_contra hno
    push Not at hno
    have hc := iterate_central_eq lam q n hno
    apply hq
    refine (mirrorStep_hits_iff (lam := 0) (Or.inl le_rfl) q).1 ⟨n, ?_⟩
    rw [← hc]; exact hn
  classical
  set a := Nat.find hexA with ha_def
  obtain ⟨han, haT⟩ := Nat.find_spec hexA
  have hamin : ∀ i < a, T i ≤ 2 := fun i hi => by
    have := Nat.find_min hexA hi
    push Not at this
    exact this (hi.trans han)
  obtain ⟨r, hr⟩ := iterate_central_rat lam q a hamin
  -- the last corner step
  set P : ℕ → Prop := fun i => 2 < T i with hP
  set e := Nat.findGreatest P (n - 1) with he_def
  have heT : 2 < T e := Nat.findGreatest_spec (P := P) (m := a) (by omega) haT
  have hae : a ≤ e := Nat.le_findGreatest (P := P) (by omega) haT
  have hen : e < n := by have := Nat.findGreatest_le (P := P) (n - 1); omega
  have hafter : ∀ j, e < j → j < n → T j ≤ 2 := fun j hej hjn =>
    not_lt.1 (Nat.findGreatest_is_greatest (P := P) hej (by omega))
  -- the end point `ρ`
  have hcent : ∀ i < n - (e + 1), (mirrorStep lam)^[i] (T (e + 1)) ≤ 2 := fun i hi => by
    rw [hshift]; exact hafter _ (by omega) (by omega)
  have hTend : (mirrorStep lam)^[n - (e + 1)] (T (e + 1)) = T n := by
    rw [hshift, Nat.sub_add_cancel (by omega)]
  obtain ⟨ρn, hρn⟩ := hTn
  obtain ⟨ρ, hρ⟩ := central_run_rat lam (n - (e + 1)) (T (e + 1)) hcent ⟨ρn, hTend.trans hρn⟩
  have hρ2 : ρ ≤ 2 := by
    have : T (e + 1) ≤ 2 := by
      rcases (show e + 1 < n ∨ e + 1 = n by omega) with h | h
      · exact hafter _ (by omega) h
      · rw [h]; exact hTn2
    rw [hρ] at this; exact_mod_cast this
  have hρ0 : 0 ≤ ρ := by
    by_contra hneg
    push Not at hneg
    have hle : T (e + 1) ≤ 0 := by rw [hρ]; exact_mod_cast hneg.le
    have := iterate_nonpos lam hle (n - (e + 1))
    rw [hTend] at this
    linarith
  have hr2 : 2 < r := by
    have : 2 < T a := haT
    rw [show T a = (r : ℝ) from hr] at this; exact_mod_cast this
  -- suppose the conclusion fails
  by_contra hcon
  have hodd : ∀ a' c', a' < c' → c' ≤ e - a → 2 < (mirrorStep lam)^[a'] (T a) →
      2 < (mirrorStep lam)^[c'] (T a) →
      (∀ i, a' < i → i < c' → (mirrorStep lam)^[i] (T a) ≤ 2) → ¬ Even (c' - a') := by
    intro a' c' hac hce ha' hc' hbetween hev
    simp only [hshift] at ha' hc' hbetween
    exact hcon ⟨a' + a, c' + a, by omega, by omega, by rwa [Nat.add_sub_add_right], ha', hc',
      fun i h1 h2 => by
        have := hbetween (i - a) (by omega) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at this⟩
  have heT' : 2 < (mirrorStep lam)^[e - a] (T a) := by
    rw [hshift, Nat.sub_add_cancel hae]; exact heT
  have hEW := evenWord_word heT' hodd (e - a) 0 (by simpa using haT) (by omega)
  simp only [Function.iterate_zero, id] at hEW
  have hread := back_word h0.ne' (e - a + 1) (T a)
  rw [hshift, show e - a + 1 + a = e + 1 by omega, hρ] at hread
  exact hE1 h0 hEW hρ0 hρ2 hr2 (hread.symm.trans hr)

/-- Let `lam < 1` be an algebraic integer and `q` a rational outside the trivial list whose orbit
under `mirrorStep lam` reaches `1` or `2` after `n` steps. Then the orbit has two consecutive corner
steps, at indices `a < c < n`, separated by an odd number `c - a - 1` of central steps. -/
theorem odd_central_block {lam : ℝ} (hint : IsIntegral ℤ lam) (h1 : lam < 1) (q : ℚ) (n : ℕ)
    (hn : (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2)
    (hq : ¬ (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2)) :
    ∃ a c : ℕ, a < c ∧ c < n ∧ Even (c - a) ∧ 2 < (mirrorStep lam)^[a] (q : ℝ) ∧
      2 < (mirrorStep lam)^[c] (q : ℝ) ∧ ∀ i, a < i → i < c → (mirrorStep lam)^[i] (q : ℝ) ≤ 2 :=
  odd_central_block_of (fun h0 => evenWord_not_rational hint h0 h1) q n hn hq

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorEvenBlocks
