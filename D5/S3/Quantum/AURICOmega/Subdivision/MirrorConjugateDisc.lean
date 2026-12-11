/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorConjugateDisc
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorConjugateDisc
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a real multiplier lam and a field embedding of Q(lam), a set containing 1 and 2 and mapped into itself by s -> s / sigma(lam) + 2 and by s -> 2 / (s + 1) blocks every start outside it from reaching 1 or 2 on the mirror line; a two-disc condition on tau = 1 / sigma(lam) produces such a set and excludes all large rational starts, and a one-disc condition with sigma(lam) in the closed left half-plane gives the complete classification of the rational starts that reach 1 or 2. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` sends `t > 2` to `lam * (t - 2)`
(corner step) and `t ≤ 2` to `2 / t - 1` (central step). Every step is a field expression in
`lam` and `t`, so an orbit started in `ℚ⟮lam⟯` stays in `ℚ⟮lam⟯`, and a ring homomorphism
`σ : ℚ⟮lam⟯ →+* L` carries it to a sequence in `L`. Read backwards, the corner step is
`σ x = τ * σ y + 2` with `τ = (σ lam)⁻¹`, and the central step is `σ x = 2 / (σ y + 1)`; with
Lean's division `2 / ((2 / a - 1) + 1) = a` for every `a`, including `a = 0`. Hence a set
`U ⊆ L` that contains `1` and `2` and is mapped into itself by `h s = τ * s + 2` and by
`c s = 2 / (s + 1)` contains every start whose orbit reaches `1` or `2`: a start outside `U`
never reaches them. No hypothesis on `lam` is needed; when `lam = 0` a corner step lands on `0`
and the orbit stays non-positive from then on.

Two-disc condition. For `τ : ℂ`, `0 < d < 1`, `0 < r`, put `R₁ = 1 / (1 - d)` and consider the
discs `ball (h^[k] R₁) (‖τ‖ ^ k * R₁)` and `ball (h^[k] 0) (‖τ‖ ^ k * r)`. The map `h` sends the
`k`-th disc of each kind onto the `(k + 1)`-st. The condition `TwoDisc τ d r` asks of every disc
one of two alternatives: its real parts exceed `-d` (then `c` maps it into `ball R₁ R₁`, since
`Re w > b > 0` implies `‖2 / w - 1 / b‖ < 1 / b`), or it stays at distance more than `2 / r`
from `-1` (then `c` maps it into `ball 0 r`). The union of the discs is then invariant, and for
`‖τ‖ ≤ 1`, `τ ≠ 1` it is bounded through the fixed point `2 / (1 - τ)` of `h`; rationals beyond
the bound have no finite address. An explicit sufficient condition covers `τ = ρ * exp (∓ φ * I)`
close to `1`.

One-disc condition. `OneDisc τ` asks `‖τ‖ ^ k < Re (h^[k] 1)` for `k ≥ 1`. Then the closed discs
`closedBall (h^[k] 1) (‖τ‖ ^ k)` form an invariant set in the open right half-plane together with
`0`. If moreover `σ lam` lies in the closed left half-plane, no point `σ lam * x` with `x > 0`
rational lies in that set, and the orbit of a rational start can only reach `1` or `2` along
central steps, which are the steps of `mirrorStep 0`. This gives the complete classification of
rational starts, with the right-hand side of the frozen `mirrorStep_hits_iff`, which is used at
multiplier `0`. Without any hypothesis on `lam`, the classification holds exactly when no point
`lam * x` with `x > 0` rational reaches `1` or `2`; the ray condition on `U` is one way to
guarantee this. Real conjugates `σ lam < -1` satisfy `OneDisc`, and so does every `τ` with
`‖τ‖ ≤ 1 / 2`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc

open IntermediateField Complex Metric Finset
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open scoped Real

/-! ### The mechanism -/

/-- The central step can always be inverted, including at `0`. -/
private theorem c_inv_central {L : Type*} [Field L] (h2 : (2 : L) ≠ 0) (a : L) :
    2 / ((2 / a - 1) + 1) = a := by
  rw [sub_add_cancel, div_div_cancel₀ h2]

/-- The corner step is inverted by `s ↦ m⁻¹ * s + 2` when `m ≠ 0`. -/
private theorem h_inv_corner {L : Type*} [Field L] {m : L} (hm : m ≠ 0) (a : L) :
    m⁻¹ * (m * (a - 2)) + 2 = a := by
  rw [inv_mul_cancel_left₀ hm, sub_add_cancel]

/-- **Mechanism along a chain.** Let `σ : K →+* L` be a ring homomorphism of fields with
`2 ≠ 0` in `L`, let `lam ≠ 0`, and let `U ⊆ L` be mapped into itself by `s ↦ (σ lam)⁻¹ * s + 2`
and by `s ↦ 2 / (s + 1)`. If `t₀` reaches `t` by corner steps `y = lam * (x - 2)` and central
steps `y = 2 / x - 1` and `σ t ∈ U`, then `σ t₀ ∈ U`. -/
theorem mem_of_reflTransGen {K L : Type*} [Field K] [Field L] (h2 : (2 : L) ≠ 0)
    (σ : K →+* L) {lam : K} (hlam : lam ≠ 0) {U : Set L}
    (hh : ∀ s ∈ U, (σ lam)⁻¹ * s + 2 ∈ U) (hc : ∀ s ∈ U, 2 / (s + 1) ∈ U) {t₀ t : K}
    (h : Relation.ReflTransGen (fun x y : K => y = lam * (x - 2) ∨ y = 2 / x - 1) t₀ t)
    (ht : σ t ∈ U) : σ t₀ ∈ U := by
  have hσl : σ lam ≠ 0 := (map_ne_zero σ).2 hlam
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ht
  | @head x y hxy _ ih =>
    rcases hxy with rfl | rfl
    · have := hh _ ih
      simp only [map_mul, map_sub, map_ofNat] at this
      rwa [h_inv_corner hσl] at this
    · have := hc _ ih
      simp only [map_sub, map_div₀, map_ofNat, map_one] at this
      rwa [c_inv_central h2] at this

/-- A rational number of `ℚ⟮lam⟯`, read in `ℝ`. -/
private theorem coe_ratCast_adjoin (lam : ℝ) (q : ℚ) : (((q : ℚ⟮lam⟯)) : ℝ) = q := by
  change algebraMap ℚ⟮lam⟯ ℝ (q : ℚ⟮lam⟯) = q
  rw [map_ratCast]

/-- If the orbit of `t ∈ ℚ⟮lam⟯` reaches `w` and `σ w ∈ U`, then `σ t ∈ U`; when `lam = 0` the
target must be positive. -/
private theorem mem_of_iterate_eq {lam : ℝ} {L : Type*} [Field L] (h2 : (2 : L) ≠ 0)
    (σ : ℚ⟮lam⟯ →+* L) {U : Set L}
    (hh : ∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U)
    (hc : ∀ s ∈ U, 2 / (s + 1) ∈ U) {w : ℚ⟮lam⟯} (hw : σ w ∈ U)
    (hlw : lam ≠ 0 ∨ 0 < (w : ℝ)) :
    ∀ (n : ℕ) (t : ℚ⟮lam⟯), (mirrorStep lam)^[n] (t : ℝ) = w → σ t ∈ U := by
  set g := AdjoinSimple.gen ℚ lam with hg
  have hgc : (g : ℝ) = lam := AdjoinSimple.coe_gen ℚ lam
  intro n
  induction n with
  | zero =>
    intro t ht
    have : t = w := Subtype.ext ht
    rw [this]; exact hw
  | succ n ih =>
    intro t ht
    rw [Function.iterate_succ_apply] at ht
    by_cases h2t : (2 : ℝ) < t
    · have hm : mirrorStep lam (t : ℝ) = ((g * (t - 2) : ℚ⟮lam⟯) : ℝ) := by
        simp only [mirrorStep, h2t, ite_true]
        push_cast [hgc]; rfl
      rw [hm] at ht
      have hU := ih _ ht
      by_cases hl : lam = 0
      · exfalso
        rcases hlw with hlw | hlw
        · exact hlw hl
        · have h0 : (((g * (t - 2) : ℚ⟮lam⟯)) : ℝ) = 0 := by
            push_cast [hgc, hl]; ring
          have := iterate_nonpos lam h0.le n
          rw [ht] at this; linarith
      · have hg0 : σ g ≠ 0 := by
          refine (map_ne_zero σ).2 ?_
          intro h; apply hl; rw [← hgc, h]; rfl
        have := hh _ hU
        simp only [map_mul, map_sub, map_ofNat] at this
        rwa [h_inv_corner hg0] at this
    · have hm : mirrorStep lam (t : ℝ) = ((2 / t - 1 : ℚ⟮lam⟯) : ℝ) := by
        simp only [mirrorStep, h2t, ite_false]
        push_cast; rfl
      rw [hm] at ht
      have := hc _ (ih _ ht)
      simp only [map_sub, map_div₀, map_ofNat, map_one] at this
      rwa [c_inv_central h2] at this

/-- **Mechanism on the mirror line.** Let `lam` be real, `σ : ℚ⟮lam⟯ →+* L` a ring
homomorphism into a field (necessarily of characteristic zero), and `U ⊆ L` a set containing
`1` and `2` and mapped into itself by `s ↦ (σ lam)⁻¹ * s + 2` and by `s ↦ 2 / (s + 1)`. A start
`t₀ ∈ ℚ⟮lam⟯` with `σ t₀ ∉ U` never reaches `1` or `2` under `mirrorStep lam`. -/
theorem mirrorStep_iterate_ne_of_not_mem {lam : ℝ} {L : Type*} [Field L]
    (σ : ℚ⟮lam⟯ →+* L) {U : Set L} (h1U : (1 : L) ∈ U) (h2U : (2 : L) ∈ U)
    (hh : ∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U)
    (hc : ∀ s ∈ U, 2 / (s + 1) ∈ U) {t₀ : ℚ⟮lam⟯} (ht₀ : σ t₀ ∉ U) (n : ℕ) :
    (mirrorStep lam)^[n] (t₀ : ℝ) ≠ 1 ∧ (mirrorStep lam)^[n] (t₀ : ℝ) ≠ 2 := by
  have h2 : (2 : L) ≠ 0 := by
    have := (map_ne_zero σ).2 (two_ne_zero : (2 : ℚ⟮lam⟯) ≠ 0)
    rwa [map_ofNat] at this
  have e1 : ((1 : ℚ⟮lam⟯) : ℝ) = 1 := rfl
  have e2 : ((2 : ℚ⟮lam⟯) : ℝ) = 2 := by
    change algebraMap ℚ⟮lam⟯ ℝ 2 = 2; rw [map_ofNat]
  refine ⟨fun h => ht₀ ?_, fun h => ht₀ ?_⟩
  · refine mem_of_iterate_eq h2 σ hh hc (w := 1) (by rw [map_one]; exact h1U)
      (Or.inr (by rw [e1]; norm_num)) n _ ?_
    rw [h, e1]
  · refine mem_of_iterate_eq h2 σ hh hc (w := 2) (by rw [map_ofNat]; exact h2U)
      (Or.inr (by rw [e2]; norm_num)) n _ ?_
    rw [h, e2]

/-! ### The two-disc condition -/

/-- **Two-disc condition.** With `R₁ = 1 / (1 - d)` and `h s = τ * s + 2`, for every `k` the disc
around `h^[k] R₁` of radius `‖τ‖ ^ k * R₁` and the disc around `h^[k] 0` of radius
`‖τ‖ ^ k * r` each have real parts above `-d` or stay at distance at least `2 / r` from `-1`. -/
def TwoDisc (τ : ℂ) (d r : ℝ) : Prop :=
  ∀ k : ℕ,
    (((fun s : ℂ => τ * s + 2)^[k] ((1 / (1 - d) : ℝ) : ℂ)).re
          - ‖τ‖ ^ k * (1 / (1 - d)) ≥ -d ∨
      ‖(fun s : ℂ => τ * s + 2)^[k] ((1 / (1 - d) : ℝ) : ℂ) + 1‖
          - ‖τ‖ ^ k * (1 / (1 - d)) ≥ 2 / r) ∧
    (((fun s : ℂ => τ * s + 2)^[k] (0 : ℂ)).re - ‖τ‖ ^ k * r ≥ -d ∨
      ‖(fun s : ℂ => τ * s + 2)^[k] (0 : ℂ) + 1‖ - ‖τ‖ ^ k * r ≥ 2 / r)

/-- The union of the discs of the two-disc condition. -/
def twoDiscSet (τ : ℂ) (d r : ℝ) : Set ℂ :=
  ⋃ k : ℕ,
    (ball ((fun s : ℂ => τ * s + 2)^[k] ((1 / (1 - d) : ℝ) : ℂ)) (‖τ‖ ^ k * (1 / (1 - d))) ∪
      ball ((fun s : ℂ => τ * s + 2)^[k] (0 : ℂ)) (‖τ‖ ^ k * r))

/-- Half-plane step: if `Re w > b > 0` then `‖2 / w - 1 / b‖ < 1 / b`. -/
private theorem halfplane (w : ℂ) (b : ℝ) (hb : 0 < b) (hw : b < w.re) :
    ‖2 / w - 1 / (b : ℂ)‖ < 1 / b := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw; linarith
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have key : ‖2 * (b : ℂ) - w‖ < ‖w‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  have heq : 2 / w - 1 / (b : ℂ) = (2 * (b : ℂ) - w) / ((b : ℂ) * w) := by
    field_simp
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
    div_lt_div_iff₀ (mul_pos hb hwpos) hb]
  nlinarith

/-- The central step on one disc satisfying one of the two alternatives. -/
private theorem c_step (d r : ℝ) (hd1 : d < 1) (hr : 0 < r) (z s : ℂ) (R : ℝ)
    (hs : s ∈ ball z R) (hAB : z.re - R ≥ -d ∨ ‖z + 1‖ - R ≥ 2 / r) :
    2 / (s + 1) ∈ ball (((1 / (1 - d) : ℝ)) : ℂ) (1 / (1 - d)) ∪ ball (0 : ℂ) r := by
  rw [mem_ball, dist_eq_norm] at hs
  rcases hAB with hA | hB
  · left
    have hre : |(s - z).re| ≤ ‖s - z‖ := Complex.abs_re_le_norm _
    have h1 : (s - z).re = s.re - z.re := by simp
    have hsre : -d < s.re := by
      have := (abs_le.mp hre).1; rw [h1] at this; linarith
    have := halfplane (s + 1) (1 - d) (by linarith) (by simp; linarith)
    rw [mem_ball, dist_eq_norm]
    push_cast
    simpa using this
  · right
    have h1 : ‖z + 1‖ ≤ ‖s + 1‖ + ‖s - z‖ := by
      have : z + 1 = (s + 1) - (s - z) := by ring
      rw [this]; exact norm_sub_le _ _
    have h2 : 2 / r < ‖s + 1‖ := by linarith
    have h2r : 0 < 2 / r := by positivity
    have hpos : 0 < ‖s + 1‖ := by linarith
    rw [mem_ball, dist_zero_right, norm_div]
    simp only [Complex.norm_ofNat]
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hr] at h2
    linarith

/-- `-1` lies in no disc satisfying one of the two alternatives. -/
private theorem neg_one_not_mem (d r : ℝ) (hd1 : d < 1) (hr : 0 < r) (z : ℂ) (R : ℝ)
    (hAB : z.re - R ≥ -d ∨ ‖z + 1‖ - R ≥ 2 / r) : (-1 : ℂ) ∉ ball z R := by
  intro hs
  rw [mem_ball, dist_eq_norm] at hs
  rcases hAB with hA | hB
  · have hre : |(-1 - z).re| ≤ ‖-1 - z‖ := Complex.abs_re_le_norm _
    have h1 : (-1 - z).re = -1 - z.re := by simp
    have := (abs_le.mp hre).1; rw [h1] at this; linarith
  · have h1 : ‖z + 1‖ = ‖-1 - z‖ := by
      rw [← norm_neg]; congr 1; ring
    have h2r : 0 < 2 / r := by positivity
    linarith

/-- The map `h` sends a disc onto the next one. -/
private theorem h_step (τ : ℂ) (a s : ℂ) (R : ℝ) (hτ : τ ≠ 0) (hs : s ∈ ball a R) :
    τ * s + 2 ∈ ball (τ * a + 2) (‖τ‖ * R) := by
  rw [mem_ball, dist_eq_norm] at *
  have : τ * s + 2 - (τ * a + 2) = τ * (s - a) := by ring
  rw [this, norm_mul]
  exact mul_lt_mul_of_pos_left hs (norm_pos_iff.mpr hτ)

/-- **Invariance of the two-disc set.** Under `TwoDisc τ d r` with `d < 1` and `0 < r`, the
union of the discs contains `1` and `2`, does not contain `-1`, and is mapped into itself by
`s ↦ τ * s + 2` and by `s ↦ 2 / (s + 1)`. Nothing is assumed of `τ`. -/
theorem twoDiscSet_invariant (τ : ℂ) {d r : ℝ} (hd1 : d < 1) (hr : 0 < r)
    (H : TwoDisc τ d r) :
    (1 : ℂ) ∈ twoDiscSet τ d r ∧ (2 : ℂ) ∈ twoDiscSet τ d r ∧ (-1 : ℂ) ∉ twoDiscSet τ d r ∧
      (∀ s ∈ twoDiscSet τ d r, τ * s + 2 ∈ twoDiscSet τ d r) ∧
      (∀ s ∈ twoDiscSet τ d r, 2 / (s + 1) ∈ twoDiscSet τ d r) := by
  set R1 : ℝ := 1 / (1 - d) with hR1def
  have hb : 0 < 1 - d := by linarith
  -- the condition at the disc around `0` of index `0` forces `r ≤ d`, so `0 < d`
  have hd0 : 0 < d := by
    rcases (H 0).2 with hA | hB
    · simp at hA; linarith
    · simp at hB
      rw [div_le_iff₀ hr] at hB
      nlinarith [sq_nonneg (r - 1 / 2)]
  have hR1 : 1 < R1 := by
    rw [hR1def, lt_div_iff₀ hb]; linarith
  have hD0 : ∀ s, s ∈ ball (R1 : ℂ) R1 → s ∈ twoDiscSet τ d r := by
    intro s hs
    refine Set.mem_iUnion.mpr ⟨0, Or.inl ?_⟩
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    exact hs
  have hE0 : ∀ s, s ∈ ball (0 : ℂ) r → s ∈ twoDiscSet τ d r := by
    intro s hs
    refine Set.mem_iUnion.mpr ⟨0, Or.inr ?_⟩
    simpa using hs
  have h2 : (2 : ℂ) ∈ twoDiscSet τ d r := by
    apply hD0
    rw [mem_ball, dist_eq_norm]
    have : (2 : ℂ) - (R1 : ℂ) = ((2 - R1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · apply hD0
    rw [mem_ball, dist_eq_norm]
    have : (1 : ℂ) - (R1 : ℂ) = ((1 - R1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  · intro hm
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hm
    obtain ⟨HA, HB⟩ := H k
    rcases hk with hk | hk
    · exact neg_one_not_mem d r hd1 hr _ _ HA hk
    · exact neg_one_not_mem d r hd1 hr _ _ HB hk
  · intro s hs
    by_cases hτ : τ = 0
    · have : τ * s + 2 = 2 := by simp [hτ]
      rw [this]; exact h2
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hs
    refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    rcases hk with hk | hk
    · left
      have := h_step τ _ s _ hτ hk
      simpa [mul_assoc] using this
    · right
      have := h_step τ _ s _ hτ hk
      simpa [mul_assoc] using this
  · intro s hs
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hs
    obtain ⟨HA, HB⟩ := H k
    have key : 2 / (s + 1) ∈ ball ((R1 : ℝ) : ℂ) R1 ∪ ball (0 : ℂ) r := by
      rcases hk with hk | hk
      · exact c_step d r hd1 hr _ s _ hk HA
      · exact c_step d r hd1 hr _ s _ hk HB
    rcases key with hk | hk
    · exact hD0 _ hk
    · exact hE0 _ hk

/-- `h^[k] c₀ - p = τ ^ k * (c₀ - p)` for the fixed point `p = 2 / (1 - τ)` of `h`. -/
private theorem iter_sub_fix (τ c0 : ℂ) (hτ1 : τ ≠ 1) (k : ℕ) :
    (fun s : ℂ => τ * s + 2)^[k] c0 - 2 / (1 - τ) = τ ^ k * (c0 - 2 / (1 - τ)) := by
  have h1 : (1 : ℂ) - τ ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ1)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have e : τ * (fun s : ℂ => τ * s + 2)^[k] c0 + 2 - 2 / (1 - τ)
        = τ * ((fun s : ℂ => τ * s + 2)^[k] c0 - 2 / (1 - τ)) := by
      field_simp; ring
    rw [e, ih]; ring

/-- A point of the `k`-th disc around `h^[k] c₀` of radius `‖τ‖ ^ k * R` lies within
`‖c₀ - p‖ + R` of `p`, and the radius is positive. -/
private theorem norm_sub_fix_lt (τ c0 : ℂ) (R : ℝ) (hτ : ‖τ‖ ≤ 1) (hτ1 : τ ≠ 1) (k : ℕ)
    {s : ℂ} (hs : s ∈ ball ((fun s : ℂ => τ * s + 2)^[k] c0) (‖τ‖ ^ k * R)) :
    0 < R ∧ ‖s - 2 / (1 - τ)‖ < ‖c0 - 2 / (1 - τ)‖ + R := by
  rw [mem_ball, dist_eq_norm] at hs
  have hk0 : 0 ≤ ‖τ‖ ^ k := pow_nonneg (norm_nonneg _) k
  have hk1 : ‖τ‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ
  have hR : 0 < R := by
    by_contra h; push Not at h
    have : ‖τ‖ ^ k * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk0 h
    linarith [norm_nonneg (s - (fun s : ℂ => τ * s + 2)^[k] c0)]
  refine ⟨hR, ?_⟩
  have e : s - 2 / (1 - τ) = (s - (fun s : ℂ => τ * s + 2)^[k] c0)
      + ((fun s : ℂ => τ * s + 2)^[k] c0 - 2 / (1 - τ)) := by ring
  rw [e, iter_sub_fix τ c0 hτ1 k]
  calc ‖(s - (fun s : ℂ => τ * s + 2)^[k] c0) + τ ^ k * (c0 - 2 / (1 - τ))‖
      ≤ ‖s - (fun s : ℂ => τ * s + 2)^[k] c0‖ + ‖τ ^ k * (c0 - 2 / (1 - τ))‖ :=
        norm_add_le _ _
    _ < ‖τ‖ ^ k * R + ‖τ‖ ^ k * ‖c0 - 2 / (1 - τ)‖ := by
        rw [norm_mul, norm_pow]; linarith
    _ ≤ R + ‖c0 - 2 / (1 - τ)‖ := by
        have := mul_le_mul_of_nonneg_right hk1 hR.le
        have := mul_le_mul_of_nonneg_right hk1 (norm_nonneg (c0 - 2 / (1 - τ)))
        linarith
    _ = ‖c0 - 2 / (1 - τ)‖ + R := add_comm _ _

/-- **Size of the two-disc set.** For `‖τ‖ ≤ 1` and `τ ≠ 1`, every point of the union of the
discs has norm less than `4 / ‖1 - τ‖ + max (2 * R₁) r`. The two-disc condition is not used. -/
theorem norm_lt_of_mem_twoDiscSet (τ : ℂ) {d r : ℝ} (hτ : ‖τ‖ ≤ 1) (hτ1 : τ ≠ 1) {s : ℂ}
    (hs : s ∈ twoDiscSet τ d r) :
    ‖s‖ < 4 / ‖1 - τ‖ + max (2 * (1 / (1 - d))) r := by
  have hp : ‖(2 : ℂ) / (1 - τ)‖ = 2 / ‖1 - τ‖ := by rw [norm_div, Complex.norm_ofNat]
  have htri : ‖s‖ ≤ ‖s - 2 / (1 - τ)‖ + ‖(2 : ℂ) / (1 - τ)‖ := by
    have := norm_add_le (s - 2 / (1 - τ)) (2 / (1 - τ)); rwa [sub_add_cancel] at this
  have h4 : 4 / ‖1 - τ‖ = 2 * (2 / ‖1 - τ‖) := by ring
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hs
  rcases hk with hk | hk
  · obtain ⟨hR1, h⟩ := norm_sub_fix_lt τ _ _ hτ hτ1 k hk
    have hc : ‖((1 / (1 - d) : ℝ) : ℂ) - 2 / (1 - τ)‖ ≤ 1 / (1 - d) + 2 / ‖1 - τ‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR1, hp]
    have := le_max_left (2 * (1 / (1 - d))) r
    rw [hp] at htri; linarith
  · obtain ⟨-, h⟩ := norm_sub_fix_lt τ _ _ hτ hτ1 k hk
    rw [zero_sub, norm_neg, hp] at h
    have := le_max_right (2 * (1 / (1 - d))) r
    rw [hp] at htri; linarith

/-- **Two-disc criterion.** Let `σ : ℚ⟮lam⟯ →+* ℂ` and `τ = (σ lam)⁻¹` satisfy `TwoDisc τ d r`
with `d < 1`, `0 < r`, `‖τ‖ ≤ 1`, `τ ≠ 1`. A rational `q ≥ 4 / ‖1 - τ‖ + max (2 * R₁) r` never
reaches `1` or `2` under `mirrorStep lam`. -/
theorem mirrorStep_iterate_ne_of_twoDisc {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {d r : ℝ}
    (hd1 : d < 1) (hr : 0 < r) (H : TwoDisc (σ (AdjoinSimple.gen ℚ lam))⁻¹ d r)
    (hτ : ‖(σ (AdjoinSimple.gen ℚ lam))⁻¹‖ ≤ 1) (hτ1 : (σ (AdjoinSimple.gen ℚ lam))⁻¹ ≠ 1)
    {q : ℚ} (hq : 4 / ‖1 - (σ (AdjoinSimple.gen ℚ lam))⁻¹‖ + max (2 * (1 / (1 - d))) r ≤ q)
    (n : ℕ) : (mirrorStep lam)^[n] (q : ℝ) ≠ 1 ∧ (mirrorStep lam)^[n] (q : ℝ) ≠ 2 := by
  obtain ⟨h1, h2, -, hh, hc⟩ := twoDiscSet_invariant _ hd1 hr H
  rw [← coe_ratCast_adjoin lam q]
  refine mirrorStep_iterate_ne_of_not_mem σ h1 h2 hh hc ?_ n
  rw [map_ratCast]
  intro hmem
  have hlt := norm_lt_of_mem_twoDiscSet _ hτ hτ1 hmem
  have hn : ‖((q : ℚ) : ℂ)‖ = |(q : ℝ)| := by
    rw [show ((q : ℚ) : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hn] at hlt
  have := le_abs_self (q : ℝ)
  linarith

/-! ### A sufficient condition near `1` -/

/-- `h^[k] c₀ = 2 * ∑_{j<k} τ ^ j + c₀ * τ ^ k`. -/
private theorem iter_eq (τ c0 : ℂ) (k : ℕ) :
    (fun s : ℂ => τ * s + 2)^[k] c0 = 2 * ∑ j ∈ range k, τ ^ j + c0 * τ ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]
    ring

private theorem re_tau_pow (ρ φ : ℝ) (j : ℕ) :
    (((ρ : ℂ) * exp (-(φ : ℂ) * I)) ^ j).re = ρ ^ j * Real.cos (j * φ) := by
  rw [mul_pow, ← Complex.exp_nat_mul]
  have : (j : ℂ) * (-(φ : ℂ) * I) = ((-(j * φ) : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Real.cos_neg]

private theorem norm_tau (ρ φ : ℝ) (hρ : 0 < ρ) : ‖(ρ : ℂ) * exp (-(φ : ℂ) * I)‖ = ρ := by
  have : -(φ : ℂ) * I = ((-φ : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hρ, mul_one]

private theorem re_iter (ρ φ c0 : ℝ) (k : ℕ) :
    ((fun s : ℂ => (ρ : ℂ) * exp (-(φ : ℂ) * I) * s + 2)^[k] (c0 : ℂ)).re
      = 2 * ∑ j ∈ range k, ρ ^ j * Real.cos (j * φ) + c0 * (ρ ^ k * Real.cos (k * φ)) := by
  rw [iter_eq, Complex.add_re, Complex.re_ofReal_mul, re_tau_pow]
  have : (2 : ℂ) * ∑ j ∈ range k, ((ρ : ℂ) * exp (-(φ : ℂ) * I)) ^ j
      = ((2 : ℝ) : ℂ) * ∑ j ∈ range k, ((ρ : ℂ) * exp (-(φ : ℂ) * I)) ^ j := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [re_tau_pow]

/-- The first numerical condition near `1` forces `0 < φ`: for `φ ≤ 0` the floor is `0` and the
left side is `1`. -/
private theorem phi_pos_of_N1 {ρ φ : ℝ}
    (N1 : ((⌊π / (3 * φ)⌋₊ : ℝ) + 1) * ρ ^ ⌊π / (3 * φ)⌋₊ ≥ 7) : 0 < φ := by
  by_contra h
  push Not at h
  have : π / (3 * φ) ≤ 0 := div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by linarith)
  rw [Nat.floor_eq_zero.2 (by linarith)] at N1
  norm_num at N1

/-- The second numerical condition near `1` forces `ρ < 1` when `0 < φ`: for `ρ ≥ 1` the factor
`1 - ρ ^ (π / (2 * φ))` is at most `0`. -/
private theorem rho_lt_one_of_N2 {ρ φ : ℝ} (hφ0 : 0 < φ)
    (N2 : ‖2 / (1 - (ρ : ℂ) * exp (-(φ : ℂ) * I))‖ * (1 - ρ ^ (π / (2 * φ))) ≥ 9) : ρ < 1 := by
  by_contra h
  push Not at h
  have h1 : 1 ≤ ρ ^ (π / (2 * φ)) := Real.one_le_rpow h (by positivity)
  have := norm_nonneg (2 / (1 - (ρ : ℂ) * exp (-(φ : ℂ) * I)))
  nlinarith

/-- **Sufficient condition near `1`.** Let `0 < ρ` and `K = ⌊π / (3 * φ)⌋₊`. If
`(K + 1) * ρ ^ K ≥ 7` and `‖2 / (1 - ρ * exp (-φ * I))‖ * (1 - ρ ^ (π / (2 * φ))) ≥ 9`, then
`TwoDisc (ρ * exp (-φ * I)) (1 / 2) (1 / 2)`. The first condition forces `0 < φ`, and then the
second forces `ρ < 1`. -/
theorem twoDisc_of_near_one (ρ φ : ℝ) (hρ0 : 0 < ρ)
    (N1 : ((⌊π / (3 * φ)⌋₊ : ℝ) + 1) * ρ ^ ⌊π / (3 * φ)⌋₊ ≥ 7)
    (N2 : ‖2 / (1 - (ρ : ℂ) * exp (-(φ : ℂ) * I))‖ * (1 - ρ ^ (π / (2 * φ))) ≥ 9) :
    TwoDisc ((ρ : ℂ) * exp (-(φ : ℂ) * I)) (1 / 2) (1 / 2) := by
  have hφ0 : 0 < φ := phi_pos_of_N1 N1
  have hρ1 : ρ < 1 := rho_lt_one_of_N2 hφ0 N2
  set τ : ℂ := (ρ : ℂ) * exp (-(φ : ℂ) * I) with hτdef
  set K : ℕ := ⌊π / (3 * φ)⌋₊ with hKdef
  set p : ℂ := 2 / (1 - τ) with hpdef
  have hnτ : ‖τ‖ = ρ := norm_tau ρ φ hρ0
  have hτ1 : τ ≠ 1 := by
    intro h; rw [h, norm_one] at hnτ; linarith
  have hρk : ∀ k : ℕ, ρ ^ k ≤ 1 := fun k => pow_le_one₀ hρ0.le hρ1.le
  have hρk0 : ∀ k : ℕ, 0 ≤ ρ ^ k := fun k => pow_nonneg hρ0.le k
  have hKφ : (K : ℝ) * φ ≤ π / 3 := by
    have h1 : (K : ℝ) ≤ π / (3 * φ) := Nat.floor_le (by positivity)
    have h2 : (K : ℝ) * φ ≤ π / (3 * φ) * φ := mul_le_mul_of_nonneg_right h1 hφ0.le
    have h3 : π / (3 * φ) * φ = π / 3 := by field_simp
    linarith
  have hcos_half : ∀ j : ℕ, j ≤ K → 1 / 2 ≤ Real.cos (j * φ) := by
    intro j hj
    have hj' : (j : ℝ) * φ ≤ π / 3 := by
      have : (j : ℝ) ≤ K := by exact_mod_cast hj
      nlinarith
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hj'
  have hcos_nonneg : ∀ j : ℕ, (j : ℝ) * φ ≤ π / 2 → 0 ≤ Real.cos (j * φ) := by
    intro j hj
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by have : 0 ≤ (j : ℝ) * φ := by positivity
          linarith [Real.pi_pos]) hj
  have hT : ∀ k : ℕ, 1 + 2 * ∑ j ∈ range k, τ ^ j = 1 + p * (1 - τ ^ k) := by
    intro k
    rw [geom_sum_eq hτ1]
    have h1 : τ - 1 ≠ 0 := sub_ne_zero.mpr hτ1
    have h2 : 1 - τ ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ1)
    rw [hpdef]
    field_simp
    ring
  have hB : ∀ k : ℕ, 8 ≤ ‖1 + 2 * ∑ j ∈ range k, τ ^ j‖ → ∀ c0 R : ℝ, |c0| + R ≤ 4 →
      ‖(fun s : ℂ => τ * s + 2)^[k] (c0 : ℂ) + 1‖ - ‖τ‖ ^ k * R ≥ 2 / (1 / 2) := by
    intro k hk c0 R hcR
    rw [iter_eq, hnτ]
    have e : 2 * ∑ j ∈ range k, τ ^ j + (c0 : ℂ) * τ ^ k + 1
        = (1 + 2 * ∑ j ∈ range k, τ ^ j) + (c0 : ℂ) * τ ^ k := by ring
    rw [e]
    have h1 := norm_sub_le ((1 + 2 * ∑ j ∈ range k, τ ^ j) + (c0 : ℂ) * τ ^ k)
      ((c0 : ℂ) * τ ^ k)
    rw [add_sub_cancel_right] at h1
    have h2 : ‖(c0 : ℂ) * τ ^ k‖ = |c0| * ρ ^ k := by
      rw [norm_mul, norm_pow, hnτ, Complex.norm_real, Real.norm_eq_abs]
    have h3 : (|c0| + R) * ρ ^ k ≤ 4 := by
      have := hρk k
      have : 0 ≤ |c0| + R ∨ |c0| + R < 0 := le_or_gt 0 _
      rcases this with h | h <;> nlinarith [hρk0 k]
    norm_num
    nlinarith
  have hR1 : (1 / (1 - 1 / 2 : ℝ)) = 2 := by norm_num
  intro k
  simp only [hR1]
  by_cases hkK : k ≤ K
  · have hnn : ∀ j ∈ range k, 0 ≤ ρ ^ j * Real.cos (j * φ) := by
      intro j hj
      have : j ≤ K := by have := Finset.mem_range.mp hj; omega
      have := hcos_half j this
      exact mul_nonneg (hρk0 j) (by linarith)
    have hS0 : 0 ≤ ∑ j ∈ range k, ρ ^ j * Real.cos (j * φ) := Finset.sum_nonneg hnn
    constructor
    · left
      rw [re_iter, hnτ]
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; simp
      · have h1 : ρ ^ 0 * Real.cos ((0 : ℕ) * φ) ≤ ∑ j ∈ range k, ρ ^ j * Real.cos (j * φ) :=
          Finset.single_le_sum hnn (Finset.mem_range.mpr hpos)
        simp at h1
        have h2 := hcos_half k hkK
        nlinarith [hρk k, hρk0 k]
    · left
      have := re_iter ρ φ 0 k
      push_cast at this
      rw [this, hnτ]
      nlinarith [hρk k, hρk0 k]
  · have hKk : K + 1 ≤ k := by omega
    have hTk : 8 ≤ ‖1 + 2 * ∑ j ∈ range k, τ ^ j‖ := by
      by_cases hk2 : (k : ℝ) * φ ≤ π / 2
      · have hre : (1 + 2 * ∑ j ∈ range k, τ ^ j).re
            = 1 + 2 * ∑ j ∈ range k, ρ ^ j * Real.cos (j * φ) := by
          have e2 : (2 : ℂ) * ∑ j ∈ range k, τ ^ j = ((2 : ℝ) : ℂ) * ∑ j ∈ range k, τ ^ j := by
            push_cast; rfl
          rw [Complex.add_re, Complex.one_re, e2, Complex.re_ofReal_mul, Complex.re_sum]
          simp only [hτdef, re_tau_pow]
        have hle := Complex.re_le_norm (1 + 2 * ∑ j ∈ range k, τ ^ j)
        rw [hre] at hle
        have hsub : ∑ j ∈ range (K + 1), ρ ^ j * Real.cos (j * φ)
            ≤ ∑ j ∈ range k, ρ ^ j * Real.cos (j * φ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.range_subset_range.mpr hKk
          · intro j hj _
            apply mul_nonneg (hρk0 j)
            apply hcos_nonneg
            have : (j : ℝ) < k := by exact_mod_cast Finset.mem_range.mp hj
            nlinarith
        have hlow : ∑ j ∈ range (K + 1), ρ ^ K * (1 / 2)
            ≤ ∑ j ∈ range (K + 1), ρ ^ j * Real.cos (j * φ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjK : j ≤ K := by have := Finset.mem_range.mp hj; omega
          exact mul_le_mul (pow_le_pow_of_le_one hρ0.le hρ1.le hjK) (hcos_half j hjK)
            (by norm_num) (hρk0 j)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlow
        push_cast at hlow
        nlinarith
      · have hk3 : π / (2 * φ) ≤ (k : ℝ) := by
          rw [div_le_iff₀ (by positivity)]; push Not at hk2; nlinarith
        have hq : ρ ^ k ≤ ρ ^ (π / (2 * φ)) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hk3
        rw [hT k]
        have h1 := norm_sub_le (1 + p * (1 - τ ^ k)) 1
        rw [add_sub_cancel_left, norm_one] at h1
        have h2 := norm_sub_norm_le (1 : ℂ) (τ ^ k)
        rw [norm_one, norm_pow, hnτ] at h2
        rw [norm_mul] at h1
        have hp0 : 0 ≤ ‖p‖ := norm_nonneg _
        nlinarith
    constructor
    · right
      have := hB k hTk 2 2 (by norm_num)
      simpa using this
    · right
      have := hB k hTk 0 (1 / 2) (by norm_num)
      simpa using this

/-- **Criterion near `1`.** Let `σ : ℚ⟮lam⟯ →+* ℂ` with `(σ lam)⁻¹ = ρ * exp (∓ φ * I)`, where
`ρ` and `φ` satisfy the hypotheses of `twoDisc_of_near_one`. A rational
`q ≥ 4 / ‖1 - ρ * exp (-φ * I)‖ + 4` never reaches `1` or `2` under `mirrorStep lam`. -/
theorem mirrorStep_iterate_ne_of_near_one {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) (ρ φ : ℝ)
    (hτ : (σ (AdjoinSimple.gen ℚ lam))⁻¹ = (ρ : ℂ) * exp (-(φ : ℂ) * I) ∨
      (σ (AdjoinSimple.gen ℚ lam))⁻¹ = (ρ : ℂ) * exp ((φ : ℂ) * I))
    (hρ0 : 0 < ρ)
    (N1 : ((⌊π / (3 * φ)⌋₊ : ℝ) + 1) * ρ ^ ⌊π / (3 * φ)⌋₊ ≥ 7)
    (N2 : ‖2 / (1 - (ρ : ℂ) * exp (-(φ : ℂ) * I))‖ * (1 - ρ ^ (π / (2 * φ))) ≥ 9)
    {q : ℚ} (hq : 4 / ‖1 - (ρ : ℂ) * exp (-(φ : ℂ) * I)‖ + 4 ≤ q) (n : ℕ) :
    (mirrorStep lam)^[n] (q : ℝ) ≠ 1 ∧ (mirrorStep lam)^[n] (q : ℝ) ≠ 2 := by
  have hρ1 : ρ < 1 := rho_lt_one_of_N2 (phi_pos_of_N1 N1) N2
  have hn : ‖(ρ : ℂ) * exp (-(φ : ℂ) * I)‖ = ρ := norm_tau ρ φ hρ0
  have hmax : max (2 * (1 / (1 - 1 / 2 : ℝ))) (1 / 2) = 4 := by norm_num
  -- the case `(σ lam)⁻¹ = ρ * exp (-φ * I)`
  have main : ∀ σ' : ℚ⟮lam⟯ →+* ℂ,
      (σ' (AdjoinSimple.gen ℚ lam))⁻¹ = (ρ : ℂ) * exp (-(φ : ℂ) * I) →
      (mirrorStep lam)^[n] (q : ℝ) ≠ 1 ∧ (mirrorStep lam)^[n] (q : ℝ) ≠ 2 := by
    intro σ' hτ'
    refine mirrorStep_iterate_ne_of_twoDisc σ' (d := 1 / 2) (r := 1 / 2) (by norm_num)
      (by norm_num) (by rw [hτ']; exact twoDisc_of_near_one ρ φ hρ0 N1 N2)
      (by rw [hτ', hn]; exact hρ1.le)
      (by rw [hτ']; intro h; rw [h, norm_one] at hn; linarith) ?_ n
    rw [hτ', hmax]; exact hq
  rcases hτ with hτ | hτ
  · exact main σ hτ
  · refine main ((starRingEnd ℂ).comp σ) ?_
    rw [RingHom.comp_apply, ← map_inv₀, hτ, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf

/-! ### Complete classification -/

/-- Along an orbit of `mirrorStep 0` that reaches `1` or `2`, no point exceeds `2`, so the orbit
is also an orbit of `mirrorStep lam`. -/
private theorem iterate_eq_of_hits_zero (lam : ℝ) :
    ∀ (m : ℕ) (x : ℝ), ((mirrorStep 0)^[m] x = 1 ∨ (mirrorStep 0)^[m] x = 2) →
      (mirrorStep lam)^[m] x = (mirrorStep 0)^[m] x := by
  intro m
  induction m with
  | zero => intro x _; rfl
  | succ m ih =>
    intro x hx
    rw [Function.iterate_succ_apply] at hx ⊢
    rw [Function.iterate_succ_apply]
    by_cases h2x : (2 : ℝ) < x
    · exfalso
      have h0 : mirrorStep 0 x = 0 := by simp [mirrorStep, h2x]
      rw [h0] at hx
      have := iterate_nonpos 0 (le_refl (0 : ℝ)) m
      rcases hx with hx | hx <;> rw [hx] at this <;> norm_num at this
    · have hs : mirrorStep lam x = mirrorStep 0 x := by simp [mirrorStep, h2x]
      rw [hs]
      exact ih _ hx

/-- **Reduction of the complete classification.** For every real `lam`, the rational starts that
reach `1` or `2` under `mirrorStep lam` are exactly `q = 1` and the solutions of
`4 * (-2) ^ k * (q - 1) = q + 2` if and only if no point `lam * x` with `x > 0` rational reaches
`1` or `2`. A rational orbit stays rational along central steps, and its first corner step from
`r > 2` lands on `lam * (r - 2)`; conversely `x + 2` is not in the list, since `mirrorStep 0`
sends it to `0`, and its next point under `mirrorStep lam` is `lam * x`. -/
theorem mirrorStep_hits_iff_forall_iff (lam : ℝ) :
    (∀ q : ℚ, (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
        q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2) ↔
      ∀ x : ℚ, 0 < x → ∀ n : ℕ,
        (mirrorStep lam)^[n] (lam * (x : ℝ)) ≠ 1 ∧ (mirrorStep lam)^[n] (lam * (x : ℝ)) ≠ 2 := by
  constructor
  · intro hall x hx n
    have h2 : (2 : ℝ) < ((x + 2 : ℚ) : ℝ) := by
      have : (0 : ℝ) < x := by exact_mod_cast hx
      push_cast; linarith
    have hstep : mirrorStep lam ((x + 2 : ℚ) : ℝ) = lam * (x : ℝ) := by
      simp only [mirrorStep, h2, ite_true]; push_cast; ring
    have hno : ¬ ∃ m : ℕ, (mirrorStep 0)^[m] ((x + 2 : ℚ) : ℝ) = 1 ∨
        (mirrorStep 0)^[m] ((x + 2 : ℚ) : ℝ) = 2 := by
      rintro ⟨m, hm⟩
      cases m with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at hm
        rcases hm with hm | hm <;> rw [hm] at h2 <;> norm_num at h2
      | succ m =>
        rw [Function.iterate_succ_apply] at hm
        have h0 : mirrorStep 0 ((x + 2 : ℚ) : ℝ) = 0 := by
          simp only [mirrorStep, h2, ite_true, zero_mul]
        rw [h0] at hm
        have := iterate_nonpos 0 (le_refl (0 : ℝ)) m
        rcases hm with hm | hm <;> rw [hm] at this <;> norm_num at this
    have hnl : ¬ ∃ m : ℕ, (mirrorStep lam)^[m] ((x + 2 : ℚ) : ℝ) = 1 ∨
        (mirrorStep lam)^[m] ((x + 2 : ℚ) : ℝ) = 2 := fun h =>
      hno ((mirrorStep_hits_iff (lam := 0) (Or.inl le_rfl) (x + 2)).2 ((hall (x + 2)).1 h))
    have hit : ∀ v : ℝ, (mirrorStep lam)^[n] (lam * (x : ℝ)) = v →
        (mirrorStep lam)^[n + 1] ((x + 2 : ℚ) : ℝ) = v := by
      intro v hv
      rw [Function.iterate_succ_apply, hstep]
      exact hv
    exact ⟨fun h => hnl ⟨n + 1, Or.inl (hit 1 h)⟩, fun h => hnl ⟨n + 1, Or.inr (hit 2 h)⟩⟩
  · intro hray q
    rw [← mirrorStep_hits_iff (lam := 0) (Or.inl le_rfl) q]
    constructor
    · rintro ⟨n, hn⟩
      induction n generalizing q with
      | zero => exact ⟨0, hn⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply] at hn
        by_cases h2q : (2 : ℝ) < q
        · exfalso
          have hpos : (0 : ℚ) < q - 2 := by
            have : ((2 : ℚ) : ℝ) < (q : ℝ) := by exact_mod_cast h2q
            have := (Rat.cast_lt (K := ℝ)).1 this
            linarith
          have hm : mirrorStep lam (q : ℝ) = lam * ((q - 2 : ℚ) : ℝ) := by
            simp only [mirrorStep, h2q, ite_true]
            push_cast; ring
          rw [hm] at hn
          rcases hn with hn | hn
          · exact (hray _ hpos n).1 hn
          · exact (hray _ hpos n).2 hn
        · have hs : mirrorStep lam (q : ℝ) = ((2 / q - 1 : ℚ) : ℝ) := by
            simp only [mirrorStep, h2q, ite_false]; push_cast; ring
          rw [hs] at hn
          obtain ⟨m, hm⟩ := ih (2 / q - 1) hn
          refine ⟨m + 1, ?_⟩
          rw [Function.iterate_succ_apply]
          have hs0 : mirrorStep 0 (q : ℝ) = ((2 / q - 1 : ℚ) : ℝ) := by
            simp only [mirrorStep, h2q, ite_false]; push_cast; ring
          rw [hs0]; exact hm
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [iterate_eq_of_hits_zero lam n _ hn]; exact hn⟩

/-- **Complete classification, abstract form.** Let `σ : ℚ⟮lam⟯ →+* L` into a field and
`U ⊆ L` contain `1` and `2`, be mapped into itself by `s ↦ (σ lam)⁻¹ * s + 2` and by
`s ↦ 2 / (s + 1)`, and avoid the ray `σ lam * x`, `x > 0` rational. Then a rational `q` reaches
`1` or `2` under `mirrorStep lam` exactly when `q = 1` or `4 * (-2) ^ k * (q - 1) = q + 2` for
some `k`. -/
theorem mirrorStep_hits_iff_of_ray {lam : ℝ} {L : Type*} [Field L]
    (σ : ℚ⟮lam⟯ →+* L) {U : Set L} (h1U : (1 : L) ∈ U) (h2U : (2 : L) ∈ U)
    (hh : ∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U)
    (hc : ∀ s ∈ U, 2 / (s + 1) ∈ U)
    (hray : ∀ x : ℚ, 0 < x → σ (AdjoinSimple.gen ℚ lam) * (x : L) ∉ U) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  refine (mirrorStep_hits_iff_forall_iff lam).2 (fun x hx n => ?_) q
  have hnot : σ (AdjoinSimple.gen ℚ lam * (x : ℚ⟮lam⟯)) ∉ U := by
    rw [map_mul, map_ratCast]; exact hray x hx
  have hgx : ((AdjoinSimple.gen ℚ lam * (x : ℚ⟮lam⟯) : ℚ⟮lam⟯) : ℝ) = lam * (x : ℝ) := by
    rw [IntermediateField.coe_mul, AdjoinSimple.coe_gen, coe_ratCast_adjoin]
  have := mirrorStep_iterate_ne_of_not_mem σ h1U h2U hh hc hnot n
  rwa [hgx] at this

/-- **One-disc condition.** With `h s = τ * s + 2`, `‖τ‖ ^ k < Re (h^[k] 1)` for every `k ≥ 1`. -/
def OneDisc (τ : ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re

/-- A point of `closedBall 1 1` has positive real part or is `0`. -/
private theorem re_pos_or_eq_zero_of_mem_closedBall_one {s : ℂ} (hs : ‖s - 1‖ ≤ 1) :
    0 < s.re ∨ s = 0 := by
  by_cases hre : 0 < s.re
  · exact Or.inl hre
  right
  push Not at hre
  have h2 : ‖s - 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (s - 1)]
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  simp at h2
  have him : s.im = 0 := by nlinarith
  have hre0 : s.re = 0 := by nlinarith
  exact Complex.ext (by simp [hre0]) (by simp [him])

/-- **Invariance of the one-disc set.** Under `OneDisc τ`, the union `U` of the closed discs
`closedBall (h^[k] 1) (‖τ‖ ^ k)` contains `1` and `2`, is mapped into itself by `s ↦ τ * s + 2`
and by `s ↦ 2 / (s + 1)`, and lies in the open right half-plane together with `0`. Nothing else
is assumed of `τ`. -/
theorem oneDisc_invariant (τ : ℂ) (H : OneDisc τ) {U : Set ℂ}
    (hU : U = ⋃ k : ℕ, closedBall ((fun s : ℂ => τ * s + 2)^[k] 1) (‖τ‖ ^ k)) :
    (1 : ℂ) ∈ U ∧ (2 : ℂ) ∈ U ∧ (∀ s ∈ U, τ * s + 2 ∈ U) ∧ (∀ s ∈ U, 2 / (s + 1) ∈ U) ∧
      ∀ s ∈ U, 0 < s.re ∨ s = 0 := by
  subst hU
  have hD0 : ∀ s : ℂ, ‖s - 1‖ ≤ 1 →
      s ∈ ⋃ k : ℕ, closedBall ((fun s : ℂ => τ * s + 2)^[k] 1) (‖τ‖ ^ k) := by
    intro s hs
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    rw [mem_closedBall, dist_eq_norm]; simpa using hs
  have h2 : (2 : ℂ) ∈ ⋃ k : ℕ, closedBall ((fun s : ℂ => τ * s + 2)^[k] 1) (‖τ‖ ^ k) :=
    hD0 2 (by norm_num)
  have hre : ∀ s ∈ ⋃ k : ℕ, closedBall ((fun s : ℂ => τ * s + 2)^[k] 1) (‖τ‖ ^ k),
      0 < s.re ∨ s = 0 := by
    intro s hs
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hs
    rw [mem_closedBall, dist_eq_norm] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact re_pos_or_eq_zero_of_mem_closedBall_one (by simpa using hk)
    · left
      have hk' := H k hk1
      have h1 : |(s - (fun s : ℂ => τ * s + 2)^[k] 1).re|
          ≤ ‖s - (fun s : ℂ => τ * s + 2)^[k] 1‖ := Complex.abs_re_le_norm _
      rw [Complex.sub_re] at h1
      have := (abs_le.mp (h1.trans hk)).1
      linarith
  refine ⟨hD0 1 (by simp), h2, ?_, ?_, hre⟩
  · intro s hs
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hs
    refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hk ⊢
    rw [Function.iterate_succ_apply', pow_succ']
    have : τ * s + 2 - (τ * (fun s : ℂ => τ * s + 2)^[k] 1 + 2)
        = τ * (s - (fun s : ℂ => τ * s + 2)^[k] 1) := by ring
    rw [this, norm_mul]
    exact mul_le_mul_of_nonneg_left hk (norm_nonneg _)
  · intro s hs
    rcases hre s hs with hpos | rfl
    · apply hD0
      have hs1 : s + 1 ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this; linarith
      have e : 2 / (s + 1) - 1 = (1 - s) / (s + 1) := by
        field_simp; ring
      rw [e, norm_div, div_le_one (norm_pos_iff.mpr hs1)]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp
      nlinarith
    · simpa using h2

/-- **Complete classification for a conjugate in the closed left half-plane.** Let
`σ : ℚ⟮lam⟯ →+* ℂ` with `Re (σ lam) ≤ 0` and `OneDisc (σ lam)⁻¹`. Then a rational `q` reaches
`1` or `2` under `mirrorStep lam` exactly when `q = 1` or `4 * (-2) ^ k * (q - 1) = q + 2` for
some `k`. -/
theorem mirrorStep_hits_iff_of_oneDisc {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ)
    (H : OneDisc (σ (AdjoinSimple.gen ℚ lam))⁻¹) (hre : (σ (AdjoinSimple.gen ℚ lam)).re ≤ 0)
    (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  rcases le_or_gt lam 0 with hl | hl
  · exact mirrorStep_hits_iff (Or.inl hl) q
  obtain ⟨h1, h2, hh, hc, hpos⟩ := oneDisc_invariant _ H rfl
  refine mirrorStep_hits_iff_of_ray σ h1 h2 hh hc ?_ q
  intro x hx hmem
  have hg : σ (AdjoinSimple.gen ℚ lam) ≠ 0 := by
    refine (map_ne_zero σ).2 ?_
    intro h
    have : ((AdjoinSimple.gen ℚ lam : ℚ⟮lam⟯) : ℝ) = 0 := by rw [h]; rfl
    rw [AdjoinSimple.coe_gen] at this
    linarith
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  rcases hpos _ hmem with h | h
  · have e : (σ (AdjoinSimple.gen ℚ lam) * ((x : ℚ) : ℂ)).re
        = (σ (AdjoinSimple.gen ℚ lam)).re * x := by
      rw [show ((x : ℚ) : ℂ) = ((x : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re]
      simp
    rw [e] at h
    nlinarith
  · rcases mul_eq_zero.1 h with h | h
    · exact hg h
    · have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      exact this h

/-- **Real conjugates.** For real `a`, `OneDisc (-a)` holds exactly when `a < 1`. Hence a real
conjugate `σ lam < -1` satisfies both hypotheses of `mirrorStep_hits_iff_of_oneDisc`. -/
theorem oneDisc_neg_real_iff (a : ℝ) : OneDisc ((-a : ℝ) : ℂ) ↔ a < 1 := by
  set f : ℝ → ℝ := fun x => -a * x + 2 with hf
  have hiter : ∀ k : ℕ,
      (fun s : ℂ => ((-a : ℝ) : ℂ) * s + 2)^[k] 1 = ((f^[k] 1 : ℝ) : ℂ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hf]
      push_cast; ring
  have hre : ∀ k : ℕ,
      ((fun s : ℂ => ((-a : ℝ) : ℂ) * s + 2)^[k] 1).re = f^[k] 1 := by
    intro k; rw [hiter, Complex.ofReal_re]
  have hnorm : ‖((-a : ℝ) : ℂ)‖ = |a| := by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
  constructor
  · intro H
    have h1 := H 1 le_rfl
    rw [hre, hnorm, pow_one, Function.iterate_one] at h1
    simp only [hf] at h1
    have := le_abs_self a
    linarith
  intro ha1 k hk
  rw [hre, hnorm]
  rcases le_or_gt 0 a with ha0 | ha0
  · have key : ∀ k : ℕ, 1 ≤ k → a ^ k < f^[k] 1 ∧ f^[k] 1 + a ^ k ≤ 2 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        simp only [Function.iterate_one, hf, pow_one]
        constructor <;> linarith
      | succ k _ ih =>
        rw [Function.iterate_succ_apply', pow_succ]
        obtain ⟨h1, h2⟩ := ih
        simp only [hf]
        constructor <;> nlinarith [pow_nonneg ha0 k]
    rw [abs_of_nonneg ha0]
    exact (key k hk).1
  · have hb0 : 0 < -a := by linarith
    have key : ∀ k : ℕ, (-a) ^ k ≤ f^[k] 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ]; simp only [hf]; nlinarith
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [abs_of_neg ha0, Function.iterate_succ_apply', pow_succ]
    simp only [hf]
    nlinarith [key j, pow_pos hb0 j]

/-- **Face form.** Let `0 < lam` and `σ : ℚ⟮lam⟯ →+* ℂ` with `Re (σ lam) ≤ 0` and
`OneDisc (σ lam)⁻¹`. For reals `a, b > 0` with rational ratio and `P` one of `(a, b, b)`,
`(b, a, b)`, `(b, b, a)`, the face reading with multiplier `1 / lam` started at `P` reaches a
vertex or the centre exactly when `a = b` or `4 * (-2) ^ k * (a - b) = a + 2 * b` for some `k`. -/
theorem face_hits_iff_of_oneDisc {lam : ℝ} (hlam : 0 < lam) (σ : ℚ⟮lam⟯ →+* ℂ)
    (H : OneDisc (σ (AdjoinSimple.gen ℚ lam))⁻¹) (hre : (σ (AdjoinSimple.gen ℚ lam)).re ≤ 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : ∃ q : ℚ, a / b = q)
    {P : ℝ × ℝ × ℝ} (hP : P = (a, b, b) ∨ P = (b, a, b) ∨ P = (b, b, a)) :
    (∃ n : ℕ, IsVertex ((faceStep (1 / lam))^[n] P) ∨ IsCentre ((faceStep (1 / lam))^[n] P)) ↔
      a = b ∨ ∃ k : ℕ, 4 * (-2) ^ k * (a - b) = a + 2 * b := by
  obtain ⟨q, hq⟩ := hq
  exact face_hits_iff_of_mirror_hits_iff hlam ha hb hq
    (mirrorStep_hits_iff_of_oneDisc σ H hre q) hP

/-- **Explicit sufficient condition.** Every `τ` with `‖τ‖ ≤ 1 / 2` satisfies `OneDisc τ`. -/
theorem oneDisc_of_norm_le_half (τ : ℂ) (hτ : ‖τ‖ ≤ 1 / 2) : OneDisc τ := by
  have key : ∀ k : ℕ, 1 ≤ k →
      ‖(fun s : ℂ => τ * s + 2)^[k] 1 - 2‖ + ‖τ‖ ^ k < 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp; linarith
    | succ k _ ih =>
      rw [Function.iterate_succ_apply', add_sub_cancel_right, norm_mul, pow_succ']
      have htri : ‖(fun s : ℂ => τ * s + 2)^[k] 1‖
          ≤ ‖(fun s : ℂ => τ * s + 2)^[k] 1 - 2‖ + 2 := by
        have := norm_add_le ((fun s : ℂ => τ * s + 2)^[k] 1 - 2) 2
        rw [sub_add_cancel, Complex.norm_ofNat] at this; exact this
      have hn := norm_nonneg τ
      have hk0 := pow_nonneg hn k
      nlinarith [norm_nonneg ((fun s : ℂ => τ * s + 2)^[k] 1)]
  intro k hk
  have h := key k hk
  have hre : |((fun s : ℂ => τ * s + 2)^[k] 1 - 2).re|
      ≤ ‖(fun s : ℂ => τ * s + 2)^[k] 1 - 2‖ := Complex.abs_re_le_norm _
  rw [Complex.sub_re] at hre
  have := (abs_le.mp hre).1
  simp at this
  linarith

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
