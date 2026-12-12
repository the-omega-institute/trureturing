/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorFirstReturn
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorFirstReturn
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pairing a point of Q(lam) with its image under an embedding sigma of Q(lam) into a field L, with y = sigma(lam), and moving both by the mirror-line step whose branch is chosen by the real coordinate, a hitting orbit keeps the second coordinate in every set U that contains 1 and 2 and is mapped into itself by h s = s / y + 2 and by c s = 2 / (s + 1), until it hits; so if, for every positive rational x, some step of the paired orbit of (lam x, y x) that is not preceded by the pair (2, 2) has its second coordinate outside U, the rational starts that reach 1 or 2 are exactly those of the trivial list; for L = C and U in the closed right half-plane it suffices that at some such step, if and when the real coordinate under the corner steps first returns to a value at most 2, the second coordinate, moved by as many corner steps s -> y (s - 2), lies outside the closed unit disc about 1. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` sends `t > 2` to `lam * (t - 2)`
(corner step) and `t ≤ 2` to `2 / t - 1` (central step). Let `σ : ℚ⟮lam⟯ →+* L` be an embedding
into a field and `y = σ lam`. The orbit of a point of `ℚ⟮lam⟯` stays in `ℚ⟮lam⟯`, so a real point
and its image under `σ` can be moved together: `pairStep lam y` takes the branch chosen by the
real coordinate and applies the same formula, with `lam` replaced by `y`, to the second
coordinate.

Let `U ⊆ L` contain `1` and `2` and be mapped into itself by `h s = y⁻¹ * s + 2` and by
`c s = 2 / (s + 1)`. By `mirrorStep_iterate_ne_of_not_mem` of `MirrorConjugateDisc`, a point of
`ℚ⟮lam⟯` whose orbit reaches `1` or `2` has its image in `U`. Applied to the later points of the
orbit, this puts the second coordinate of every paired step before the hit in `U`. The pair
`(1, 1)` is fixed by the paired step, so the only pair that can end a hitting orbit early is
`(2, 2)`. This gives the lookahead lemma `mirrorStep_iterate_ne_of_pairStep_not_mem` and the
criterion `mirrorStep_hits_iff_of_pairStep`, which checks the paired orbit of `(lam * x, y * x)`
for every positive rational `x`.

`mirrorStep_hits_iff_of_firstReturn` takes `L = ℂ` and `U` in the closed right half-plane. At a
step of the paired orbit it moves both coordinates by corner steps. If and when the real
coordinate first returns to a value at most `2`, the condition asks that the second coordinate `w`
then be outside the closed unit disc about `1`; the central step sends such a `w` to `2 / w - 1`,
which has negative real part, so it is not in `U`.
-/

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn

open IntermediateField Complex
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc

/-- One mirror-line step on a pair of a real point and a point of `L`: the branch is chosen by
the real coordinate, and the second coordinate follows the same formula with `lam` replaced by
`y`. -/
def pairStep {L : Type*} [Field L] (lam : ℝ) (y : L) (p : ℝ × L) : ℝ × L :=
  if 2 < p.1 then (lam * (p.1 - 2), y * (p.2 - 2)) else (2 / p.1 - 1, 2 / p.2 - 1)

/-- The real coordinate of the paired orbit is the orbit of `mirrorStep lam`. -/
private theorem pairStep_iterate_fst {L : Type*} [Field L] (lam : ℝ) (y : L) (p : ℝ × L)
    (n : ℕ) : ((pairStep lam y)^[n] p).1 = (mirrorStep lam)^[n] p.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    unfold pairStep mirrorStep
    split_ifs <;> rfl

/-- The pair `(1, 1)` is fixed by every iterate of the paired step. -/
private theorem pairStep_iterate_one {L : Type*} [Field L] (lam : ℝ) (y : L) (n : ℕ) :
    (pairStep lam y)^[n] (1, 1) = (1, 1) := by
  refine Function.iterate_fixed ?_ n
  have h : ¬ (2 : ℝ) < (1, (1 : L)).1 := by norm_num
  simp only [pairStep, h, ite_false, div_one]
  norm_num

/-- `2` of `ℚ⟮lam⟯` read in `ℝ`. -/
private theorem coe_two_adjoin (lam : ℝ) : ((2 : ℚ⟮lam⟯) : ℝ) = 2 := by
  change algebraMap ℚ⟮lam⟯ ℝ 2 = 2
  rw [map_ofNat]

/-- The paired orbit of `(t, σ t)` stays of the form `(t', σ t')` with `t' ∈ ℚ⟮lam⟯`. -/
private theorem pairStep_iterate_adjoin {lam : ℝ} {L : Type*} [Field L] (σ : ℚ⟮lam⟯ →+* L)
    (t : ℚ⟮lam⟯) (n : ℕ) : ∃ t' : ℚ⟮lam⟯,
      (pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[n] ((t : ℝ), σ t) = ((t' : ℝ), σ t') := by
  induction n with
  | zero => exact ⟨t, rfl⟩
  | succ n ih =>
    obtain ⟨t', ht'⟩ := ih
    rw [Function.iterate_succ_apply', ht']
    by_cases h : (2 : ℝ) < t'
    · refine ⟨AdjoinSimple.gen ℚ lam * (t' - 2), ?_⟩
      simp only [pairStep, h, ite_true, map_mul, map_sub, map_ofNat]
      congr 1
    · refine ⟨2 / t' - 1, ?_⟩
      simp only [pairStep, h, ite_false, map_sub, map_div₀, map_ofNat, map_one]
      congr 1

/-- A pair `(t, σ t)` whose real coordinate is `1` or `2` is `(1, 1)` or `(2, 2)`. -/
private theorem pair_eq_of_hit {lam : ℝ} {L : Type*} [Field L] (σ : ℚ⟮lam⟯ →+* L)
    (t : ℚ⟮lam⟯) (h : (t : ℝ) = 1 ∨ (t : ℝ) = 2) :
    ((t : ℝ), σ t) = (1, 1) ∨ ((t : ℝ), σ t) = (2, 2) := by
  rcases h with h | h
  · have : t = 1 := Subtype.ext h
    left; rw [this, map_one]; rfl
  · have : t = 2 := Subtype.ext (h.trans (coe_two_adjoin lam).symm)
    right; rw [this, map_ofNat, coe_two_adjoin]

/-- A hit before step `n` that is not at a pair `(2, 2)` makes the `n`-th pair `(1, 1)`. -/
private theorem pairStep_iterate_eq_one {lam : ℝ} {L : Type*} [Field L] (σ : ℚ⟮lam⟯ →+* L)
    {t₀ : ℚ⟮lam⟯} {n N : ℕ} (hNn : N < n)
    (hpre : ∀ m < n,
      (pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[m] ((t₀ : ℝ), σ t₀) ≠ (2, 2))
    (hN : (mirrorStep lam)^[N] (t₀ : ℝ) = 1 ∨ (mirrorStep lam)^[N] (t₀ : ℝ) = 2) :
    (pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[n] ((t₀ : ℝ), σ t₀) = (1, 1) := by
  obtain ⟨t', ht'⟩ := pairStep_iterate_adjoin σ t₀ N
  have hfst := pairStep_iterate_fst lam (σ (AdjoinSimple.gen ℚ lam)) ((t₀ : ℝ), σ t₀) N
  rw [ht'] at hfst
  rw [← hfst] at hN
  obtain ⟨k, rfl⟩ : ∃ k, n = k + N := ⟨n - N, by omega⟩
  rw [Function.iterate_add_apply, ht']
  rcases pair_eq_of_hit σ t' hN with h1 | h2
  · rw [h1, pairStep_iterate_one]
  · exact absurd (ht'.trans h2) (hpre N hNn)

/-- **Lookahead lemma.** If the paired orbit of `(t₀, σ t₀)` reaches, at step `n` and without
passing the pair `(2, 2)` before, a second coordinate outside `U`, the orbit of `t₀` never reaches
`1` or `2`. -/
theorem mirrorStep_iterate_ne_of_pairStep_not_mem {lam : ℝ} {L : Type*} [Field L]
    (σ : ℚ⟮lam⟯ →+* L) {U : Set L} (h1U : (1 : L) ∈ U) (h2U : (2 : L) ∈ U)
    (hh : ∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U)
    (hc : ∀ s ∈ U, 2 / (s + 1) ∈ U) {t₀ : ℚ⟮lam⟯} {n : ℕ}
    (hpre : ∀ m < n,
      (pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[m] ((t₀ : ℝ), σ t₀) ≠ (2, 2))
    (hn : ((pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[n] ((t₀ : ℝ), σ t₀)).2 ∉ U) (N : ℕ) :
    (mirrorStep lam)^[N] (t₀ : ℝ) ≠ 1 ∧ (mirrorStep lam)^[N] (t₀ : ℝ) ≠ 2 := by
  suffices key : ¬ ((mirrorStep lam)^[N] (t₀ : ℝ) = 1 ∨ (mirrorStep lam)^[N] (t₀ : ℝ) = 2) from
    ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩
  intro hN
  rcases lt_or_ge N n with hNn | hNn
  · rw [pairStep_iterate_eq_one σ hNn hpre hN] at hn
    exact hn h1U
  · obtain ⟨t', ht'⟩ := pairStep_iterate_adjoin σ t₀ n
    have hfst := pairStep_iterate_fst lam (σ (AdjoinSimple.gen ℚ lam)) ((t₀ : ℝ), σ t₀) n
    rw [ht'] at hfst hn
    obtain ⟨k, rfl⟩ : ∃ k, N = k + n := ⟨N - n, by omega⟩
    rw [Function.iterate_add_apply, ← hfst] at hN
    have := mirrorStep_iterate_ne_of_not_mem σ h1U h2U hh hc hn k
    rcases hN with h | h
    · exact this.1 h
    · exact this.2 h

/-- The start `lam * x` with its image `σ lam * x`. -/
private theorem pair_gen_mul {lam : ℝ} {L : Type*} [Field L] (σ : ℚ⟮lam⟯ →+* L) (x : ℚ) :
    (((AdjoinSimple.gen ℚ lam * (x : ℚ⟮lam⟯) : ℚ⟮lam⟯) : ℝ),
        σ (AdjoinSimple.gen ℚ lam * (x : ℚ⟮lam⟯))) =
      (lam * (x : ℝ), σ (AdjoinSimple.gen ℚ lam) * (x : L)) := by
  rw [IntermediateField.coe_mul, AdjoinSimple.coe_gen, SubfieldClass.coe_ratCast, map_mul,
    map_ratCast]

/-- **Lookahead criterion.** -/
theorem mirrorStep_hits_iff_of_pairStep {lam : ℝ} {L : Type*} [Field L]
    (σ : ℚ⟮lam⟯ →+* L) {U : Set L} (h1U : (1 : L) ∈ U) (h2U : (2 : L) ∈ U)
    (hh : ∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U)
    (hc : ∀ s ∈ U, 2 / (s + 1) ∈ U)
    (hP : ∀ x : ℚ, 0 < x → ∃ n : ℕ,
      (∀ m < n, (pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[m]
          (lam * (x : ℝ), σ (AdjoinSimple.gen ℚ lam) * (x : L)) ≠ (2, 2)) ∧
        ((pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[n]
          (lam * (x : ℝ), σ (AdjoinSimple.gen ℚ lam) * (x : L))).2 ∉ U)
    (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  refine (mirrorStep_hits_iff_forall_iff lam).2 (fun x hx N => ?_) q
  obtain ⟨n, hpre, hn⟩ := hP x hx
  have hp := pair_gen_mul σ x
  rw [← hp] at hpre hn
  have hfx : ((AdjoinSimple.gen ℚ lam * (x : ℚ⟮lam⟯) : ℚ⟮lam⟯) : ℝ) = lam * (x : ℝ) :=
    congrArg Prod.fst hp
  have := mirrorStep_iterate_ne_of_pairStep_not_mem σ h1U h2U hh hc hpre hn N
  rwa [hfx] at this

/-- On the second coordinate the outside of the closed unit disc about `1` is sent by the central
step to the open left half-plane: `1 < ‖w - 1‖` gives `(2 / w - 1).re < 0`. -/
private theorem re_central_neg {w : ℂ} (hw : 1 < ‖w - 1‖) : (2 / w - 1).re < 0 := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    norm_num at hw
  have hN : 0 < Complex.normSq w := Complex.normSq_pos.2 hw0
  have h1 : 1 < Complex.normSq (w - 1) := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg (w - 1)]
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im] at h1
  rw [Complex.sub_re, Complex.one_re, Complex.div_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, zero_div, add_zero]
  rw [Complex.normSq_apply] at hN ⊢
  rw [sub_neg, div_lt_one hN]
  nlinarith

/-- The corner branch computed in `ℚ⟮lam⟯`, read in `ℝ`. -/
private theorem coe_iter_corner (lam : ℝ) (j : ℕ) (t : ℚ⟮lam⟯) :
    (((fun v : ℚ⟮lam⟯ => AdjoinSimple.gen ℚ lam * (v - 2))^[j] t : ℚ⟮lam⟯) : ℝ) =
      (fun u : ℝ => lam * (u - 2))^[j] (t : ℝ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    change algebraMap ℚ⟮lam⟯ ℝ (AdjoinSimple.gen ℚ lam * (_ - 2)) = _
    rw [map_mul, map_sub, map_ofNat]
    change ((AdjoinSimple.gen ℚ lam : ℚ⟮lam⟯) : ℝ) * _ = _
    rw [AdjoinSimple.coe_gen]
    rfl

/-- The corner branch computed in `ℚ⟮lam⟯`, mapped by `σ`. -/
private theorem map_iter_corner {lam : ℝ} {L : Type*} [Field L] (σ : ℚ⟮lam⟯ →+* L) (j : ℕ)
    (t : ℚ⟮lam⟯) :
    σ ((fun v : ℚ⟮lam⟯ => AdjoinSimple.gen ℚ lam * (v - 2))^[j] t) =
      (fun s : L => σ (AdjoinSimple.gen ℚ lam) * (s - 2))^[j] (σ t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul, map_sub,
      map_ofNat]

/-- Before the first return the orbit of `mirrorStep lam` follows the corner branch. -/
private theorem mirror_iter_eq_corner (lam x : ℝ) (j : ℕ)
    (hj : ∀ i < j, 2 < (fun u : ℝ => lam * (u - 2))^[i] x) :
    ∀ n ≤ j, (mirrorStep lam)^[n] x = (fun u : ℝ => lam * (u - 2))^[n] x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    have h2 := hj n (by omega)
    simp only [mirrorStep, h2, ite_true]

/-- A point of `ℚ⟮lam⟯` whose pair with its image satisfies `FirstReturnOutside` never reaches
`1` or `2`, when `U` lies in the closed right half-plane. -/
private theorem iterate_ne_of_firstReturnOutside {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {U : Set ℂ}
    (h1U : (1 : ℂ) ∈ U) (h2U : (2 : ℂ) ∈ U)
    (hh : ∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U)
    (hc : ∀ s ∈ U, 2 / (s + 1) ∈ U) (hre : ∀ s ∈ U, 0 ≤ s.re) {t : ℚ⟮lam⟯}
    (hout : ∀ j : ℕ, (∀ i < j, 2 < (fun u : ℝ => lam * (u - 2))^[i] (t : ℝ)) →
      (fun u : ℝ => lam * (u - 2))^[j] (t : ℝ) ≤ 2 →
      1 < ‖(fun s : ℂ => σ (AdjoinSimple.gen ℚ lam) * (s - 2))^[j] (σ t) - 1‖) (M : ℕ) :
    ¬ ((mirrorStep lam)^[M] (t : ℝ) = 1 ∨ (mirrorStep lam)^[M] (t : ℝ) = 2) := by
  classical
  intro hM
  by_cases hex : ∃ j, (fun u : ℝ => lam * (u - 2))^[j] (t : ℝ) ≤ 2
  swap
  · push Not at hex
    rw [mirror_iter_eq_corner lam _ M (fun i _ => hex i) M le_rfl] at hM
    have := hex M
    rcases hM with h | h <;> linarith
  obtain ⟨j, hj, hz⟩ : ∃ j, (fun u : ℝ => lam * (u - 2))^[j] (t : ℝ) ≤ 2 ∧
      ∀ i < j, 2 < (fun u : ℝ => lam * (u - 2))^[i] (t : ℝ) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_le.1 (Nat.find_min hex hi)⟩
  have hcorner := mirror_iter_eq_corner lam _ j hz
  rcases lt_or_ge M j with hMj | hMj
  · rw [hcorner M hMj.le] at hM
    have := hz M hMj
    rcases hM with h | h <;> linarith
  set u := (fun v : ℚ⟮lam⟯ => AdjoinSimple.gen ℚ lam * (v - 2))^[j] t with hu
  have hur : (u : ℝ) = (fun u : ℝ => lam * (u - 2))^[j] (t : ℝ) := coe_iter_corner lam j t
  have hw := hout j hz hj
  rw [← map_iter_corner σ j t, ← hu] at hw
  obtain ⟨m, rfl⟩ : ∃ m, M = m + j := ⟨M - j, by omega⟩
  rw [Function.iterate_add_apply, hcorner j le_rfl, ← hur] at hM
  cases m with
  | zero =>
    rcases pair_eq_of_hit σ u hM with h | h
    · rw [(Prod.mk.inj h).2] at hw
      norm_num at hw
    · rw [(Prod.mk.inj h).2] at hw
      norm_num at hw
  | succ m =>
    have hnext : mirrorStep lam (u : ℝ) = ((2 / u - 1 : ℚ⟮lam⟯) : ℝ) := by
      have : ¬ 2 < (u : ℝ) := by rw [hur]; exact not_lt.2 hj
      simp only [mirrorStep, this, ite_false]
      change _ = algebraMap ℚ⟮lam⟯ ℝ (2 / u - 1)
      rw [map_sub, map_div₀, map_ofNat, map_one]
      rfl
    rw [Function.iterate_succ_apply, hnext] at hM
    have hmem : σ (2 / u - 1) ∈ U := by
      by_contra hnot
      have := mirrorStep_iterate_ne_of_not_mem σ h1U h2U hh hc hnot m
      rcases hM with h | h
      · exact this.1 h
      · exact this.2 h
    have h0 := hre _ hmem
    rw [map_sub, map_div₀, map_ofNat, map_one] at h0
    linarith [re_central_neg hw]

/-- If and when the real coordinate, moved by corner steps, first returns to a value at most `2`,
the second coordinate, moved along by the same corner steps, lies outside the closed unit disc
about `1`. -/
def FirstReturnOutside (lam : ℝ) (y : ℂ) (p : ℝ × ℂ) : Prop :=
  ∀ j : ℕ, (∀ i < j, 2 < (fun u : ℝ => lam * (u - 2))^[i] p.1) →
    (fun u : ℝ => lam * (u - 2))^[j] p.1 ≤ 2 →
    1 < ‖(fun s : ℂ => y * (s - 2))^[j] p.2 - 1‖

/-- **First-return criterion.** `U` lies in the closed right half-plane. -/
theorem mirrorStep_hits_iff_of_firstReturn {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ) {U : Set ℂ}
    (h1U : (1 : ℂ) ∈ U) (h2U : (2 : ℂ) ∈ U)
    (hh : ∀ s ∈ U, (σ (AdjoinSimple.gen ℚ lam))⁻¹ * s + 2 ∈ U)
    (hc : ∀ s ∈ U, 2 / (s + 1) ∈ U) (hre : ∀ s ∈ U, 0 ≤ s.re)
    (hFR : ∀ x : ℚ, 0 < x → ∃ n : ℕ,
      (∀ m < n, (pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[m]
          (lam * (x : ℝ), σ (AdjoinSimple.gen ℚ lam) * (x : ℂ)) ≠ (2, 2)) ∧
        FirstReturnOutside lam (σ (AdjoinSimple.gen ℚ lam))
          ((pairStep lam (σ (AdjoinSimple.gen ℚ lam)))^[n]
            (lam * (x : ℝ), σ (AdjoinSimple.gen ℚ lam) * (x : ℂ))))
    (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  refine (mirrorStep_hits_iff_forall_iff lam).2 (fun x hx N => ?_) q
  obtain ⟨n, hpre, hout⟩ := hFR x hx
  have hp := pair_gen_mul σ x
  rw [← hp] at hpre hout
  have hfx : ((AdjoinSimple.gen ℚ lam * (x : ℚ⟮lam⟯) : ℚ⟮lam⟯) : ℝ) = lam * (x : ℝ) :=
    congrArg Prod.fst hp
  rw [← hfx]
  set t₀ := AdjoinSimple.gen ℚ lam * (x : ℚ⟮lam⟯)
  suffices key : ¬ ((mirrorStep lam)^[N] (t₀ : ℝ) = 1 ∨ (mirrorStep lam)^[N] (t₀ : ℝ) = 2) from
    ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩
  intro hN
  rcases lt_or_ge N n with hNn | hNn
  · rw [pairStep_iterate_eq_one σ hNn hpre hN] at hout
    have := hout 0 (fun i hi => absurd hi (Nat.not_lt_zero i)) (by norm_num)
    norm_num at this
  · obtain ⟨t', ht'⟩ := pairStep_iterate_adjoin σ t₀ n
    have hfst := pairStep_iterate_fst lam (σ (AdjoinSimple.gen ℚ lam)) ((t₀ : ℝ), σ t₀) n
    rw [ht'] at hfst hout
    obtain ⟨k, rfl⟩ : ∃ k, N = k + n := ⟨N - n, by omega⟩
    rw [Function.iterate_add_apply, ← hfst] at hN
    exact iterate_ne_of_firstReturnOutside σ h1U h2U hh hc hre hout k hN

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorFirstReturn

end
