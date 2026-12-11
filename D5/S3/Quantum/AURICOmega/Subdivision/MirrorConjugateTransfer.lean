/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorConjugateTransfer
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorConjugateTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a real multiplier lam and a field embedding sigma of Q(lam) into R with sigma(lam) > 0, a point of Q(lam) that reaches 1 or 2 after n mirror-line steps under lam has positive image, and the image reaches the same endpoint after n steps under sigma(lam); so rational starts that reach 1 or 2 under lam also do under sigma(lam), and the complete classification of rational starts for sigma(lam) gives it for lam. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` sends `t > 2` to `lam * (t - 2)`
(corner step) and `t ≤ 2` to `2 / t - 1` (central step). An orbit started in `ℚ⟮lam⟯` stays in
`ℚ⟮lam⟯`, and a ring homomorphism `σ : ℚ⟮lam⟯ →+* ℝ` carries it to a sequence of reals. When
`σ lam > 0` and the orbit reaches `1` or `2`, this sequence is the orbit of the image under
`mirrorStep (σ lam)`: by induction on the number of steps, every point of the orbit has positive
image, the image of a point before a corner step exceeds `2` (since `σ lam * (σ t - 2) > 0`), and
the image of a point before a central step lies in `(0, 2]` (since `2 / σ t - 1 > 0`). The first
step from a non-positive point is central and leads to a non-positive point, so every point of
such an orbit is positive. Hence the same number of steps leads to the same endpoint. Rational
starts are fixed by `σ`, so they reach `1` or `2` under `lam` only if they do under `σ lam`.

Through the criterion `mirrorStep_hits_iff_forall_iff` of `MirrorConjugateDisc` (no point
`lam * x` with `x > 0` rational reaches `1` or `2`), the complete classification of rational
starts for `σ lam` therefore gives it for `lam`: a hit of `lam * x` under `lam` transfers to a hit
of `σ lam * x` under `σ lam`. The hypothesis `σ lam > 0` cannot be dropped.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer

open IntermediateField
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc

private theorem mirrorStep_of_gt {lam t : ℝ} (h : 2 < t) : mirrorStep lam t = lam * (t - 2) := by
  unfold mirrorStep
  simp [h]

private theorem mirrorStep_of_le {lam t : ℝ} (h : t ≤ 2) : mirrorStep lam t = 2 / t - 1 := by
  unfold mirrorStep
  simp [not_lt.mpr h]

/-- Let `lam` be real and `σ : ℚ⟮lam⟯ →+* ℝ` with `0 < σ lam`. If a point `t` of `ℚ⟮lam⟯`
reaches `1` or `2` after `n` steps of `mirrorStep lam`, then `0 < σ t`, and `σ t` reaches the same
point after `n` steps of `mirrorStep (σ lam)`. -/
theorem iterate_map_of_hits (lam : ℝ) (σ : ℚ⟮lam⟯ →+* ℝ)
    (hσ : 0 < σ (AdjoinSimple.gen ℚ lam)) (n : ℕ) (t : ℚ⟮lam⟯)
    (ht : (mirrorStep lam)^[n] (t : ℝ) = 1 ∨ (mirrorStep lam)^[n] (t : ℝ) = 2) :
    0 < σ t ∧
      (mirrorStep (σ (AdjoinSimple.gen ℚ lam)))^[n] (σ t) = (mirrorStep lam)^[n] (t : ℝ) := by
  set g := AdjoinSimple.gen ℚ lam with hg
  have hgR : ((g : ℚ⟮lam⟯) : ℝ) = lam := AdjoinSimple.coe_gen ℚ lam
  have h2c : ((2 : ℚ⟮lam⟯) : ℝ) = 2 := by norm_cast
  induction n generalizing t with
  | zero =>
    simp only [Function.iterate_zero, id] at ht ⊢
    rcases ht with h | h
    · have ht1 : t = 1 := Subtype.ext (by rw [h]; rfl)
      subst ht1
      rw [map_one, h]
      exact ⟨one_pos, rfl⟩
    · have ht2 : t = 2 := Subtype.ext (by rw [h]; norm_cast)
      subst ht2
      rw [map_ofNat, h]
      exact ⟨two_pos, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at ht
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have htpos : 0 < (t : ℝ) := by
      by_contra h
      push Not at h
      have h1 : mirrorStep lam (t : ℝ) ≤ 0 := by
        rw [mirrorStep_of_le (by linarith)]
        have : 2 / (t : ℝ) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) h
        linarith
      have := iterate_nonpos lam h1 n
      rcases ht with h' | h' <;> linarith
    rcases lt_or_ge 2 (t : ℝ) with h2 | h2
    · set u : ℚ⟮lam⟯ := g * (t - 2) with hu
      have huR : ((u : ℚ⟮lam⟯) : ℝ) = mirrorStep lam (t : ℝ) := by
        rw [mirrorStep_of_gt h2, hu]
        push_cast
        rw [hgR, h2c]
      rw [← huR] at ht ⊢
      obtain ⟨hσu, heq⟩ := ih u ht
      have hσu' : σ u = σ g * (σ t - 2) := by
        rw [hu]; simp only [map_mul, map_sub, map_ofNat]
      rw [hσu'] at hσu
      have hσt : 2 < σ t := by
        have : 0 < σ t - 2 := (pos_iff_pos_of_mul_pos hσu).mp hσ
        linarith
      refine ⟨by linarith, ?_⟩
      rw [mirrorStep_of_gt hσt, ← hσu']
      exact heq
    · set u : ℚ⟮lam⟯ := 2 / t - 1 with hu
      have huR : ((u : ℚ⟮lam⟯) : ℝ) = mirrorStep lam (t : ℝ) := by
        rw [mirrorStep_of_le h2, hu]
        push_cast
        rfl
      rw [← huR] at ht ⊢
      obtain ⟨hσu, heq⟩ := ih u ht
      have hσu' : σ u = 2 / σ t - 1 := by
        rw [hu]; simp only [map_sub, map_div₀, map_ofNat, map_one]
      rw [hσu'] at hσu
      have hσt0 : 0 < σ t := by
        by_contra h
        push Not at h
        have : 2 / σ t ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) h
        linarith
      have hσt2 : σ t ≤ 2 := by
        have : 1 < 2 / σ t := by linarith
        exact ((one_lt_div hσt0).mp this).le
      refine ⟨hσt0, ?_⟩
      rw [mirrorStep_of_le hσt2, ← hσu']
      exact heq

/-- Let `lam` be real and `σ : ℚ⟮lam⟯ →+* ℝ` with `0 < σ lam`. If a rational `q` reaches `1` or
`2` after `n` steps of `mirrorStep lam`, it reaches the same point after `n` steps of
`mirrorStep (σ lam)`. -/
theorem iterate_map_of_hits_rat (lam : ℝ) (σ : ℚ⟮lam⟯ →+* ℝ)
    (hσ : 0 < σ (AdjoinSimple.gen ℚ lam)) (n : ℕ) (q : ℚ)
    (h : (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) :
    (mirrorStep (σ (AdjoinSimple.gen ℚ lam)))^[n] (q : ℝ) = (mirrorStep lam)^[n] (q : ℝ) := by
  have hc : (((q : ℚ⟮lam⟯) : ℝ)) = (q : ℝ) := by norm_cast
  have hσq : σ (q : ℚ⟮lam⟯) = (q : ℝ) := map_ratCast σ q
  have := (iterate_map_of_hits lam σ hσ n (q : ℚ⟮lam⟯) (by rw [hc]; exact h)).2
  rw [hσq, hc] at this
  exact this

/-- Let `lam` be real and `σ : ℚ⟮lam⟯ →+* ℝ` with `0 < σ lam`. If the rational starts that reach
`1` or `2` under `mirrorStep (σ lam)` are exactly those with `q = 1` or
`4 * (-2) ^ k * (q - 1) = q + 2` for some `k`, then the same holds under `mirrorStep lam`. -/
theorem mirrorStep_hits_iff_of_pos_conj (lam : ℝ) (σ : ℚ⟮lam⟯ →+* ℝ)
    (hσ : 0 < σ (AdjoinSimple.gen ℚ lam))
    (H : ∀ q : ℚ, ((∃ n : ℕ, (mirrorStep (σ (AdjoinSimple.gen ℚ lam)))^[n] (q : ℝ) = 1 ∨
        (mirrorStep (σ (AdjoinSimple.gen ℚ lam)))^[n] (q : ℝ) = 2) ↔
      (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2))) :
    ∀ q : ℚ, ((∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2)) := by
  have Hσ := (mirrorStep_hits_iff_forall_iff (σ (AdjoinSimple.gen ℚ lam))).1 H
  refine (mirrorStep_hits_iff_forall_iff lam).2 ?_
  intro x hx n
  set g := AdjoinSimple.gen ℚ lam with hg
  have hx' : (((x : ℚ⟮lam⟯)) : ℝ) = (x : ℝ) := by norm_cast
  have hc : ((g * (x : ℚ⟮lam⟯) : ℚ⟮lam⟯) : ℝ) = lam * (x : ℝ) := by
    rw [show ((g * (x : ℚ⟮lam⟯) : ℚ⟮lam⟯) : ℝ) = (g : ℝ) * ((x : ℚ⟮lam⟯) : ℝ) from rfl,
      AdjoinSimple.coe_gen, hx']
  have hσc : σ (g * (x : ℚ⟮lam⟯)) = σ g * (x : ℝ) := by rw [map_mul, map_ratCast]
  constructor
  · intro h1
    have := (iterate_map_of_hits lam σ hσ n (g * x) (Or.inl (by rw [hc]; exact h1))).2
    rw [hσc, hc, h1] at this
    exact (Hσ x hx n).1 this
  · intro h2
    have := (iterate_map_of_hits lam σ hσ n (g * x) (Or.inr (by rw [hc]; exact h2))).2
    rw [hσc, hc, h2] at this
    exact (Hσ x hx n).2 this

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer
