/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorConjugateTransfer
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorConjugateTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a real multiplier lam and a field embedding sigma of Q(lam) into R with sigma(lam) >= 0, if a point t of Q(lam) reaches a point e of Q(lam) with sigma(e) > 0 after n mirror-line steps under lam, then sigma(t) > 0 and sigma(t) reaches sigma(e) after n steps under sigma(lam); so if every rational start that reaches 1 or 2 under sigma(lam) is on the trivial list, then the rational starts that reach 1 or 2 under lam are exactly the trivial list. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
The mirror-line reading `mirrorStep lam` of `MirrorLineAddress` sends `t > 2` to `lam * (t - 2)`
(corner step) and `t ≤ 2` to `2 / t - 1` (central step). An orbit started in `ℚ⟮lam⟯` stays in
`ℚ⟮lam⟯`, and a ring homomorphism `σ : ℚ⟮lam⟯ →+* ℝ` carries it to a sequence of reals. When
`σ lam ≥ 0` and the orbit ends at a point `e` with `σ e > 0`, this sequence is the orbit of the
image under `mirrorStep (σ lam)`, by induction on the number of steps from the end: if the image
after a corner step is positive, then `σ lam * (σ t - 2) > 0`, so `σ lam > 0` and `σ t > 2`; if
the image after a central step is positive, then `2 / σ t - 1 > 0`, so `σ t ∈ (0, 2]`. In both
cases `σ t > 0` and `mirrorStep (σ lam)` takes the same branch at `σ t`. Hence the same number of
steps leads from `σ t` to `σ e`.

Rational starts are fixed by `σ`, and `1` and `2` have positive image, so a rational start that
reaches `1` or `2` under `lam` reaches it under `σ lam` after the same number of steps. Every
number on the trivial list `q = 1 ∨ 4 (-2) ^ k (q - 1) = q + 2` reaches `1` or `2` for every
multiplier (`iterate_eq_two`), so if every rational start that reaches `1` or `2` under `σ lam` is
on the list, the rational starts that reach `1` or `2` under `lam` are exactly the list.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer

open IntermediateField
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress

/-- Let `lam` be real and `σ : ℚ⟮lam⟯ →+* ℝ` with `0 ≤ σ lam`. If a point `t` of `ℚ⟮lam⟯`
reaches a point `e` of `ℚ⟮lam⟯` with `0 < σ e` after `n` steps of `mirrorStep lam`, then
`0 < σ t`, and `σ t` reaches `σ e` after `n` steps of `mirrorStep (σ lam)`. -/
theorem iterate_map_of_pos (lam : ℝ) (σ : ℚ⟮lam⟯ →+* ℝ)
    (hσ : 0 ≤ σ (AdjoinSimple.gen ℚ lam)) (n : ℕ) (t e : ℚ⟮lam⟯)
    (ht : (mirrorStep lam)^[n] (t : ℝ) = (e : ℝ)) (he : 0 < σ e) :
    0 < σ t ∧ (mirrorStep (σ (AdjoinSimple.gen ℚ lam)))^[n] (σ t) = σ e := by
  set g := AdjoinSimple.gen ℚ lam with hg
  have hgR : ((g : ℚ⟮lam⟯) : ℝ) = lam := AdjoinSimple.coe_gen ℚ lam
  have h2c : ((2 : ℚ⟮lam⟯) : ℝ) = 2 := by norm_cast
  induction n generalizing t with
  | zero =>
    simp only [Function.iterate_zero, id] at ht ⊢
    have hte : t = e := Subtype.ext ht
    subst hte
    exact ⟨he, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at ht
    rw [Function.iterate_succ_apply]
    rcases lt_or_ge 2 (t : ℝ) with h2 | h2
    · set u : ℚ⟮lam⟯ := g * (t - 2) with hu
      have huR : ((u : ℚ⟮lam⟯) : ℝ) = mirrorStep lam (t : ℝ) := by
        simp only [mirrorStep, h2, ↓reduceIte, hu]
        push_cast
        rw [hgR, h2c]
      rw [← huR] at ht
      obtain ⟨hσu, heq⟩ := ih u ht
      have hσu' : σ u = σ g * (σ t - 2) := by
        rw [hu]; simp only [map_mul, map_sub, map_ofNat]
      rw [hσu'] at hσu
      have hσg : 0 < σ g := by
        rcases hσ.lt_or_eq with h | h
        · exact h
        · rw [← h, zero_mul] at hσu
          exact absurd hσu (lt_irrefl 0)
      have hσt : 2 < σ t := by
        have : 0 < σ t - 2 := (pos_iff_pos_of_mul_pos hσu).mp hσg
        linarith
      refine ⟨by linarith, ?_⟩
      simp only [mirrorStep, hσt, ↓reduceIte]
      rw [← hσu']
      exact heq
    · set u : ℚ⟮lam⟯ := 2 / t - 1 with hu
      have huR : ((u : ℚ⟮lam⟯) : ℝ) = mirrorStep lam (t : ℝ) := by
        simp only [mirrorStep, not_lt.mpr h2, ↓reduceIte, hu]
        push_cast
        rfl
      rw [← huR] at ht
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
      simp only [mirrorStep, not_lt.mpr hσt2, ↓reduceIte]
      rw [← hσu']
      exact heq

/-- Let `lam` be real and `σ : ℚ⟮lam⟯ →+* ℝ` with `0 ≤ σ lam`. If every rational start that
reaches `1` or `2` under `mirrorStep (σ lam)` satisfies `q = 1` or
`4 * (-2) ^ k * (q - 1) = q + 2` for some `k`, then the rational starts that reach `1` or `2`
under `mirrorStep lam` are exactly those. -/
theorem mirrorStep_hits_iff_of_nonneg_conj (lam : ℝ) (σ : ℚ⟮lam⟯ →+* ℝ)
    (hσ : 0 ≤ σ (AdjoinSimple.gen ℚ lam))
    (H : ∀ q : ℚ, (∃ n : ℕ, (mirrorStep (σ (AdjoinSimple.gen ℚ lam)))^[n] (q : ℝ) = 1 ∨
        (mirrorStep (σ (AdjoinSimple.gen ℚ lam)))^[n] (q : ℝ) = 2) →
      (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2)) :
    ∀ q : ℚ, ((∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      (q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2)) := by
  intro q
  have hc : (((q : ℚ⟮lam⟯)) : ℝ) = (q : ℝ) := by norm_cast
  have hσq : σ (q : ℚ⟮lam⟯) = (q : ℝ) := map_ratCast σ q
  constructor
  · rintro ⟨n, hn⟩
    refine H q ⟨n, ?_⟩
    rcases hn with h | h
    · left
      have := (iterate_map_of_pos lam σ hσ n q 1 (by rw [hc, h]; norm_cast)
        (by rw [map_one]; exact one_pos)).2
      rwa [hσq, map_one] at this
    · right
      have := (iterate_map_of_pos lam σ hσ n q 2 (by rw [hc, h]; norm_cast)
        (by rw [map_ofNat]; exact two_pos)).2
      rwa [hσq, map_ofNat] at this
  · rintro (rfl | ⟨k, hk⟩)
    · exact ⟨0, Or.inl (by simp)⟩
    · exact ⟨k, Or.inr (iterate_eq_two lam k _ (by exact_mod_cast hk))⟩

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateTransfer
