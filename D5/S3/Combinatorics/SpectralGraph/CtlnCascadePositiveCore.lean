/- GID: D5/S3/Combinatorics/SpectralGraph/CtlnCascadePositiveCore
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CtlnCascadePositiveCore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict positivity of the weighted CTLN cascade core solve. -/

import D5.S3.Combinatorics.SpectralGraph.CtlnCascade
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith

/-!
# Positive solutions on the CTLN cascade core

A backward recurrence controls the tower coordinates and the base forcing
at the fixed cascade parameter `c = k`.
-/

namespace D5.S3.Combinatorics.SpectralGraph.CtlnCascadePositiveCore

open CtlnCascade (CoreIndex M R U W₀ hub nodeOne nodeTwo nodeFive nodeA nodeP nonedge weight)

/-- The ratio of the level's P weight to its A weight in the scalar solve. -/
private noncomputable def alpha (k ℓ : ℕ) : ℝ := ((k : ℝ) - (ℓ : ℝ)) / (ℓ : ℝ)

/-- The equations for the constant coefficient and the negative coefficient of `x`
in the backward expression `d ℓ - e ℓ * x` for the tower A coordinate. -/
private structure BackwardCoefficients (k : ℕ) (d e : ℕ → ℝ) : Prop where
  top_d : d (k - 1) = ((k : ℝ) ^ 2 - (k : ℝ) + 1) / ((k : ℝ) ^ 3 * (U k (k - 1) : ℝ))
  top_e : e (k - 1) = alpha k (k - 1) + 1 / ((k : ℝ) ^ 3 * (U k (k - 1) : ℝ))
  step_d : ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ < k - 1 →
    d ℓ = ((k : ℝ) - 1 + d (ℓ + 1)) / ((k : ℝ) ^ 2 * (U k ℓ : ℝ))
  step_e : ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ < k - 1 →
    e ℓ = alpha k ℓ + e (ℓ + 1) / ((k : ℝ) ^ 2 * (U k ℓ : ℝ))

private theorem R_one_le : (1 : ℝ) ≤ (R : ℝ) := by norm_num [R]

private theorem M_one_le (k : ℕ) : (1 : ℝ) ≤ (M k : ℝ) := by
  rw [M, Nat.cast_pow]
  exact one_le_pow₀ R_one_le

private theorem W₀_one_le (k : ℕ) : (1 : ℝ) ≤ (W₀ k : ℝ) := by
  have hlcm : (1 : ℝ) ≤ (Nat.lcmUpto (k - 1) : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.lcmUpto (k - 1) from Nat.lcmUpto_pos (k - 1))
  rw [W₀, Nat.cast_mul]
  simpa only [one_mul] using mul_le_mul R_one_le hlcm zero_le_one (by linarith [R_one_le])

private theorem U_one_le (k ℓ : ℕ) : (1 : ℝ) ≤ (U k ℓ : ℝ) := by
  have hMU : (1 : ℝ) ≤ (M k : ℝ) * (W₀ k : ℝ) := by
    simpa only [one_mul] using
      mul_le_mul (M_one_le k) (W₀_one_le k) zero_le_one (by linarith [M_one_le k])
  rw [U, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  simpa only [one_mul] using
    mul_le_mul hMU (one_le_pow₀ (n := ℓ - 1) R_one_le) zero_le_one (by linarith)

private theorem U_le_W₀_mul_M_sq (k ℓ : ℕ) (hℓ : ℓ ≤ k - 1) :
    (U k ℓ : ℝ) ≤ (W₀ k : ℝ) * (M k : ℝ) ^ 2 := by
  have hpow : (R : ℝ) ^ (ℓ - 1) ≤ (M k : ℝ) := by
    rw [M, Nat.cast_pow]
    exact pow_le_pow_right₀ R_one_le (by omega)
  rw [U, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ (M k : ℝ) * (W₀ k : ℝ) * (M k : ℝ) :=
      mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (by linarith [M_one_le k]) (by linarith [W₀_one_le k]))
    _ = _ := by ring

private theorem alpha_bounds {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ < k) :
    0 < alpha k ℓ ∧ alpha k ℓ ≤ (k : ℝ) - 1 := by
  have hℓ₁ : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
  have hℓlt : (ℓ : ℝ) < (k : ℝ) := by exact_mod_cast hℓk
  unfold alpha
  exact ⟨div_pos (sub_pos.mpr hℓlt) (by linarith),
    (div_le_self (sub_nonneg.mpr hℓlt.le) hℓ₁).trans (by linarith)⟩

/-- Both backward coefficient bounds hold throughout the tower, including when
the top and bottom are both level 2. -/
private theorem coefficient_bounds {k : ℕ} (hk : 3 ≤ k) {d e : ℕ → ℝ}
    (h : BackwardCoefficients k d e) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ k - 1) :
    ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * (U k ℓ : ℝ)) ≤ d ℓ ∧
      d ℓ < 1 ∧ 0 < e ℓ ∧ e ℓ ≤ (k : ℝ) := by
  have hk₃ : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hden (j : ℕ) : (k : ℝ) < (k : ℝ) ^ 2 * (U k j : ℝ) := by
    calc
      (k : ℝ) < (k : ℝ) ^ 2 := by
        calc
          (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
          _ < (k : ℝ) * (k : ℝ) := mul_lt_mul_of_pos_left (by linarith) hkpos
          _ = (k : ℝ) ^ 2 := (pow_two _).symm
      _ ≤ _ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (U_one_le k j) (sq_nonneg (k : ℝ))
  have hdenpos (j : ℕ) : 0 < (k : ℝ) ^ 2 * (U k j : ℝ) := hkpos.trans (hden j)
  refine Nat.decreasingInduction'
    (P := fun j => ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * (U k j : ℝ)) ≤ d j ∧
      d j < 1 ∧ 0 < e j ∧ e j ≤ (k : ℝ)) ?_ hℓk ?_
  · intro j hj hjℓ ih
    have hj₂ : 2 ≤ j := hℓ.trans hjℓ
    have ha := alpha_bounds hj₂ (show j < k by omega)
    have hdnext : 0 < d (j + 1) :=
      (div_pos (by linarith) (hdenpos (j + 1))).trans_le ih.1
    have henext : e (j + 1) / ((k : ℝ) ^ 2 * (U k j : ℝ)) ≤ 1 := by
      apply (div_le_iff₀ (hdenpos j)).2
      rw [one_mul]
      exact ih.2.2.2.trans (hden j).le
    rw [h.step_d j hj₂ hj, h.step_e j hj₂ hj]
    refine ⟨div_le_div_of_nonneg_right (by linarith) (hdenpos j).le, ?_, ?_, ?_⟩
    · apply (div_lt_iff₀ (hdenpos j)).2
      rw [one_mul]
      exact (show (k : ℝ) - 1 + d (j + 1) < (k : ℝ) by linarith [ih.2.1]).trans
        (hden j)
    · exact add_pos ha.1 (div_pos ih.2.2.1 (hdenpos j))
    · linarith [ha.2]
  · have ha := alpha_bounds (show 2 ≤ k - 1 by omega) (show k - 1 < k by omega)
    have hfactor : (k : ℝ) ^ 3 * (U k (k - 1) : ℝ) =
        (k : ℝ) * ((k : ℝ) ^ 2 * (U k (k - 1) : ℝ)) := by ring
    have htop_pos : 0 < (k : ℝ) ^ 3 * (U k (k - 1) : ℝ) := by
      rw [hfactor]
      exact mul_pos hkpos (hdenpos (k - 1))
    have htop_div : ((k : ℝ) ^ 2 - (k : ℝ) + 1) / ((k : ℝ) ^ 3 * (U k (k - 1) : ℝ)) =
        ((k : ℝ) ^ 2 - (k : ℝ) + 1) / (k : ℝ) / ((k : ℝ) ^ 2 * (U k (k - 1) : ℝ)) := by
      rw [div_div, ← hfactor]
    have hnum₁ : (k : ℝ) - 1 ≤ ((k : ℝ) ^ 2 - (k : ℝ) + 1) / (k : ℝ) :=
      (le_div_iff₀ hkpos).2 (by nlinarith)
    have hnum₂ : ((k : ℝ) ^ 2 - (k : ℝ) + 1) / (k : ℝ) < (k : ℝ) :=
      (div_lt_iff₀ hkpos).2 (by nlinarith)
    have hsmall : (1 : ℝ) / ((k : ℝ) ^ 3 * (U k (k - 1) : ℝ)) ≤ 1 := by
      rw [hfactor]
      have hD : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (U k (k - 1) : ℝ) := by
        linarith [hden (k - 1)]
      apply (div_le_iff₀ (mul_pos hkpos (hdenpos (k - 1)))).2
      rw [one_mul]
      calc
        (1 : ℝ) ≤ (k : ℝ) ^ 2 * (U k (k - 1) : ℝ) := hD
        _ ≤ _ := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ) by linarith)
              (hdenpos (k - 1)).le
    rw [h.top_d, h.top_e]
    refine ⟨?_, ?_, ?_, by linarith [ha.2]⟩
    · rw [htop_div]
      exact div_le_div_of_nonneg_right hnum₁ (hdenpos (k - 1)).le
    · rw [htop_div]
      apply (div_lt_iff₀ (hdenpos (k - 1))).2
      rw [one_mul]
      exact hnum₂.trans (hden (k - 1))
    · exact add_pos ha.1 (one_div_pos.mpr htop_pos)

/-- The bottom equation gives the exact value of `x`, the quantitative
upper bound, and the strict inequalities needed by the base and clone rows. -/
private theorem x_bounds {k : ℕ} (hk : 3 ≤ k) {d e : ℕ → ℝ}
    (h : BackwardCoefficients k d e) {x : ℝ}
    (hbottom : d 2 - e 2 * x = (k : ℝ) ^ 5 * (W₀ k : ℝ) * (M k : ℝ) ^ 2 * x -
      ((k : ℝ) - 1)) :
    x = ((k : ℝ) - 1 + d 2) / ((k : ℝ) ^ 5 * (W₀ k : ℝ) * (M k : ℝ) ^ 2 + e 2) ∧
      0 < x ∧ x < 1 / ((k : ℝ) ^ 4 * (W₀ k : ℝ) * (M k : ℝ) ^ 2) ∧
      x < 1 ∧ (1 + (k : ℝ) ^ 2 * (M k : ℝ)) * x < 1 := by
  have hk₃ : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hMpos : (0 : ℝ) < (M k : ℝ) := by linarith [M_one_le k]
  have hWpos : (0 : ℝ) < (W₀ k : ℝ) := by linarith [W₀_one_le k]
  obtain ⟨hdlo, hdhi, hepos, _⟩ := coefficient_bounds hk h (ℓ := 2) (by decide) (by omega)
  have hdpos : 0 < d 2 := (div_pos (by linarith)
    (mul_pos (pow_pos hkpos _) (by linarith [U_one_le k 2]))).trans_le hdlo
  let D : ℝ := (k : ℝ) ^ 4 * (W₀ k : ℝ) * (M k : ℝ) ^ 2
  let B : ℝ := (k : ℝ) ^ 5 * (W₀ k : ℝ) * (M k : ℝ) ^ 2
  have hDpos : 0 < D := mul_pos (mul_pos (pow_pos hkpos _) hWpos) (pow_pos hMpos _)
  have hB : B = (k : ℝ) * D := by
    dsimp [B, D]
    ring
  have hBpos : 0 < B := by
    rw [hB]
    exact mul_pos hkpos hDpos
  have hden : 0 < B + e 2 := add_pos hBpos hepos
  have hx : x = ((k : ℝ) - 1 + d 2) / (B + e 2) := by
    apply (eq_div_iff hden.ne').2
    change x * ((k : ℝ) ^ 5 * (W₀ k : ℝ) * (M k : ℝ) ^ 2 + e 2) = _
    linear_combination -hbottom
  have hxpos : 0 < x := by
    rw [hx]
    exact div_pos (by linarith) hden
  have hxupper : x < 1 / D := by
    rw [hx]
    calc
      _ < (k : ℝ) / (B + e 2) := div_lt_div_of_pos_right (by linarith) hden
      _ ≤ (k : ℝ) / B :=
        div_le_div_of_nonneg_left hkpos.le hBpos (by linarith)
      _ = _ := by rw [hB, ← div_div, div_self hkpos.ne']
  let a : ℝ := (k : ℝ) ^ 2 * (M k : ℝ)
  have ha : 2 ≤ a := by
    calc
      (2 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
      _ ≤ a := by
        simpa only [mul_one, a] using
          mul_le_mul_of_nonneg_left (M_one_le k) (sq_nonneg (k : ℝ))
  have hcoeff : 1 + a ≤ D := by
    calc
      1 + a ≤ 2 * a := by linarith
      _ ≤ a ^ 2 := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ a)
      _ ≤ (W₀ k : ℝ) * a ^ 2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (W₀_one_le k) (sq_nonneg a)
      _ = D := by
        dsimp [a, D]
        ring
  have hbase : (1 + a) * x < 1 := by
    rw [mul_comm]
    apply (lt_div_iff₀ (show 0 < 1 + a by linarith)).1
    exact hxupper.trans_le (one_div_le_one_div_of_le (by linarith) hcoeff)
  refine ⟨hx, hxpos, hxupper, ?_, hbase⟩
  exact (show x ≤ (1 + a) * x from by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + a by linarith) hxpos.le).trans_lt hbase

/-- The quantitative gap between the correction and the intercept makes every
reconstructed A coordinate strictly between zero and one. -/
private theorem tower_bounds {k : ℕ} (hk : 3 ≤ k) {d e : ℕ → ℝ}
    (h : BackwardCoefficients k d e) {x : ℝ}
    (hbottom : d 2 - e 2 * x = (k : ℝ) ^ 5 * (W₀ k : ℝ) * (M k : ℝ) ^ 2 * x -
      ((k : ℝ) - 1)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ k - 1) :
    e ℓ * x < 1 / ((k : ℝ) ^ 3 * (W₀ k : ℝ) * (M k : ℝ) ^ 2) ∧
      1 / ((k : ℝ) ^ 3 * (W₀ k : ℝ) * (M k : ℝ) ^ 2) < d ℓ ∧
      0 < d ℓ - e ℓ * x ∧ d ℓ - e ℓ * x < 1 := by
  have hk₃ : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  obtain ⟨hdlo, hdhi, hepos, hehi⟩ := coefficient_bounds hk h hℓ hℓk
  obtain ⟨_, hxpos, hxupper, _, _⟩ := x_bounds hk h hbottom
  let C : ℝ := (k : ℝ) ^ 3 * (W₀ k : ℝ) * (M k : ℝ) ^ 2
  have hfactor : (k : ℝ) ^ 4 * (W₀ k : ℝ) * (M k : ℝ) ^ 2 = (k : ℝ) * C := by
    dsimp [C]
    ring
  have heprod : e ℓ * x < 1 / C := by
    calc
      e ℓ * x ≤ (k : ℝ) * x := mul_le_mul_of_nonneg_right hehi hxpos.le
      _ < (k : ℝ) * (1 / ((k : ℝ) ^ 4 * (W₀ k : ℝ) * (M k : ℝ) ^ 2)) :=
        mul_lt_mul_of_pos_left hxupper hkpos
      _ = _ := by rw [mul_one_div, hfactor, ← div_div, div_self hkpos.ne']
  have hdenpos : 0 < (k : ℝ) ^ 2 * (U k ℓ : ℝ) :=
    mul_pos (pow_pos hkpos _) (by linarith [U_one_le k ℓ])
  have hdenle : (k : ℝ) ^ 2 * (U k ℓ : ℝ) ≤ C := by
    calc
      _ ≤ (k : ℝ) ^ 2 * ((W₀ k : ℝ) * (M k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (U_le_W₀_mul_M_sq k ℓ hℓk) (sq_nonneg _)
      _ ≤ C := by
        have hKpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 :=
          pow_le_pow_right₀ (by linarith) (by decide)
        unfold C
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hKpow
          (mul_nonneg (by linarith [W₀_one_le k]) (sq_nonneg _))
  have hd : 1 / C < d ℓ := by
    calc
      _ ≤ 1 / ((k : ℝ) ^ 2 * (U k ℓ : ℝ)) :=
        one_div_le_one_div_of_le hdenpos hdenle
      _ < ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * (U k ℓ : ℝ)) :=
        div_lt_div_of_pos_right (by linarith) hdenpos
      _ ≤ _ := hdlo
  exact ⟨heprod, hd, sub_pos.mpr (heprod.trans hd),
    (sub_lt_self _ (mul_pos hepos hxpos)).trans hdhi⟩

/-- The coefficient pair at a given distance below the top level. -/
private noncomputable def backwardPair (k : ℕ) : ℕ → ℝ × ℝ
  | 0 =>
    let ℓ := k - 1
    let den := (k : ℝ) ^ 3 * (U k ℓ : ℝ)
    (((k : ℝ) ^ 2 - (k : ℝ) + 1) / den, alpha k ℓ + 1 / den)
  | n + 1 =>
    let ℓ := k - 1 - (n + 1)
    let den := (k : ℝ) ^ 2 * (U k ℓ : ℝ)
    let next := backwardPair k n
    (((k : ℝ) - 1 + next.1) / den, alpha k ℓ + next.2 / den)

private theorem exists_backwardCoefficients (k : ℕ) :
    ∃ d e : ℕ → ℝ, BackwardCoefficients k d e := by
  let coeff (ℓ : ℕ) := backwardPair k (k - 1 - ℓ)
  let d (ℓ : ℕ) := (coeff ℓ).1
  let e (ℓ : ℕ) := (coeff ℓ).2
  have step (ℓ : ℕ) (hℓ : ℓ < k - 1) :
      coeff ℓ =
        (((k : ℝ) - 1 + d (ℓ + 1)) / ((k : ℝ) ^ 2 * (U k ℓ : ℝ)),
          alpha k ℓ + e (ℓ + 1) / ((k : ℝ) ^ 2 * (U k ℓ : ℝ))) := by
    have hdist : k - 1 - ℓ = (k - 1 - (ℓ + 1)) + 1 := by omega
    have hlevel : k - 1 - ((k - 1 - (ℓ + 1)) + 1) = ℓ := by omega
    change backwardPair k (k - 1 - ℓ) = _
    rw [hdist]
    simp only [backwardPair, hlevel, d, e, coeff]
  refine ⟨d, e, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [d, coeff, Nat.sub_self, backwardPair]
  · simp only [e, coeff, Nat.sub_self, backwardPair]
  · intro ℓ _ hℓ
    exact congrArg Prod.fst (step ℓ hℓ)
  · intro ℓ _ hℓ
    exact congrArg Prod.snd (step ℓ hℓ)

section CoreSolve

open private hit levelSum weightP_cast from D5.S3.Combinatorics.SpectralGraph.CtlnCascade

/-- At the cascade parameter `c = k`, the actual core system has a strictly positive
real solution. The matrix acts on the real solution via the embedding into `ℂ`. -/
theorem exists_positive_core_solution (k : ℕ) (hk : 3 ≤ k) :
    ∃ v : CoreIndex k → ℝ, (∀ i, 0 < v i) ∧
      (1 + (k : ℂ) • (nonedge k * Matrix.diagonal (fun j => (weight k j : ℂ)))).mulVec
        (fun j => (v j : ℂ)) = fun _ => 1 := by
  classical
  obtain ⟨d, e, hc⟩ := exists_backwardCoefficients k
  let K : ℝ := k
  let m : ℝ := M k
  let W : ℝ := W₀ k
  have hK₃ : 3 ≤ K := by
    change (3 : ℝ) ≤ (k : ℝ)
    exact_mod_cast hk
  have hK : 0 < K := by linarith
  have hk₀ : (k : ℝ) ≠ 0 := hK.ne'
  have hm₁ : 1 ≤ m := M_one_le k
  have hm : 0 < m := zero_lt_one.trans_le hm₁
  have hW : 0 < W := zero_lt_one.trans_le (W₀_one_le k)
  have hU (ℓ : ℕ) : (0 : ℝ) < (U k ℓ : ℝ) := zero_lt_one.trans_le (U_one_le k ℓ)
  let B : ℝ := K ^ 5 * W * m ^ 2
  let x : ℝ := (K - 1 + d 2) / (B + e 2)
  have he : 0 < e 2 :=
    (coefficient_bounds hk hc (ℓ := 2) (by decide) (by omega)).2.2.1
  have hden : 0 < B + e 2 :=
    add_pos (mul_pos (mul_pos (pow_pos hK _) hW) (pow_pos hm _)) he
  have hbottom : d 2 - e 2 * x = B * x - (K - 1) := by
    have hx : x * (B + e 2) = K - 1 + d 2 := div_mul_cancel₀ _ hden.ne'
    linear_combination -hx
  obtain ⟨_, hxpos, _, hxlt, hxbase⟩ := x_bounds hk hc hbottom

  let a (ℓ : ℕ) := d ℓ - e ℓ * x
  let b (ℓ : ℕ) := (1 - a ℓ) / K
  let vHub := (K - 1 + x) / K ^ 2
  let vTwo := (1 - x) / K
  let vFive := (1 - (1 + K ^ 2 * m) * x) / K
  let vThree := (1 + K ^ 2 * m) * x
  let vFour := (1 + K * (K - 1) * m) * x
  let v : CoreIndex k → ℝ := fun
    | .inl _ => vHub
    | .inr (.inl j) =>
      if j = 0 then vTwo else
      if j = 1 then x else
      if j = 2 then vFive else
      if j = 3 then vThree else vFour
    | .inr (.inr (i, j)) =>
      if j = 0 then x else if j = 1 then b (i.val + 2) else a (i.val + 2)
  have hbounds (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hlt : ℓ ≤ k - 1) : 0 < a ℓ ∧ a ℓ < 1 :=
    (tower_bounds hk hc hbottom hℓ hlt).2.2
  have hlevelIndex (i : Fin (k - 2)) : 2 ≤ i.val + 2 ∧ i.val + 2 < k := by
    have := i.isLt
    omega
  have hKsub : 0 ≤ K - 1 := by linarith
  refine ⟨v, ?_, ?_⟩
  · intro i
    rcases i with ⟨⟩ | (j | ⟨i, j⟩)
    · exact div_pos (add_pos_of_nonneg_of_pos hKsub hxpos) (pow_pos hK _)
    · fin_cases j
      · exact div_pos (sub_pos.mpr hxlt) hK
      · exact hxpos
      · exact div_pos (sub_pos.mpr hxbase) hK
      · exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (sq_nonneg K) hm.le)) hxpos
      · exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (mul_nonneg hK.le hKsub) hm.le)) hxpos
    · obtain ⟨ha₀, ha₁⟩ := hbounds (i.val + 2) (hlevelIndex i).1
        (show i.val + 2 ≤ k - 1 by have := (hlevelIndex i).2; omega)
      fin_cases j
      · exact hxpos
      · exact div_pos (sub_pos.mpr ha₁) hK
      · exact ha₀
  · let z : CoreIndex k → ℂ := fun i => (v i : ℂ)
    let wz : CoreIndex k → ℂ := fun i => (weight k i : ℂ) * z i
    have castRow (u y : ℝ) (h : u + K * y = 1) :
        (u : ℂ) + (k : ℂ) * (y : ℂ) = 1 := by
      simpa only [K, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_one] using congrArg (fun r : ℝ => (r : ℂ)) h

    -- The bottom forcing comes from the weighted sum at the two base vertices of level 1.
    have hbaseLevel : levelSum k z 1 = ((K ^ 3 * W * m ^ 2 * x : ℝ) : ℂ) := by
      have hmass : 1 ≤ k * M k := by
        have hmNat : 1 ≤ M k := by exact_mod_cast (M_one_le k)
        exact Nat.mul_pos (by omega) (by omega)
      have hnot : ¬ (2 ≤ (1 : ℕ) ∧ 1 < k) := by omega
      simp only [levelSum, nodeA, nodeP, dite_eq_right hnot]
      change (W₀ k : ℂ) * (vFour : ℂ) +
        (((k * M k - 1) * W₀ k : ℕ) : ℂ) * (vThree : ℂ) = _
      simp only [Nat.cast_mul, Nat.cast_sub hmass, Nat.cast_one, vFour, vThree, K, m, W,
        Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_natCast]
      ring
    have hlevel (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hlt : ℓ < k) :
        levelSum k z ℓ = (((U k ℓ : ℝ) * (a ℓ + alpha k ℓ * x) : ℝ) : ℂ) := by
      let i : Fin (k - 2) := ⟨ℓ - 2, by omega⟩
      have hi : i.val + 2 = ℓ := by dsimp [i]; omega
      have hAi : nodeA k ℓ = .inr (.inr (i, 2)) := by
        rw [nodeA, dite_eq_left ⟨hℓ, hlt⟩] <;> rfl
      have hPi : nodeP k ℓ = .inr (.inr (i, 0)) := by
        rw [nodeP, dite_eq_left ⟨hℓ, hlt⟩] <;> rfl
      have hwA : weight k (.inr (.inr (i, 2))) = U k (i.val + 2) := rfl
      have hwP : (weight k (.inr (.inr (i, 0))) : ℂ) =
          ((k : ℂ) - (i.val + 2 : ℕ)) / (i.val + 2 : ℕ) * (U k (i.val + 2) : ℂ) :=
        weightP_cast k i
      have hzA : z (.inr (.inr (i, 2))) = (a ℓ : ℂ) := by
        change (a (i.val + 2) : ℂ) = (a ℓ : ℂ)
        rw [hi]
      have hzP : z (.inr (.inr (i, 0))) = (x : ℂ) := rfl
      rw [levelSum, hAi, hPi, hwA, hwP, hi, hzA, hzP]
      simp only [alpha, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_sub, Complex.ofReal_natCast]
      ring

    -- The top condition gives the hub row. The bottom and step equations give the B rows.
    have hrowHub : vHub + K * ((U k (k - 1) : ℝ) *
        (a (k - 1) + alpha k (k - 1) * x)) = 1 := by
      dsimp only [vHub, a, K]
      rw [hc.top_d, hc.top_e]
      field_simp [hk₀, (hU (k - 1)).ne'] <;> ring
    have hbottomLevel : a 2 = K ^ 2 * (K ^ 3 * W * m ^ 2 * x) - (K - 1) := by
      change d 2 - e 2 * x = _
      dsimp only [B] at hbottom
      linear_combination hbottom
    have hstep (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hlt : ℓ < k - 1) :
        a (ℓ + 1) = K ^ 2 * ((U k ℓ : ℝ) * (a ℓ + alpha k ℓ * x)) - (K - 1) := by
      dsimp only [a, K]
      rw [hc.step_d ℓ hℓ hlt, hc.step_e ℓ hℓ hlt]
      field_simp [hk₀, (hU ℓ).ne'] <;> ring
    have bRow (ℓ : ℕ) (y : ℝ) (hy : a ℓ = K ^ 2 * y - (K - 1)) :
        (b ℓ : ℂ) + (k : ℂ) * (y : ℂ) = 1 := by
      apply castRow
      dsimp only [b]
      rw [hy]
      field_simp [hK.ne'] <;> ring
    have hrowTwo : vTwo + K * vHub = 1 := by
      dsimp only [vTwo, vHub]
      field_simp [hK.ne'] <;> ring
    have hrowOne : x + K * vTwo = 1 := by
      dsimp only [vTwo]
      field_simp [hK.ne'] <;> ring
    have hrowFive : vFive + K * (vHub + m * x) = 1 := by
      dsimp only [vFive, vHub]
      field_simp [hK.ne'] <;> ring
    have hrowThree : vThree + K * vFive = 1 := by
      dsimp only [vThree, vFive]
      field_simp [hK.ne'] <;> ring
    have hrowFour : vFour + K * (m * x + vFive) = 1 := by
      dsimp only [vFour, vFive]
      field_simp [hK.ne'] <;> ring
    have aRow (ℓ : ℕ) : (a ℓ : ℂ) + (k : ℂ) * (b ℓ : ℂ) = 1 := by
      apply castRow
      dsimp only [b]
      field_simp [hK.ne'] <;> ring

    -- Reduce the actual matrix multiplication to its one- and two-column rows.
    have hwHub : wz (hub k) = (vHub : ℂ) := by
      simp only [wz, weight, hub, Nat.cast_one, one_mul, z, v]
    have hwTwo : wz (nodeTwo k) = (vTwo : ℂ) := by
      change wz (.inr (.inl 0)) = _
      simp (config := { decide := true }) only [wz, weight, ite_true, ite_false,
        Nat.cast_one, one_mul, z, v]
    have hwOne : wz (nodeOne k) = ((m * x : ℝ) : ℂ) := by
      change (M k : ℂ) * (x : ℂ) = _
      simp only [m, Complex.ofReal_mul, Complex.ofReal_natCast]
    have hwFive : wz (nodeFive k) = (vFive : ℂ) := by
      change wz (.inr (.inl 2)) = _
      simp (config := { decide := true }) only [wz, weight, ite_true, ite_false,
        Nat.cast_one, one_mul, z, v]
    have hwB (i : Fin (k - 2)) : wz (.inr (.inr (i, 1))) = (b (i.val + 2) : ℂ) := by
      simp (config := { decide := true }) only [wz, weight, ite_true, ite_false,
        Nat.cast_one, one_mul, z, v]
    have hdiag : (Matrix.diagonal (fun j => (weight k j : ℂ))).mulVec z = wz := by
      funext i
      exact Matrix.mulVec_diagonal _ _ _
    change (1 + (k : ℂ) • (nonedge k * Matrix.diagonal (fun j => (weight k j : ℂ)))).mulVec
      z = _
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hdiag]
    funext i
    change z i + (k : ℂ) * (nonedge k).mulVec wz i = 1
    rcases i with ⟨⟩ | (j | ⟨i, j⟩)
    · simp only [Matrix.mulVec, dotProduct, nonedge, Matrix.of_apply, hit, add_mul,
        Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      change (vHub : ℂ) + (k : ℂ) * levelSum k z (k - 1) = 1
      rw [hlevel (k - 1) (by omega) (by omega)]
      exact castRow _ _ hrowHub
    · fin_cases j <;>
        simp (config := { decide := true }) only [Matrix.mulVec, dotProduct, nonedge,
          Matrix.of_apply, hit, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_false]
      · rw [hwHub]
        exact castRow _ _ hrowTwo
      · rw [hwTwo]
        exact castRow _ _ hrowOne
      · rw [hwHub, hwOne, ← Complex.ofReal_add]
        exact castRow _ _ hrowFive
      · rw [hwFive]
        exact castRow _ _ hrowThree
      · rw [hwOne, hwFive, ← Complex.ofReal_add]
        exact castRow _ _ hrowFour
    · fin_cases j <;>
        simp (config := { decide := true }) only [Matrix.mulVec, dotProduct, nonedge,
          Matrix.of_apply, hit, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_false]
      · rw [hwTwo]
        exact castRow _ _ hrowOne
      · change (b (i.val + 2) : ℂ) + (k : ℂ) * levelSum k z (i.val + 1) = 1
        by_cases hi : i.val = 0
        · have hi₁ : i.val + 1 = 1 := by omega
          have hi₂ : i.val + 2 = 2 := by omega
          rw [hi₁, hi₂, hbaseLevel]
          exact bRow 2 _ hbottomLevel
        · have hlo : 2 ≤ i.val + 1 := by omega
          have hlt : i.val + 1 < k - 1 := by have := i.isLt; omega
          rw [hlevel (i.val + 1) hlo (by omega)]
          exact bRow _ _ (hstep (i.val + 1) hlo hlt)
      · change (a (i.val + 2) : ℂ) + (k : ℂ) * wz (.inr (.inr (i, 1))) = 1
        rw [hwB]
        exact aRow (i.val + 2)

end CoreSolve

end D5.S3.Combinatorics.SpectralGraph.CtlnCascadePositiveCore
