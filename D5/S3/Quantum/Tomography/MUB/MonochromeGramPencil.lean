/- GID: D5/S3/Quantum/Tomography/MUB/MonochromeGramPencil
   generality: I
   mirror-B: D5/B/S3/Quantum/Tomography/MUB/MonochromeGramPencil
   mirror-E: none(waiver:common-c3-bloch-gram-pencil)
   anchors: []
   utility: none
   digest: Connected monochrome edge profiles force repeated actual sector Bloch Gram matrices. -/

import D5.S3.Quantum.FourierCircuit.BipartiteBlochRank
import Mathlib.LinearAlgebra.Matrix.DotProduct

open Matrix
open scoped Matrix BigOperators

namespace D5.S3.Quantum.Tomography.MUB.MonochromeGramPencil

open D5.S3.Quantum.FourierCircuit.BipartiteBlochRank (blochGram)

/-- The actual three-sector real overlap profile of two Bloch axes. -/
def edgeProfile (w : Fin 3 → Matrix (Fin 3) (Fin 4) ℝ)
    (i j : Fin 4) : Fin 3 → ℝ :=
  fun s => blochGram (w s) i j

private theorem profile_symm (w : Fin 3 → Matrix (Fin 3) (Fin 4) ℝ)
    (i j : Fin 4) : edgeProfile w i j = edgeProfile w j i := by
  funext s
  simp [edgeProfile, blochGram, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

/-- The nonzero edges of K4 after deleting a matching share one profile line.
Here incidence is used twice, not merely along edges of a presumed star. -/
private theorem common_line (w : Fin 3 → Matrix (Fin 3) (Fin 4) ℝ)
    (hcol : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      edgeProfile w i j ≠ 0 →
      ∃ c : ℝ, edgeProfile w i k = c • edgeProfile w i j)
    (hmatch : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ¬(edgeProfile w i j = 0 ∧ edgeProfile w i k = 0)) :
    ∃ t : Fin 3 → ℝ, ∀ i j : Fin 4, i ≠ j →
      ∃ c : ℝ, edgeProfile w i j = c • t := by
  obtain ⟨b, hb, hbase⟩ : ∃ b : Fin 4, b ≠ 0 ∧ edgeProfile w 0 b ≠ 0 := by
    by_cases h : edgeProfile w 0 1 = 0
    · refine ⟨2, by decide, ?_⟩
      intro h₂
      exact hmatch 0 1 2 (by decide) (by decide) (by decide) ⟨h, h₂⟩
    · exact ⟨1, by decide, h⟩
  have hspoke (j : Fin 4) (hj : j ≠ 0) :
      ∃ c : ℝ, edgeProfile w 0 j = c • edgeProfile w 0 b := by
    by_cases h : b = j
    · subst j
      exact ⟨1, by simp⟩
    · exact hcol 0 b j (Ne.symm hb) (Ne.symm hj) h hbase
  refine ⟨edgeProfile w 0 b, ?_⟩
  intro i j hij
  by_cases hi : i = 0
  · subst i
    exact hspoke j (Ne.symm hij)
  by_cases hj : j = 0
  · subst j
    obtain ⟨c, hc⟩ := hspoke i hi
    exact ⟨c, (profile_symm w i 0).trans hc⟩
  by_cases hz : edgeProfile w 0 i = 0
  · have hbj : edgeProfile w 0 j ≠ 0 := by
      intro h
      exact hmatch 0 i j (Ne.symm hi) (Ne.symm hj) hij ⟨hz, h⟩
    have hbj' : edgeProfile w j 0 ≠ 0 := by
      rw [profile_symm w j 0]
      exact hbj
    obtain ⟨c, hc⟩ := hspoke j hj
    obtain ⟨d, hd⟩ := hcol j 0 i hj (Ne.symm hij) (Ne.symm hi) hbj'
    refine ⟨d * c, ?_⟩
    calc
      edgeProfile w i j = edgeProfile w j i := profile_symm w i j
      _ = d • edgeProfile w j 0 := hd
      _ = d • edgeProfile w 0 j := by rw [profile_symm w j 0]
      _ = (d * c) • edgeProfile w 0 b := by rw [hc, smul_smul]
  · have hbi' : edgeProfile w i 0 ≠ 0 := by
      rw [profile_symm w i 0]
      exact hz
    obtain ⟨c, hc⟩ := hspoke i hi
    obtain ⟨d, hd⟩ := hcol i 0 j hi hij (Ne.symm hj) hbi'
    refine ⟨d * c, ?_⟩
    calc
      edgeProfile w i j = d • edgeProfile w i 0 := hd
      _ = d • edgeProfile w 0 i := by rw [profile_symm w i 0]
      _ = (d * c) • edgeProfile w 0 b := by rw [hc, smul_smul]

private theorem line_of_area (x y : Fin 3 → ℝ)
    (hx : (∑ s, x s) = 0) (hy : (∑ s, y s) = 0) (hxne : x ≠ 0)
    (ha : (∑ s : Fin 3, (x s * y (s + 1) - x (s + 1) * y s)) = 0) :
    ∃ c : ℝ, y = c • x := by
  have hx2 : x 2 = -x 0 - x 1 := by
    rw [Fin.sum_univ_three] at hx
    linarith
  have hy2 : y 2 = -y 0 - y 1 := by
    rw [Fin.sum_univ_three] at hy
    linarith
  have hd : x 0 * y 1 - x 1 * y 0 = 0 := by
    rw [Fin.sum_univ_three] at ha
    norm_num [Fin.reduceAdd] at ha
    rw [hx2, hy2] at ha
    nlinarith
  obtain ⟨c, h0, h1⟩ : ∃ c : ℝ, y 0 = c * x 0 ∧ y 1 = c * x 1 := by
    by_cases hz : x 0 = 0
    · have hx1 : x 1 ≠ 0 := by
        intro h
        apply hxne
        funext s
        fin_cases s <;> simp [hz, h, hx2]
      have hmul : x 1 * y 0 = 0 := by
        rw [hz, zero_mul, zero_sub, neg_eq_zero] at hd
        exact hd
      have hy0 := (mul_eq_zero.mp hmul).resolve_left hx1
      exact ⟨y 1 / x 1, by simp [hz, hy0], by field_simp [hx1]⟩
    · refine ⟨y 0 / x 0, by field_simp [hz], ?_⟩
      field_simp [hz] <;> nlinarith [hd]
  have h2 : y 2 = c * x 2 := by
    rw [hy2, hx2, h0, h1]
    ring
  refine ⟨c, ?_⟩
  funext s
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases s <;> assumption

private theorem strict_middle (t : Fin 3 → ℝ)
    (h : ∀ r s : Fin 3, r ≠ s → t r ≠ t s) :
    ∃ r m u : Fin 3, r ≠ m ∧ r ≠ u ∧ m ≠ u ∧ t r < t m ∧ t m < t u := by
  rcases lt_or_gt_of_ne (h 0 1 (by decide)) with h01 | h10
  · rcases lt_or_gt_of_ne (h 1 2 (by decide)) with h12 | h21
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
    · rcases lt_or_gt_of_ne (h 0 2 (by decide)) with h02 | h20
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, h21⟩
      · exact ⟨2, 0, 1, by decide, by decide, by decide, h20, h01⟩
  · rcases lt_or_gt_of_ne (h 0 2 (by decide)) with h02 | h20
    · exact ⟨1, 0, 2, by decide, by decide, by decide, h10, h02⟩
    · rcases lt_or_gt_of_ne (h 1 2 (by decide)) with h12 | h21
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, h20⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, h21, h10⟩

private theorem gram_quad (w : Matrix (Fin 3) (Fin 4) ℝ)
    (v : Fin 4 → ℝ) :
    v ⬝ᵥ (blochGram w *ᵥ v) = (w *ᵥ v) ⬝ᵥ (w *ᵥ v) := by
  rw [blochGram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Four unit real Bloch axes in each of three sectors, with balanced mean
Gram and the incident-profile vanishing signed area and zero-edge matching hypotheses from
monochrome packet flatness, force two identical sector Gram matrices.

The proof takes a nonzero kernel vector of the middle sector.  Gram
positivity and a positive affine relation force both extreme sectors to
kill it, contradicting the exact mean Gram. -/
theorem repeated_sector_gram (w : Fin 3 → Matrix (Fin 3) (Fin 4) ℝ)
    (hdiag : ∀ s i, blochGram (w s) i i = 1)
    (hmean : (∑ s, blochGram (w s)) =
      (3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    (harea : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      (∑ s : Fin 3, (edgeProfile w i j s * edgeProfile w i k (s + 1) -
        edgeProfile w i j (s + 1) * edgeProfile w i k s)) = 0)
    (hmatch : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ¬(edgeProfile w i j = 0 ∧ edgeProfile w i k = 0)) :
    ∃ r s : Fin 3, r ≠ s ∧ blochGram (w r) = blochGram (w s) := by
  classical
  have hsum (i j : Fin 4) (hij : i ≠ j) : (∑ s, edgeProfile w i j s) = 0 := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) hmean
    simpa [edgeProfile, Matrix.sum_apply, Matrix.one_apply, hij] using h
  have hcol : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      edgeProfile w i j ≠ 0 →
      ∃ c : ℝ, edgeProfile w i k = c • edgeProfile w i j := by
    intro i j k hij hik hjk hne
    exact line_of_area _ _ (hsum i j hij) (hsum i k hik) hne (harea i j k hij hik hjk)
  obtain ⟨t, ht⟩ := common_line w hcol hmatch
  by_contra hno
  have htne (r s : Fin 3) (hrs : r ≠ s) : t r ≠ t s := by
    intro heq
    apply hno
    refine ⟨r, s, hrs, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      rw [hdiag r i, hdiag s i]
    · obtain ⟨c, hc⟩ := ht i j hij
      have hr := congrFun hc r
      have hs := congrFun hc s
      change blochGram (w r) i j = c * t r at hr
      change blochGram (w s) i j = c * t s at hs
      rw [hr, hs, heq]
  obtain ⟨r, m, u, hrm, hru, hmu, hlow, hhigh⟩ := strict_middle t htne
  have hcomb : (t u - t r) • blochGram (w m) =
      (t u - t m) • blochGram (w r) + (t m - t r) • blochGram (w u) := by
    ext i j
    change (t u - t r) * blochGram (w m) i j =
      (t u - t m) * blochGram (w r) i j + (t m - t r) * blochGram (w u) i j
    by_cases hij : i = j
    · subst j
      rw [hdiag m i, hdiag r i, hdiag u i]
      ring
    · obtain ⟨c, hc⟩ := ht i j hij
      have hr := congrFun hc r
      have hm := congrFun hc m
      have hu := congrFun hc u
      change blochGram (w r) i j = c * t r at hr
      change blochGram (w m) i j = c * t m at hm
      change blochGram (w u) i j = c * t u at hu
      rw [hr, hm, hu]
      ring
  have hdep : ¬LinearIndependent ℝ (fun i : Fin 4 => fun k : Fin 3 => w m k i) := by
    intro hi
    have hd := hi.fintype_card_le_finrank
    norm_num [Module.finrank_pi] at hd
  obtain ⟨v, hvrel, i, hvi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hmid : w m *ᵥ v = 0 := by
    funext k
    have h := congrFun hvrel k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  have hmidG : blochGram (w m) *ᵥ v = 0 := by
    rw [blochGram, ← Matrix.mulVec_mulVec, hmid, Matrix.mulVec_zero]
  have hnn (s : Fin 3) : 0 ≤ v ⬝ᵥ (blochGram (w s) *ᵥ v) := by
    rw [gram_quad, dotProduct]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hzero := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => v ⬝ᵥ (A *ᵥ v)) hcomb
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, smul_eq_mul, hmidG, dotProduct_zero, mul_zero] at hzero
  have hrzero : v ⬝ᵥ (blochGram (w r) *ᵥ v) = 0 := by
    by_contra hn
    have hp : 0 < v ⬝ᵥ (blochGram (w r) *ᵥ v) :=
      lt_of_le_of_ne (hnn r) (Ne.symm hn)
    have h₁ := mul_pos (sub_pos.mpr hhigh) hp
    have h₂ := mul_nonneg (sub_nonneg.mpr hlow.le) (hnn u)
    linarith
  have huzero : v ⬝ᵥ (blochGram (w u) *ᵥ v) = 0 := by
    by_contra hn
    have hp : 0 < v ⬝ᵥ (blochGram (w u) *ᵥ v) :=
      lt_of_le_of_ne (hnn u) (Ne.symm hn)
    have h₁ := mul_nonneg (sub_nonneg.mpr hhigh.le) (hnn r)
    have h₂ := mul_pos (sub_pos.mpr hlow) hp
    linarith
  have hrker : blochGram (w r) *ᵥ v = 0 := by
    have hw : w r *ᵥ v = 0 := dotProduct_self_eq_zero.mp (by
      rw [← gram_quad]
      exact hrzero)
    rw [blochGram, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
  have huker : blochGram (w u) *ᵥ v = 0 := by
    have hw : w u *ᵥ v = 0 := dotProduct_self_eq_zero.mp (by
      rw [← gram_quad]
      exact huzero)
    rw [blochGram, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
  have hall (s : Fin 3) : blochGram (w s) *ᵥ v = 0 := by
    have hs : s = r ∨ s = m ∨ s = u := by
      by_contra hn
      have hsr : s ≠ r := fun h => hn (Or.inl h)
      have hsm : s ≠ m := fun h => hn (Or.inr (Or.inl h))
      have hsu : s ≠ u := fun h => hn (Or.inr (Or.inr h))
      omega
    rcases hs with hs | hs | hs
    · rw [hs]
      exact hrker
    · rw [hs]
      exact hmidG
    · rw [hs]
      exact huker
  have htot : (∑ s, blochGram (w s)) *ᵥ v = 0 := by
    rw [Matrix.sum_mulVec]
    simp only [hall, Finset.sum_const_zero]
  rw [hmean, Matrix.smul_mulVec, Matrix.one_mulVec] at htot
  have he := congrFun htot i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  exact hvi ((mul_eq_zero.mp he).resolve_left (by norm_num))

#print axioms repeated_sector_gram
end D5.S3.Quantum.Tomography.MUB.MonochromeGramPencil
