/- GID: D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/PowerMoments
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/PowerMoments
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Strict Hermite interpolation and the sharp Seidel moment comparison. -/
/- proof_shape: content
   escape_witness: Strict repeated-Rolle remainder and a negative linear coefficient.
   admission_basis: open-problem-resolution (#45576; Proved). -/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

/-! # Strict Hermite interpolation and the Seidel moments -/

namespace D5.S3.Combinatorics.Graph.GutermanSahaSeidelMaximum
open Set Finset

private theorem rolle_nonneg {f g : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ x > 0, HasDerivAt f (g x) x)
    (heq : f a = f b) : ∃ c, a < c ∧ c < b ∧ g c = 0 := by
  obtain ⟨c, hc, hz⟩ := exists_hasDerivAt_eq_zero hab hf heq
    (fun x hx => hd x (ha.trans_lt hx.1))
  exact ⟨c, hc.1, hc.2, hz⟩

private theorem rolle_pos {f g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : ∀ x > 0, HasDerivAt f (g x) x) (heq : f a = f b) :
    ∃ c, a < c ∧ c < b ∧ g c = 0 :=
  rolle_nonneg ha.le hab (fun x hx =>
    (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt) hd heq

private theorem hermite {M p : ℝ} (hM : 1 < M) (hp : 2 < p) :
    ∃ a : ℝ, p - 2*a < 0 ∧ 1 + p*(M-1) + a*(M-1)^2 = M^p ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ M →
        t^p ≤ 1 + p*(t-1) + a*(t-1)^2 ∧
          (t^p = 1 + p*(t-1) + a*(t-1)^2 ↔ t = 1 ∨ t = M) := by
  let a : ℝ := (M^p - 1 - p*(M-1)) / (M-1)^2
  have hq : 1 + p*(M-1) + a*(M-1)^2 = M^p := by
    rw [show a*(M-1)^2 = M^p - 1 - p*(M-1) from
      div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hM.ne'))]
    ring
  let f (k x : ℝ) := x^p - (1 + p*(x-1) + a*(x-1)^2) - k*((x-1)^2*(x-M))
  let d₁ (k x : ℝ) := p*x^(p-1) - (p + 2*a*(x-1)) -
    k*(2*(x-1)*(x-M) + (x-1)^2)
  let d₂ (k x : ℝ) := p*(p-1)*x^(p-2) - 2*a - k*(6*x-2*M-4)
  let d₃ (k x : ℝ) := p*(p-1)*(p-2)*x^(p-3) - 6*k
  have hf (k : ℝ) : Continuous (f k) := by
    unfold f
    exact ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).sub
      (by fun_prop)).sub (by fun_prop)
  have hd₁ (k x : ℝ) (hx : 0 < x) : HasDerivAt (f k) (d₁ k x) x := by
    have h := (hasDerivAt_id x).sub_const 1
    have hm := (hasDerivAt_id x).sub_const M
    unfold f d₁
    convert ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).sub
      (((h.const_mul p).const_add 1).add ((h.pow 2).const_mul a))).sub
        (((h.pow 2).mul hm).const_mul k) using 1 <;> (try funext y) <;> (simp; try ring)
  have hd₂ (k x : ℝ) (hx : 0 < x) : HasDerivAt (d₁ k) (d₂ k x) x := by
    have h := (hasDerivAt_id x).sub_const 1
    have hm := (hasDerivAt_id x).sub_const M
    unfold d₁ d₂
    have he : (p - 1) - 1 = p - 2 := by ring
    convert (((Real.hasDerivAt_rpow_const (p := p-1) (Or.inl hx.ne')).const_mul p).sub
      ((h.const_mul (2*a)).const_add p)).sub
        ((((h.const_mul 2).mul hm).add (h.pow 2)).const_mul k) using 1 <;> (try funext y) <;> (simp [he]; try ring)
  have hd₃ (k x : ℝ) (hx : 0 < x) : HasDerivAt (d₂ k) (d₃ k x) x := by
    unfold d₂ d₃
    have he : (p - 2) - 1 = p - 3 := by ring
    convert (((Real.hasDerivAt_rpow_const (p := p-2) (Or.inl hx.ne')).const_mul
      (p*(p-1))).sub_const (2*a)).sub
        (((((hasDerivAt_id x).const_mul 6).sub_const (2*M)).sub_const 4).const_mul k)
      using 1 <;> (try funext y) <;> (simp [he]; try ring)
  have hf₁ (k : ℝ) : f k 1 = 0 := by simp [f]
  have hfM (k : ℝ) : f k M = 0 := by simp [f, hq]
  have hd₁₁ (k : ℝ) : d₁ k 1 = 0 := by simp [d₁]
  have hb : p - 2*a < 0 := by
    obtain ⟨c, hc, _, hz⟩ := rolle_pos (by norm_num : (0:ℝ) < 1) hM (hd₁ 0)
      ((hf₁ 0).trans (hfM 0).symm)
    obtain ⟨y, hy, _, hyz⟩ := rolle_pos (by norm_num : (0:ℝ) < 1) hc (hd₂ 0)
      ((hd₁₁ 0).trans hz.symm)
    have hy' : 1 ≤ y^(p-2) := Real.one_le_rpow hy.le (by linarith)
    simp [d₂] at hyz
    nlinarith [mul_nonneg (show 0 ≤ p*(p-1) by exact mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hy'), sq_nonneg (p-2)]
  refine ⟨a, hb, hq, fun t ht htM => ?_⟩
  by_cases h₁ : t = 1
  · subst t
    simp
  by_cases hM' : t = M
  · subst t
    simp [hq]
  let k := (t^p - (1+p*(t-1)+a*(t-1)^2)) / ((t-1)^2*(t-M))
  have hden : (t-1)^2*(t-M) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr h₁))
      (sub_neg.mpr (lt_of_le_of_ne htM hM'))
  have hk : k*((t-1)^2*(t-M)) = t^p - (1+p*(t-1)+a*(t-1)^2) :=
    div_mul_cancel₀ _ hden.ne
  have hft : f k t = 0 := by simp [f, hk]
  have hz : ∃ x y, 0 < x ∧ x < y ∧ d₂ k x = 0 ∧ d₂ k y = 0 := by
    by_cases ht₁ : t < 1
    · obtain ⟨u, htu, hu, huz⟩ :=
        rolle_nonneg ht ht₁ (hf k).continuousOn (hd₁ k) (hft.trans (hf₁ k).symm)
      obtain ⟨v, hv, _, hvz⟩ := rolle_pos (by norm_num : (0:ℝ) < 1) hM (hd₁ k)
        ((hf₁ k).trans (hfM k).symm)
      obtain ⟨x, hux, hx, hzx⟩ := rolle_pos (ht.trans_lt htu) hu (hd₂ k)
        (huz.trans (hd₁₁ k).symm)
      obtain ⟨y, hy, _, hzy⟩ := rolle_pos (by norm_num : (0:ℝ) < 1) hv (hd₂ k)
        ((hd₁₁ k).trans hvz.symm)
      exact ⟨x, y, by linarith, hx.trans hy, hzx, hzy⟩
    · have h₁t : 1 < t := lt_of_le_of_ne (le_of_not_gt ht₁) (Ne.symm h₁)
      obtain ⟨u, hu, hut, huz⟩ := rolle_pos (by norm_num : (0:ℝ) < 1) h₁t (hd₁ k)
        ((hf₁ k).trans hft.symm)
      obtain ⟨v, hv, _, hvz⟩ := rolle_pos (by linarith : 0 < t)
        (lt_of_le_of_ne htM hM') (hd₁ k) (hft.trans (hfM k).symm)
      obtain ⟨x, h₁x, hx, hzx⟩ := rolle_pos (by norm_num : (0:ℝ) < 1) hu (hd₂ k)
        ((hd₁₁ k).trans huz.symm)
      obtain ⟨y, hy, _, hzy⟩ := rolle_pos (by linarith : 0 < u) (hut.trans hv) (hd₂ k)
        (huz.trans hvz.symm)
      exact ⟨x, y, by linarith, hx.trans hy, hzx, hzy⟩
  obtain ⟨x, y, hx, hxy, hzx, hzy⟩ := hz
  obtain ⟨z, hz, _, hzero⟩ := rolle_pos hx hxy (hd₃ k) (hzx.trans hzy.symm)
  have hpositive : 0 < p*(p-1)*(p-2)*z^(p-3) := by
    have : 0 < z := hx.trans hz
    have : 0 < p-1 := by linarith
    have : 0 < p-2 := by linarith
    have : 0 < p := by linarith
    positivity
  change p*(p-1)*(p-2)*z^(p-3) - 6*k = 0 at hzero
  have hstrict : t^p < 1+p*(t-1)+a*(t-1)^2 := by
    linarith [mul_neg_of_pos_of_neg (show 0 < k by linarith) hden]
  exact ⟨hstrict.le, by simp [h₁, hM', hstrict.ne]⟩

/-- The first two moments force the sharp power-sum bound for nonnegative coordinates.
Equality forces the coordinates to lie at the interpolation nodes. -/
theorem power_sum_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 < p)
    (t : Fin n → ℝ) (h₀ : ∀ i, 0 ≤ t i)
    (hm₁ : 2*((n : ℝ) - 1) ≤ ∑ i, t i)
    (hm₂ : (∑ i, t i ^ 2) = (n : ℝ)*((n : ℝ) - 1)) :
    (∑ i, t i ^ p) ≤ ((n : ℝ) - 1)^p + ((n : ℝ) - 1) ∧
      ((∑ i, t i ^ p) = ((n : ℝ) - 1)^p + ((n : ℝ) - 1) ↔
        ∀ i, t i = 1 ∨ t i = (n : ℝ) - 1) := by
  classical
  let M : ℝ := (n : ℝ) - 1
  have hcap (i : Fin n) : t i ≤ M := by
    have hsum : (∑ j, (t j - 1)^2) = (∑ j, t j ^ 2) - 2*(∑ j, t j) + (n : ℝ) := by
      simp_rw [show ∀ x : ℝ, (x - 1)^2 = x^2 - 2*x + 1 by intro x; ring,
        sum_add_distrib, sum_sub_distrib, ← mul_sum]
      simp
    have hrest : 0 ≤ ∑ j ∈ univ.erase i, (t j - 1)^2 :=
      sum_nonneg fun j _ => sq_nonneg (t j - 1)
    have hsplit := sum_erase_add univ (fun j => (t j - 1)^2) (mem_univ i)
    rw [hsum, hm₂] at hsplit
    have hproduct : (t i - M)*(t i + M - 2) ≤ 0 := by
      dsimp [M]
      nlinarith only [hm₁, hrest, hsplit]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hM : 1 ≤ M := by dsimp [M]; linarith
    by_contra! hi
    exact (not_lt_of_ge hproduct) (mul_pos (sub_pos.mpr hi) (by linarith))
  by_cases htwo : n = 2
  · subst n
    have hbound (i : Fin 2) : t i ≤ 1 := by
      have hi := hcap i
      norm_num [M] at hi
      exact hi
    have ht : ∀ i, t i = 1 := by
      have hle : ∀ i ∈ (univ : Finset (Fin 2)), t i ^ 2 ≤ (1 : ℝ) :=
        fun i _ => by simpa using pow_le_pow_left₀ (h₀ i) (hbound i) 2
      have hsum : (∑ i : Fin 2, t i ^ 2) = ∑ _ : Fin 2, (1 : ℝ) := by
        norm_num at hm₂ ⊢
        exact hm₂
      intro i
      have hi := (sum_eq_sum_iff_of_le hle).mp hsum i (mem_univ i)
      nlinarith [h₀ i]
    norm_num [ht]
  · have hn' : 2 < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
    have hM : 1 < M := by dsimp [M]; linarith
    have hc : (n : ℝ) = M+1 := by dsimp [M]; ring
    obtain ⟨a, hb, hqM, hq⟩ := hermite hM hp
    let q (x : ℝ) := 1+p*(x-1)+a*(x-1)^2
    have hle (i : Fin n) : t i ^ p ≤ q (t i) := (hq _ (h₀ i) (hcap i)).1
    have hsum : (∑ i, q (t i)) = M^p + M + (p-2*a)*((∑ i, t i)-2*M) := by
      have hterm (x : ℝ) : q x = a*x^2 + (p-2*a)*x + (1-p+a) := by dsimp [q]; ring
      simp_rw [hterm, sum_add_distrib, ← mul_sum]
      rw [hm₂]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hc, ← hqM]
      ring
    have hub : (∑ i, q (t i)) ≤ M^p + M := by
      rw [hsum]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hb.le (sub_nonneg.mpr hm₁))
    have hsumle : (∑ i, t i ^ p) ≤ ∑ i, q (t i) :=
      sum_le_sum fun i _ => hle i
    change (∑ i, t i ^ p) ≤ M^p + M ∧
      ((∑ i, t i ^ p) = M^p + M ↔ ∀ i, t i = 1 ∨ t i = M)
    refine ⟨hsumle.trans hub, ?_⟩
    constructor
    · intro heq i
      have htotal : (∑ i, t i ^ p) = ∑ i, q (t i) :=
        le_antisymm hsumle (heq ▸ hub)
      exact (hq _ (h₀ i) (hcap i)).2.mp
        ((sum_eq_sum_iff_of_le fun j _ => hle j).mp htotal i (mem_univ i))
    · intro hnodes
      have hmoment : (∑ i, (t i ^ 2 + M)) = (M+1)*(∑ i, t i) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rcases hnodes i with hi | hi <;> rw [hi] <;> ring
      rw [sum_add_distrib, hm₂] at hmoment
      have hconst : (∑ _ : Fin n, M) = (n : ℝ)*M := by simp
      rw [hconst, hc] at hmoment
      have ht : (∑ i, t i) = 2*M := by
        apply mul_left_cancel₀ (show M+1 ≠ 0 by linarith)
        rw [← hmoment]
        ring
      calc
        (∑ i, t i ^ p) = ∑ i, q (t i) :=
          sum_congr rfl fun i _ => (hq _ (h₀ i) (hcap i)).2.mpr (hnodes i)
        _ = M^p + M := by simp [hsum, ht]

end D5.S3.Combinatorics.Graph.GutermanSahaSeidelMaximum
