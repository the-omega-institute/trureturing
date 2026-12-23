/- GID: D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail
   generality: G
   mirror-B: D5/B/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail
   mirror-E: none(waiver:information-registration-supplied-separately)
   anchors: []
   utility: none
   digest: A dephased thermal single-rail link has a negative partial-transpose block exactly at the lowest-occupation threshold. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The resolved partial transpose of a dephased thermal link on the vacuum and
one-quantum input subspace. All blocks below are scaled by the same positive
factor 2(1 + n). -/

namespace D5.S3.Quantum.QuantumChannels.FockAttenuator.ThermalSingleRail

noncomputable section

private def gain (n : ℝ) : ℝ := 1 + n
private def ratio (n : ℝ) : ℝ := n / gain n
private def loss (η n : ℝ) : ℝ := η / gain n

/-- The diagonal and adjacent-coherence coefficients of the transposed Fock block
on the span of the reference-zero/level-(m+1) and reference-one/level-m states. -/
def coefficients (η n visibility : ℝ) (m : ℕ) : ℝ × ℝ × ℝ :=
  let g := gain n
  let r := ratio n
  let t := loss η n
  (r ^ (m + 1), (1 - t) * r ^ m + t * (m : ℝ) * r ^ (m - 1) / g,
    visibility * Real.sqrt (t * ((m : ℝ) + 1) / g) * r ^ m)

/-- Quadratic form of the specified real symmetric block in its phase frame. -/
def quadratic (η n visibility : ℝ) (m : ℕ) (u v : ℝ) : ℝ :=
  let (a, b, c) := coefficients η n visibility m
  a * u ^ 2 + 2 * c * u * v + b * v ^ 2

private theorem negative_quadratic_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ u v : ℝ, a * u ^ 2 + 2 * c * u * v + b * v ^ 2 < 0) ↔ a * b - c ^ 2 < 0 := by
  constructor
  · rintro ⟨u, v, h⟩
    by_contra! hdet
    by_cases hzero : a = 0
    · have hc : c = 0 := by nlinarith [sq_nonneg c]
      rw [hzero, hc] at h
      nlinarith [mul_nonneg hb (sq_nonneg v)]
    · have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero)
      have hs := sq_nonneg (a * u + c * v)
      have ht := mul_nonneg hdet (sq_nonneg v)
      have hz := mul_neg_of_pos_of_neg hp h
      nlinarith only [hs, ht, hz]
  · intro hdet
    by_cases hzero : a = 0
    · have hc : c ≠ 0 := by intro he; simp [he, hzero] at hdet
      refine ⟨-(b + 1) / (2 * c), 1, ?_⟩
      rw [hzero]
      have hid : 2 * c * (-(b + 1) / (2 * c)) = -(b + 1) := by
        field_simp
      rw [hid]
      ring_nf
      norm_num
    · have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero)
      refine ⟨-c, a, ?_⟩
      have h := mul_neg_of_pos_of_neg hp hdet
      nlinarith only [h]

private theorem determinant (η n visibility : ℝ) (m : ℕ) (hn : 0 ≤ n) (hη : 0 ≤ η) :
    let (a, b, c) := coefficients η n visibility m
    a * b - c ^ 2 =
      (ratio n ^ m * ratio n ^ m) / gain n ^ 2 *
        (n * (gain n - η) - visibility ^ 2 * η + η * (m : ℝ) * (1 - visibility ^ 2)) := by
  have hg : 0 < gain n := by unfold gain; linarith
  have ht : 0 ≤ loss η n := div_nonneg hη hg.le
  have hk : 0 ≤ (m : ℝ) + 1 := by positivity
  have hs := Real.sq_sqrt (div_nonneg (mul_nonneg ht hk) hg.le)
  dsimp [coefficients]
  rw [mul_pow, mul_pow, hs]
  cases m with
  | zero =>
    simp [ratio, loss]
    field_simp
  | succ m =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    unfold ratio loss
    field_simp
    ring

private theorem negative_block (η n visibility : ℝ) (m : ℕ) (hn : 0 ≤ n)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    (∃ u v : ℝ, quadratic η n visibility m u v < 0) ↔
      (m = 0 ∨ 0 < n) ∧
        n * (1 + n - η) + η * (m : ℝ) * (1 - visibility ^ 2) < visibility ^ 2 * η := by
  have hg : 0 < gain n := by unfold gain; linarith
  have hr : 0 ≤ ratio n := div_nonneg hn hg.le
  have ht : 0 ≤ loss η n := div_nonneg hη hg.le
  have ht₁ : loss η n ≤ 1 := (div_le_one hg).2 (by unfold gain; linarith)
  have ha : 0 ≤ ratio n ^ (m + 1) := pow_nonneg hr _
  have hb : 0 ≤ (1 - loss η n) * ratio n ^ m +
      loss η n * (m : ℝ) * ratio n ^ (m - 1) / gain n := by positivity
  have hq : (∃ u v : ℝ, quadratic η n visibility m u v < 0) ↔
      (let (a, b, c) := coefficients η n visibility m; a * b - c ^ 2) < (0 : ℝ) :=
    negative_quadratic_iff ha hb
  rw [hq]
  dsimp [coefficients]
  rw [determinant η n visibility m hn hη]
  have hp : 0 ≤ (ratio n ^ m * ratio n ^ m) / gain n ^ 2 := by positivity
  have hfactor :
      0 < (ratio n ^ m * ratio n ^ m) / gain n ^ 2 ↔ m = 0 ∨ 0 < n := by
    cases m with
    | zero => simp; positivity
    | succ m =>
      by_cases hz : n = 0
      · simp [hz, ratio]
      · have hpos : 0 < ratio n := div_pos (lt_of_le_of_ne hn (Ne.symm hz)) hg
        have hpn : 0 < n := lt_of_le_of_ne hn (Ne.symm hz)
        have hpf : 0 < (ratio n ^ (m + 1) * ratio n ^ (m + 1)) / gain n ^ 2 := by positivity
        simp [hpn, hpf]
  constructor
  · intro h
    rcases mul_neg_iff.mp h with ⟨hpos, hneg⟩ | ⟨hneg, _⟩
    · exact ⟨hfactor.mp hpos, by dsimp [gain] at hneg; linarith only [hneg]⟩
    · exact (not_lt_of_ge hp hneg).elim
  · rintro ⟨hm, h⟩
    apply mul_neg_of_pos_of_neg (hfactor.mpr hm)
    dsimp [gain]
    linarith only [h]

/-- Every resolved block obeys the stated sign criterion. Every finite window of
consecutive blocks starting at the vacuum has a negative direction exactly at the
same threshold, including for zero received noise. The omitted singleton has a
nonnegative diagonal. -/
theorem classification (η n visibility : ℝ) (hn : 0 ≤ n) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hvisibility : visibility ^ 2 ≤ 1) :
    (∀ m : ℕ, (∃ u v : ℝ, quadratic η n visibility m u v < 0) ↔
        (m = 0 ∨ 0 < n) ∧
          n * (1 + n - η) + η * (m : ℝ) * (1 - visibility ^ 2) < visibility ^ 2 * η) ∧
    (∀ k : ℕ, (∃ u v : Fin (k + 1) → ℝ,
        (∑ m : Fin (k + 1), quadratic η n visibility m (u m) (v m)) < 0) ↔
        n * (1 + n - η) < visibility ^ 2 * η) := by
  classical
  refine ⟨fun m => negative_block η n visibility m hn hη hη₁, fun k => ?_⟩
  constructor
  · rintro ⟨u, v, h⟩
    by_contra! hno
    apply (not_lt_of_ge (Finset.sum_nonneg (fun m _ => ?_))) h
    by_contra! hm
    have hsign := ((negative_block η n visibility m hn hη hη₁).mp ⟨u m, v m, hm⟩).2
    have hcost : 0 ≤ η * (m : ℝ) * (1 - visibility ^ 2) := by positivity
    linarith only [hcost, hno, hsign]
  · intro h
    obtain ⟨u, v, huv⟩ := (negative_block η n visibility 0 hn hη hη₁).mpr
      ⟨Or.inl rfl, by simpa using h⟩
    refine ⟨fun m => if m = 0 then u else 0, fun m => if m = 0 then v else 0, ?_⟩
    rw [Finset.sum_eq_single (0 : Fin (k + 1))
      (fun m _ hm => by simp [hm, quadratic, coefficients]) (by simp)]
    simpa using huv

end

end D5.S3.Quantum.QuantumChannels.FockAttenuator.ThermalSingleRail
