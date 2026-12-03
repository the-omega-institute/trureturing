/- GID: D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Fifteen signatures classify positive distance inertia at two levels. -/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Fin

open Matrix BigOperators

namespace SchmidtTura

private def PositivePlane {ι : Type*} (q : (ι → ℝ) → ℝ) : Prop :=
  ∃ x y : ι → ℝ, ∀ s t : ℝ, s ≠ 0 ∨ t ≠ 0 → 0 < q (fun i => s * x i + t * y i)

private theorem PositivePlane.mono {ι : Type*} {q r : (ι → ℝ) → ℝ}
    (h : ∀ x, q x ≤ r x) : PositivePlane q → PositivePlane r := by
  rintro ⟨x, y, hxy⟩
  exact ⟨x, y, fun s t hst => (hxy s t hst).trans_le (h _)⟩

private theorem noPlaneOfHyperplane {q : (Fin 4 → ℝ) → ℝ} (w : Fin 4 → ℝ)
    (h : ∀ x, ∑ i, w i * x i = 0 → q x ≤ 0) : ¬ PositivePlane q := by
  rintro ⟨x, y, hxy⟩
  let a := ∑ i, w i * x i
  let b := ∑ i, w i * y i
  by_cases hab : a = 0 ∧ b = 0
  · have h₁ : q (fun i => 1 * x i + 0 * y i) ≤ 0 := h _ (by simpa [a] using hab.1)
    exact (not_lt_of_ge h₁) (hxy 1 0 (Or.inl one_ne_zero))
  · have hp : b ≠ 0 ∨ -a ≠ 0 := by
      by_cases hb : b = 0
      · exact Or.inr (neg_ne_zero.mpr fun ha => hab ⟨ha, hb⟩)
      · exact Or.inl hb
    have h₁ : ∑ i, w i * (b * x i + -a * y i) = 0 := by
      simp only [mul_add, mul_left_comm (w _), Finset.sum_add_distrib, ← Finset.mul_sum]
      change b * a + -a * b = 0
      ring
    exact (not_lt_of_ge (h _ h₁)) (hxy b (-a) hp)

private def pencil (a b c d : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 -
    (a * x 0 ^ 2 + b * (x 1 - x 0) ^ 2 + c * (x 2 - x 1) ^ 2 + d * (x 3 - x 2) ^ 2)

private theorem pencil_mono {a b c d A B C D : ℝ}
    (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c) (hd : D ≤ d) (x : Fin 4 → ℝ) :
    pencil a b c d x ≤ pencil A B C D x := by
  unfold pencil
  gcongr

private theorem posTwoSquares {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : s ≠ 0 ∨ t ≠ 0) : 0 < a * s ^ 2 + b * t ^ 2 := by
  rcases h with hs | ht
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero hs))
      (mul_nonneg hb.le (sq_nonneg t))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg s))
      (mul_pos hb (sq_pos_of_ne_zero ht))

private noncomputable def signaturePencil (a b c d : ℕ) :=
  pencil (2 / (a : ℝ)) (1 / (b : ℝ)) (2 / (c : ℝ)) (1 / (d : ℝ))

private theorem coefficient_le (a A : ℕ) (ha : 0 < a) (h : a ≤ A) (c : ℝ)
    (hc : 0 ≤ c) : c / (A : ℝ) ≤ c / (a : ℝ) :=
  div_le_div_of_nonneg_left hc (by exact_mod_cast ha) (by exact_mod_cast h)

private theorem signaturePencil_mono {a b c d A B C D : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (haA : a ≤ A) (hbB : b ≤ B) (hcC : c ≤ C) (hdD : d ≤ D) (x : Fin 4 → ℝ) :
    signaturePencil a b c d x ≤ signaturePencil A B C D x :=
  pencil_mono (coefficient_le a A ha haA 2 (by norm_num))
    (coefficient_le b B hb hbB 1 (by norm_num)) (coefficient_le c C hc hcC 2 (by norm_num))
    (coefficient_le d D hd hdD 1 (by norm_num)) x

/-- Entrywise domination of one of the fifteen signatures in Conjecture 8.3. -/
def Listed (a b c d : ℕ) : Prop :=
  (9 ≤ d) ∨
  (2 ≤ c ∧ 4 ≤ d) ∨
  (3 ≤ c ∧ 3 ≤ d) ∨
  (2 ≤ b ∧ 7 ≤ d) ∨
  (3 ≤ b ∧ 6 ≤ d) ∨
  (5 ≤ b ∧ 5 ≤ d) ∨
  (2 ≤ a ∧ 5 ≤ d) ∨
  (3 ≤ a ∧ 3 ≤ d) ∨
  (3 ≤ a ∧ 3 ≤ b) ∨
  (4 ≤ a ∧ 2 ≤ b) ∨
  (5 ≤ a ∧ 2 ≤ d) ∨
  (5 ≤ a ∧ 5 ≤ c) ∨
  (6 ≤ a ∧ 3 ≤ c) ∨
  (7 ≤ a ∧ 2 ≤ c) ∨
  (9 ≤ a)

set_option maxHeartbeats 2500000 in
private theorem classified (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    PositivePlane (signaturePencil a b c d) ↔ Listed a b c d := by
  constructor
  · intro hplane
    by_contra hlist
    unfold Listed at hlist
    have covered :
      (a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 8) ∨
      (a ≤ 1 ∧ b ≤ 2 ∧ c ≤ 1 ∧ d ≤ 6) ∨
      (a ≤ 1 ∧ b ≤ 4 ∧ c ≤ 1 ∧ d ≤ 5) ∨
      (a ≤ 2 ∧ c ≤ 1 ∧ d ≤ 4) ∨
      (a ≤ 2 ∧ c ≤ 2 ∧ d ≤ 3) ∨
      (a ≤ 2 ∧ d ≤ 2) ∨
      (a ≤ 3 ∧ b ≤ 2 ∧ d ≤ 2) ∨
      (a ≤ 4 ∧ b ≤ 1 ∧ d ≤ 2) ∨
      (a ≤ 5 ∧ b ≤ 1 ∧ c ≤ 4 ∧ d ≤ 1) ∨
      (a ≤ 6 ∧ b ≤ 1 ∧ c ≤ 2 ∧ d ≤ 1) ∨
      (a ≤ 8 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1) := by
      simp only [not_or] at hlist
      obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14⟩ := hlist
      by_cases ha1 : a = 1
      · by_cases hc1 : c = 1
        · by_cases hb1 : b = 1
          · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
          · by_cases hb2 : b = 2
            · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
            · by_cases hb4 : b ≤ 4
              · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
        · by_cases hc2 : c = 2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
      · by_cases ha2 : a = 2
        · have hd4 : d ≤ 4 := by
            by_contra! h
            exact p6 ⟨by omega, by omega⟩
          by_cases hd2 : d ≤ 2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
          · by_cases hd3 : d = 3
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
        · by_cases ha3 : a = 3
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))
          · by_cases ha4 : a = 4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))))
            · have hb1 : b ≤ 1 := by
                by_contra! h
                exact p9 ⟨by omega, by omega⟩
              have hd1 : d ≤ 1 := by
                by_contra! h
                exact p10 ⟨by omega, by omega⟩
              by_cases ha5 : a = 5
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))))))))
              · by_cases ha6 : a = 6
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)))))))))
    rcases covered with ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩ | ⟨hA, hC, hD⟩ | ⟨hA, hC, hD⟩ | ⟨hA, hD⟩ | ⟨hA, hB, hD⟩ | ⟨hA, hB, hD⟩ | ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩
    · have bound_0 : ¬ PositivePlane (pencil 2 1 2 (1 / 8)) := by
        apply noPlaneOfHyperplane ![0, 0, 1, 7]
        intro x hx
        have hzero : (1 * x 2 + 7 * x 3) = 0 := by
          simpa [Fin.sum_univ_four] using hx
        have heq : pencil 2 1 2 (1 / 8) x =
            (-2) * (1 * x 0 + (-1 / 2) * x 1) ^ 2 +
            (-7 / 2) * (1 * x 1 + (-4 / 7) * x 2) ^ 2 +
            (1 / 56) * (1 * x 2 + 7 * x 3) ^ 2 := by
          unfold pencil
          ring
        rw [heq, hzero]
        nlinarith only [sq_nonneg (1 * x 0 + (-1 / 2) * x 1), sq_nonneg (1 * x 1 + (-4 / 7) * x 2)]
      apply bound_0
      apply PositivePlane.mono (fun v => pencil_mono ?_ ?_ ?_ ?_ v) hplane
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le a 1 ha hA 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le b 1 hb hB 1 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le c 1 hc hC 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le d 8 hd hD 1 (by norm_num)
    · have bound_1 : ¬ PositivePlane (pencil 2 (1 / 2) 2 (1 / 6)) := by
        apply noPlaneOfHyperplane ![0, 0, 1, 5]
        intro x hx
        have hzero : (1 * x 2 + 5 * x 3) = 0 := by
          simpa [Fin.sum_univ_four] using hx
        have heq : pencil 2 (1 / 2) 2 (1 / 6) x =
            (-3 / 2) * (1 * x 0 + (-1 / 3) * x 1) ^ 2 +
            (-10 / 3) * (1 * x 1 + (-3 / 5) * x 2) ^ 2 +
            (1 / 30) * (1 * x 2 + 5 * x 3) ^ 2 := by
          unfold pencil
          ring
        rw [heq, hzero]
        nlinarith only [sq_nonneg (1 * x 0 + (-1 / 3) * x 1), sq_nonneg (1 * x 1 + (-3 / 5) * x 2)]
      apply bound_1
      apply PositivePlane.mono (fun v => pencil_mono ?_ ?_ ?_ ?_ v) hplane
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le a 1 ha hA 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le b 2 hb hB 1 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le c 1 hc hC 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le d 6 hd hD 1 (by norm_num)
    · have bound_2 : ¬ PositivePlane (pencil 2 (1 / 4) 2 (1 / 5)) := by
        apply noPlaneOfHyperplane ![0, 0, 1, 4]
        intro x hx
        have hzero : (1 * x 2 + 4 * x 3) = 0 := by
          simpa [Fin.sum_univ_four] using hx
        have heq : pencil 2 (1 / 4) 2 (1 / 5) x =
            (-5 / 4) * (1 * x 0 + (-1 / 5) * x 1) ^ 2 +
            (-16 / 5) * (1 * x 1 + (-5 / 8) * x 2) ^ 2 +
            (1 / 20) * (1 * x 2 + 4 * x 3) ^ 2 := by
          unfold pencil
          ring
        rw [heq, hzero]
        nlinarith only [sq_nonneg (1 * x 0 + (-1 / 5) * x 1), sq_nonneg (1 * x 1 + (-5 / 8) * x 2)]
      apply bound_2
      apply PositivePlane.mono (fun v => pencil_mono ?_ ?_ ?_ ?_ v) hplane
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le a 1 ha hA 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le b 4 hb hB 1 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le c 1 hc hC 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le d 5 hd hD 1 (by norm_num)
    · have bound_3 : ¬ PositivePlane (pencil 1 0 2 (1 / 4)) := by
        apply noPlaneOfHyperplane ![0, 0, 1, 3]
        intro x hx
        have hzero : (1 * x 2 + 3 * x 3) = 0 := by
          simpa [Fin.sum_univ_four] using hx
        have heq : pencil 1 0 2 (1 / 4) x =
            (-3) * (1 * x 1 + (-2 / 3) * x 2) ^ 2 +
            (1 / 12) * (1 * x 2 + 3 * x 3) ^ 2 := by
          unfold pencil
          ring
        rw [heq, hzero]
        nlinarith only [sq_nonneg (1 * x 1 + (-2 / 3) * x 2)]
      apply bound_3
      apply PositivePlane.mono (fun v => pencil_mono ?_ ?_ ?_ ?_ v) hplane
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le a 2 ha hA 2 (by norm_num)
      · positivity
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le c 1 hc hC 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le d 4 hd hD 1 (by norm_num)
    · have bound_4 : ¬ PositivePlane (pencil 1 0 1 (1 / 3)) := by
        apply noPlaneOfHyperplane ![0, 0, 1, 2]
        intro x hx
        have hzero : (1 * x 2 + 2 * x 3) = 0 := by
          simpa [Fin.sum_univ_four] using hx
        have heq : pencil 1 0 1 (1 / 3) x =
            (-2) * (1 * x 1 + (-1 / 2) * x 2) ^ 2 +
            (1 / 6) * (1 * x 2 + 2 * x 3) ^ 2 := by
          unfold pencil
          ring
        rw [heq, hzero]
        nlinarith only [sq_nonneg (1 * x 1 + (-1 / 2) * x 2)]
      apply bound_4
      apply PositivePlane.mono (fun v => pencil_mono ?_ ?_ ?_ ?_ v) hplane
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le a 2 ha hA 2 (by norm_num)
      · positivity
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le c 2 hc hC 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le d 3 hd hD 1 (by norm_num)
    · have bound_5 : ¬ PositivePlane (pencil 1 0 0 (1 / 2)) := by
        apply noPlaneOfHyperplane ![0, 0, 1, 1]
        intro x hx
        have hzero : (1 * x 2 + 1 * x 3) = 0 := by
          simpa [Fin.sum_univ_four] using hx
        have heq : pencil 1 0 0 (1 / 2) x =
            (-1) * (1 * x 1) ^ 2 +
            (1 / 2) * (1 * x 2 + 1 * x 3) ^ 2 := by
          unfold pencil
          ring
        rw [heq, hzero]
        nlinarith only [sq_nonneg (1 * x 1)]
      apply bound_5
      apply PositivePlane.mono (fun v => pencil_mono ?_ ?_ ?_ ?_ v) hplane
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le a 2 ha hA 2 (by norm_num)
      · positivity
      · positivity
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le d 2 hd hD 1 (by norm_num)
    · have bound_6 : ¬ PositivePlane (pencil (2 / 3) (1 / 2) 0 (1 / 2)) := by
        apply noPlaneOfHyperplane ![0, 0, 1, 1]
        intro x hx
        have hzero : (1 * x 2 + 1 * x 3) = 0 := by
          simpa [Fin.sum_univ_four] using hx
        have heq : pencil (2 / 3) (1 / 2) 0 (1 / 2) x =
            (-1 / 6) * (1 * x 0 + (-3) * x 1) ^ 2 +
            (1 / 2) * (1 * x 2 + 1 * x 3) ^ 2 := by
          unfold pencil
          ring
        rw [heq, hzero]
        nlinarith only [sq_nonneg (1 * x 0 + (-3) * x 1)]
      apply bound_6
      apply PositivePlane.mono (fun v => pencil_mono ?_ ?_ ?_ ?_ v) hplane
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le a 3 ha hA 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le b 2 hb hB 1 (by norm_num)
      · positivity
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le d 2 hd hD 1 (by norm_num)
    · have bound_7 : ¬ PositivePlane (pencil (1 / 2) 1 0 (1 / 2)) := by
        apply noPlaneOfHyperplane ![0, 0, 1, 1]
        intro x hx
        have hzero : (1 * x 2 + 1 * x 3) = 0 := by
          simpa [Fin.sum_univ_four] using hx
        have heq : pencil (1 / 2) 1 0 (1 / 2) x =
            (-1 / 2) * (1 * x 0 + (-2) * x 1) ^ 2 +
            (1 / 2) * (1 * x 2 + 1 * x 3) ^ 2 := by
          unfold pencil
          ring
        rw [heq, hzero]
        nlinarith only [sq_nonneg (1 * x 0 + (-2) * x 1)]
      apply bound_7
      apply PositivePlane.mono (fun v => pencil_mono ?_ ?_ ?_ ?_ v) hplane
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le a 4 ha hA 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le b 1 hb hB 1 (by norm_num)
      · positivity
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le d 2 hd hD 1 (by norm_num)
    · have bound_8 : ¬ PositivePlane (pencil (2 / 5) 1 (1 / 2) 1) := by
        apply noPlaneOfHyperplane ![0, 1, 0, 2]
        intro x hx
        have hzero : (1 * x 1 + 2 * x 3) = 0 := by
          simpa [Fin.sum_univ_four] using hx
        have heq : pencil (2 / 5) 1 (1 / 2) 1 x =
            (-2 / 5) * (1 * x 0 + (-5 / 2) * x 1) ^ 2 +
            (-1 / 2) * ((-1) * x 1 + 1 * x 2 + (-2) * x 3) ^ 2 +
            (1 / 2) * (1 * x 1 + 2 * x 3) ^ 2 := by
          unfold pencil
          ring
        rw [heq, hzero]
        nlinarith only [sq_nonneg (1 * x 0 + (-5 / 2) * x 1), sq_nonneg ((-1) * x 1 + 1 * x 2 + (-2) * x 3)]
      apply bound_8
      apply PositivePlane.mono (fun v => pencil_mono ?_ ?_ ?_ ?_ v) hplane
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le a 5 ha hA 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le b 1 hb hB 1 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le c 4 hc hC 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le d 1 hd hD 1 (by norm_num)
    · have bound_9 : ¬ PositivePlane (pencil (1 / 3) 1 1 1) := by
        apply noPlaneOfHyperplane ![0, 1, 0, 1]
        intro x hx
        have hzero : (1 * x 1 + 1 * x 3) = 0 := by
          simpa [Fin.sum_univ_four] using hx
        have heq : pencil (1 / 3) 1 1 1 x =
            (-1 / 3) * (1 * x 0 + (-3) * x 1) ^ 2 +
            (-1) * ((-1) * x 1 + 1 * x 2 + (-1) * x 3) ^ 2 +
            1 * (1 * x 1 + 1 * x 3) ^ 2 := by
          unfold pencil
          ring
        rw [heq, hzero]
        nlinarith only [sq_nonneg (1 * x 0 + (-3) * x 1), sq_nonneg ((-1) * x 1 + 1 * x 2 + (-1) * x 3)]
      apply bound_9
      apply PositivePlane.mono (fun v => pencil_mono ?_ ?_ ?_ ?_ v) hplane
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le a 6 ha hA 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le b 1 hb hB 1 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le c 2 hc hC 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le d 1 hd hD 1 (by norm_num)
    · have bound_10 : ¬ PositivePlane (pencil (1 / 4) 1 2 1) := by
        apply noPlaneOfHyperplane ![0, 1, 0, (1 / 2)]
        intro x hx
        have hzero : (1 * x 1 + (1 / 2) * x 3) = 0 := by
          simpa [Fin.sum_univ_four] using hx
        have heq : pencil (1 / 4) 1 2 1 x =
            (-1 / 4) * (1 * x 0 + (-4) * x 1) ^ 2 +
            (-2) * ((-1) * x 1 + 1 * x 2 + (-1 / 2) * x 3) ^ 2 +
            2 * (1 * x 1 + (1 / 2) * x 3) ^ 2 := by
          unfold pencil
          ring
        rw [heq, hzero]
        nlinarith only [sq_nonneg (1 * x 0 + (-4) * x 1), sq_nonneg ((-1) * x 1 + 1 * x 2 + (-1 / 2) * x 3)]
      apply bound_10
      apply PositivePlane.mono (fun v => pencil_mono ?_ ?_ ?_ ?_ v) hplane
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le a 8 ha hA 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le b 1 hb hB 1 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le c 1 hc hC 2 (by norm_num)
      · simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, show (2 : ℝ) / 2 = 1 by norm_num,
          show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (2 : ℝ) / 6 = 1 / 3 by norm_num, show (2 : ℝ) / 8 = 1 / 4 by norm_num] using coefficient_le d 1 hd hD 1 (by norm_num)
  · intro hlist
    unfold Listed at hlist
    rcases hlist with hD | ⟨hC, hD⟩ | ⟨hC, hD⟩ | ⟨hB, hD⟩ | ⟨hB, hD⟩ | ⟨hB, hD⟩ | ⟨hA, hD⟩ | ⟨hA, hD⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hD⟩ | ⟨hA, hC⟩ | ⟨hA, hC⟩ | ⟨hA, hC⟩ | hA
    · have witness_0 : PositivePlane (signaturePencil 1 1 1 9) := by
        refine ⟨![(2 / 7), (4 / 7), 1, 0], ![(-1), (-2), (-7 / 2), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 1 1 1 9 (fun i => s * ![(2 / 7), (4 / 7), 1, 0] i + t * ![(-1), (-2), (-7 / 2), 1] i) =
            (2 / 63) * s ^ 2 + (1 / 2) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega) hD) witness_0
    · have witness_1 : PositivePlane (signaturePencil 1 1 2 4) := by
        refine ⟨![(1 / 5), (2 / 5), 1, 0], ![(-1 / 3), (-2 / 3), (-5 / 3), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 1 1 2 4 (fun i => s * ![(1 / 5), (2 / 5), 1, 0] i + t * ![(-1 / 3), (-2 / 3), (-5 / 3), 1] i) =
            (3 / 20) * s ^ 2 + (1 / 3) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) hC hD) witness_1
    · have witness_2 : PositivePlane (signaturePencil 1 1 3 3) := by
        refine ⟨![(2 / 13), (4 / 13), 1, 0], ![(-1 / 4), (-1 / 2), (-13 / 8), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 1 1 3 3 (fun i => s * ![(2 / 13), (4 / 13), 1, 0] i + t * ![(-1 / 4), (-1 / 2), (-13 / 8), 1] i) =
            (8 / 39) * s ^ 2 + (1 / 8) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) hC hD) witness_2
    · have witness_3 : PositivePlane (signaturePencil 1 2 1 7) := by
        refine ⟨![(1 / 5), (3 / 5), 1, 0], ![(-1 / 2), (-3 / 2), (-5 / 2), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 1 2 1 7 (fun i => s * ![(1 / 5), (3 / 5), 1, 0] i + t * ![(-1 / 2), (-3 / 2), (-5 / 2), 1] i) =
            (2 / 35) * s ^ 2 + (1 / 2) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        (by omega) hB (by omega) hD) witness_3
    · have witness_4 : PositivePlane (signaturePencil 1 3 1 6) := by
        refine ⟨![(2 / 13), (8 / 13), 1, 0], ![(-2 / 5), (-8 / 5), (-13 / 5), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 1 3 1 6 (fun i => s * ![(2 / 13), (8 / 13), 1, 0] i + t * ![(-2 / 5), (-8 / 5), (-13 / 5), 1] i) =
            (5 / 78) * s ^ 2 + (2 / 5) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        (by omega) hB (by omega) hD) witness_4
    · have witness_5 : PositivePlane (signaturePencil 1 5 1 5) := by
        refine ⟨![(2 / 19), (12 / 19), 1, 0], ![(-1 / 3), (-2), (-19 / 6), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 1 5 1 5 (fun i => s * ![(2 / 19), (12 / 19), 1, 0] i + t * ![(-1 / 3), (-2), (-19 / 6), 1] i) =
            (6 / 95) * s ^ 2 + (1 / 6) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        (by omega) hB (by omega) hD) witness_5
    · have witness_6 : PositivePlane (signaturePencil 2 1 1 5) := by
        refine ⟨![(2 / 3), (2 / 3), 1, 0], ![(-1), (-1), (-3 / 2), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 2 1 1 5 (fun i => s * ![(2 / 3), (2 / 3), 1, 0] i + t * ![(-1), (-1), (-3 / 2), 1] i) =
            (2 / 15) * s ^ 2 + (1 / 2) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        hA (by omega) (by omega) hD) witness_6
    · have witness_7 : PositivePlane (signaturePencil 3 1 1 3) := by
        refine ⟨![(6 / 5), (4 / 5), 1, 0], ![(-3 / 2), (-1), (-5 / 4), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 3 1 1 3 (fun i => s * ![(6 / 5), (4 / 5), 1, 0] i + t * ![(-3 / 2), (-1), (-5 / 4), 1] i) =
            (4 / 15) * s ^ 2 + (1 / 4) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        hA (by omega) (by omega) hD) witness_7
    · have witness_8 : PositivePlane (signaturePencil 3 3 1 1) := by
        refine ⟨![1, (1 / 10), 0, 0], ![(-3), 0, (1 / 2), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 3 3 1 1 (fun i => s * ![1, (1 / 10), 0, 0] i + t * ![(-3), 0, (1 / 2), 1] i) =
            (1 / 30) * s ^ 2 + (1 / 2) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        hA hB (by omega) (by omega)) witness_8
    · have witness_9 : PositivePlane (signaturePencil 4 2 1 1) := by
        refine ⟨![1, (1 / 7), 0, 0], ![(-2), 0, (1 / 2), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 4 2 1 1 (fun i => s * ![1, (1 / 7), 0, 0] i + t * ![(-2), 0, (1 / 2), 1] i) =
            (1 / 14) * s ^ 2 + (1 / 2) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        hA hB (by omega) (by omega)) witness_9
    · have witness_10 : PositivePlane (signaturePencil 5 1 1 2) := by
        refine ⟨![(10 / 3), (4 / 3), 1, 0], ![(-10 / 7), (-4 / 7), (-3 / 7), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 5 1 1 2 (fun i => s * ![(10 / 3), (4 / 3), 1, 0] i + t * ![(-10 / 7), (-4 / 7), (-3 / 7), 1] i) =
            (7 / 6) * s ^ 2 + (2 / 7) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        hA (by omega) (by omega) hD) witness_10
    · have witness_11 : PositivePlane (signaturePencil 5 1 5 1) := by
        refine ⟨![(5 / 2), 1, 0, 0], ![(-5), (-2), (1 / 2), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 5 1 5 1 (fun i => s * ![(5 / 2), 1, 0, 0] i + t * ![(-5), (-2), (1 / 2), 1] i) =
            (1 / 10) * s ^ 2 + (1 / 2) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        hA (by omega) hC (by omega)) witness_11
    · have witness_12 : PositivePlane (signaturePencil 6 1 3 1) := by
        refine ⟨![3, 1, 0, 0], ![(-3), (-1), (1 / 2), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 6 1 3 1 (fun i => s * ![3, 1, 0, 0] i + t * ![(-3), (-1), (1 / 2), 1] i) =
            (1 / 3) * s ^ 2 + (1 / 2) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        hA (by omega) hC (by omega)) witness_12
    · have witness_13 : PositivePlane (signaturePencil 7 1 2 1) := by
        refine ⟨![(7 / 2), 1, 0, 0], ![(-7 / 3), (-2 / 3), (1 / 3), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 7 1 2 1 (fun i => s * ![(7 / 2), 1, 0, 0] i + t * ![(-7 / 3), (-2 / 3), (1 / 3), 1] i) =
            (1 / 2) * s ^ 2 + (1 / 3) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        hA (by omega) hC (by omega)) witness_13
    · have witness_14 : PositivePlane (signaturePencil 9 1 1 1) := by
        refine ⟨![(9 / 2), 1, 0, 0], ![(-9 / 5), (-2 / 5), (1 / 10), 1], ?_⟩
        intro s t h
        have heq : signaturePencil 9 1 1 1 (fun i => s * ![(9 / 2), 1, 0, 0] i + t * ![(-9 / 5), (-2 / 5), (1 / 10), 1] i) =
            (1 / 2) * s ^ 2 + (1 / 10) * t ^ 2 := by
          simp [signaturePencil, pencil, Fin.isValue]
          ring
        rw [heq]
        exact posTwoSquares (by norm_num) (by norm_num) h
      exact PositivePlane.mono (signaturePencil_mono (by decide) (by decide) (by decide) (by decide)
        hA (by omega) (by omega) (by omega)) witness_14

private def matrixForm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

private def weightedSquares {ι : Type*} [Fintype ι] (l x : ι → ℝ) : ℝ :=
  ∑ i, l i * x i ^ 2

private theorem diagonalPlane {ι : Type*} [Fintype ι] [DecidableEq ι] (l : ι → ℝ) :
    PositivePlane (weightedSquares l) ↔ ∃ i j, i ≠ j ∧ 0 < l i ∧ 0 < l j := by
  classical
  constructor
  · rintro ⟨x, y, hxy⟩
    obtain ⟨i, hi⟩ : ∃ i, 0 < l i := by
      by_contra! h
      have he : weightedSquares l (fun j => 1 * x j + 0 * y j) ≤ 0 :=
        Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (h j) (sq_nonneg _)
      exact (not_lt_of_ge he) (hxy 1 0 (Or.inl one_ne_zero))
    by_contra! h
    have hrest (j : ι) (hj : j ≠ i) : l j ≤ 0 := h i j (Ne.symm hj) hi
    have contradiction_of_cancel (s t : ℝ) (hp : s ≠ 0 ∨ t ≠ 0)
        (hz : s * x i + t * y i = 0) : False := by
      have hnonpos : weightedSquares l (fun j => s * x j + t * y j) ≤ 0 := by
        apply Finset.sum_nonpos
        intro j _
        by_cases hj : j = i
        · simp [hj, hz]
        · exact mul_nonpos_of_nonpos_of_nonneg (hrest j hj) (sq_nonneg _)
      exact (not_lt_of_ge hnonpos) (hxy s t hp)
    by_cases hx : x i = 0
    · exact contradiction_of_cancel 1 0 (Or.inl one_ne_zero) (by simp [hx])
    · exact contradiction_of_cancel (y i) (-x i) (Or.inr (neg_ne_zero.mpr hx)) (by ring)
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨Pi.single (M := fun _ : ι => ℝ) i 1, Pi.single (M := fun _ : ι => ℝ) j 1, ?_⟩
    intro s t hp
    have hsum : weightedSquares l (fun k => s * Pi.single (M := fun _ : ι => ℝ) i 1 k + t * Pi.single (M := fun _ : ι => ℝ) j 1 k) =
        l i * s ^ 2 + l j * t ^ 2 := by
      unfold weightedSquares
      calc
        _ = ∑ k, ((if k = i then l i * s ^ 2 else 0) +
            (if k = j then l j * t ^ 2 else 0)) := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hki : k = i
          · subst k
            simp [hij]
          · by_cases hkj : k = j
            · subst k
              simp [Ne.symm hij]
            · simp [hki, hkj]
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [hsum]
    rcases hp with hs | ht
    · exact add_pos_of_pos_of_nonneg (mul_pos hi (sq_pos_of_ne_zero hs))
        (mul_nonneg hj.le (sq_nonneg t))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hi.le (sq_nonneg s))
        (mul_pos hj (sq_pos_of_ne_zero ht))

private theorem spectralPlane {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    PositivePlane (matrixForm A) ↔
      ∃ i j, i ≠ j ∧ 0 < hA.eigenvalues i ∧ 0 < hA.eigenvalues j := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let V : Matrix ι ι ℝ := star U
  have htranspose : Uᵀ = V := by
    ext i j
    simp [V, Matrix.star_eq_conjTranspose]
  have hvu : V * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hA' : A = U * diagonal hA.eigenvalues * V := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hdiag (x : ι → ℝ) :
      matrixForm A x = weightedSquares hA.eigenvalues (V *ᵥ x) := by
    unfold matrixForm weightedSquares
    conv_lhs => rw [hA']
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, htranspose]
    unfold dotProduct
    simp only [mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hmul (M : Matrix ι ι ℝ) (x y : ι → ℝ) (s t : ℝ) :
      M *ᵥ (fun i => s * x i + t * y i) =
        fun i => s * (M *ᵥ x) i + t * (M *ᵥ y) i := by
    change M *ᵥ (s • x + t • y) = s • (M *ᵥ x) + t • (M *ᵥ y)
    simp [mulVec_add, mulVec_smul]
  rw [← diagonalPlane]
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨V *ᵥ x, V *ᵥ y, fun s t hp => ?_⟩
    simpa only [hdiag, hmul] using h s t hp
  · rintro ⟨x, y, h⟩
    refine ⟨U *ᵥ x, U *ᵥ y, fun s t hp => ?_⟩
    rw [hdiag, hmul, mulVec_mulVec, mulVec_mulVec, hvu, one_mulVec, one_mulVec]
    exact h s t hp

/-- Vertices of the four cells in creation order. -/
abbrev Vertex (a b c d : ℕ) := Σ i : Fin 4, Fin (![a, b, c, d] i)

private def blockWeight (i : Fin 4) : ℝ := if i = 0 ∨ i = 2 then 2 else 1

private def thresholdGraph (a b c d : ℕ) : SimpleGraph (Vertex a b c d) where
  Adj u v := u ≠ v ∧ ((max u.1 v.1 : Fin 4) = 1 ∨ max u.1 v.1 = 3)
  symm := ⟨fun {u v} h => ⟨Ne.symm h.1, by simpa only [max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The distance matrix of the graph with two isolated runs alternating with two dominating runs. -/
noncomputable def distanceMatrix (a b c d : ℕ) :
    Matrix (Vertex a b c d) (Vertex a b c d) ℝ :=
  fun u v => ((thresholdGraph a b c d).dist u v : ℝ)

private theorem distanceMatrix_apply {a b c d : ℕ} (hd : 0 < d) (u v : Vertex a b c d) :
    distanceMatrix a b c d u v = if u = v then 0 else blockWeight (max u.1 v.1) := by
  classical
  by_cases h : u = v
  · subst v
    simp [distanceMatrix]
  · rw [ite_eq_right h]
    let G := thresholdGraph a b c d
    let t := max u.1 v.1
    have ht := (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) t
    have htwo (hn : ¬ G.Adj u v) : G.dist u v = 2 := by
      let w : Vertex a b c d := ⟨3, ⟨0, hd⟩⟩
      have hadj (z : Vertex a b c d) (hz : z ≠ w) : G.Adj z w := by
        refine ⟨hz, Or.inr ?_⟩
        change max z.1 (3 : Fin 4) = 3
        exact max_eq_right (by exact Fin.le_last z.1)
      have huw : u ≠ w := by
        rintro rfl
        exact hn ((hadj v (Ne.symm h)).symm)
      have hvw : v ≠ w := by
        rintro rfl
        exact hn (hadj u h)
      have he : G.edist u v = 2 := SimpleGraph.edist_eq_two_iff.mpr
        ⟨h, hn, ⟨w, G.mem_commonNeighbors.mpr ⟨hadj u huw, hadj v hvw⟩⟩⟩
      simp [SimpleGraph.dist, he]
    change (G.dist u v : ℝ) = blockWeight t
    rcases ht with ht | ht | ht | ht
    · rw [ht, htwo (by rintro ⟨_, h'⟩; change t = 1 ∨ t = 3 at h'; simp [ht] at h')]
      norm_num [blockWeight]
    · rw [ht, SimpleGraph.dist_eq_one_iff_adj.mpr (show G.Adj u v from ⟨h, Or.inl ht⟩)]
      norm_num [blockWeight]
    · rw [ht, htwo (by rintro ⟨_, h'⟩; change t = 1 ∨ t = 3 at h'; simp [ht] at h')]
      norm_num [blockWeight]
    · rw [ht, SimpleGraph.dist_eq_one_iff_adj.mpr (show G.Adj u v from ⟨h, Or.inr ht⟩)]
      norm_num [blockWeight]

private theorem distanceHermitian (a b c d : ℕ) : (distanceMatrix a b c d).IsHermitian := by
  ext i j
  simp [distanceMatrix, Matrix.conjTranspose_apply, SimpleGraph.dist_comm]

/-- At least two strictly positive distance eigenvalues, counted with multiplicity. -/
def TwoPositive (a b c d : ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ 0 < (distanceHermitian a b c d).eigenvalues i ∧
    0 < (distanceHermitian a b c d).eigenvalues j

private def blockSums {a b c d : ℕ} (z : Vertex a b c d → ℝ) (i : Fin 4) : ℝ :=
  ∑ v : Fin (![a, b, c, d] i), z ⟨i, v⟩

private def cumulative (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![y 0, y 0 + y 1, y 0 + y 1 + y 2, y 0 + y 1 + y 2 + y 3]

private def differences (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0, x 1 - x 0, x 2 - x 1, x 3 - x 2]

private theorem cum_diffs (x : Fin 4 → ℝ) : cumulative (differences x) = x := by
  funext i
  fin_cases i <;> simp [cumulative, differences]

private theorem telescopes (y : Fin 4 → ℝ) :
    (∑ i, ∑ j, blockWeight (max i j) * y i * y j) =
      cumulative y 0 ^ 2 - cumulative y 1 ^ 2 + cumulative y 2 ^ 2 + cumulative y 3 ^ 2 := by
  simp [Fin.sum_univ_four, blockWeight, cumulative, max_def]
  ring

private theorem blockForm {a b c d : ℕ} (hd : 0 < d) (z : Vertex a b c d → ℝ) :
    matrixForm (distanceMatrix a b c d) z =
      (∑ i, ∑ j, blockWeight (max i j) * blockSums z i * blockSums z j) -
        ∑ i, blockWeight i * ∑ v : Fin (![a, b, c, d] i), z ⟨i, v⟩ ^ 2 := by
  let B : Matrix (Vertex a b c d) (Vertex a b c d) ℝ :=
    fun u v => blockWeight (max u.1 v.1)
  let D := diagonal (fun u : Vertex a b c d => blockWeight u.1)
  have heq : distanceMatrix a b c d = B - D := by
    ext u v
    rw [Matrix.sub_apply, distanceMatrix_apply hd]
    by_cases h : u = v
    · subst v
      simp [B, D]
    · simp [B, D, h]
  unfold matrixForm
  rw [heq, sub_mulVec, dotProduct_sub]
  congr 1
  · simp only [mulVec, dotProduct, Fintype.sum_sigma, B]
    unfold blockSums
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    ring
  · unfold D
    unfold dotProduct
    simp only [Fintype.sum_sigma, mulVec_diagonal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro v _
    ring

private theorem cell_variance {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) :
    (∑ i, z i) ^ 2 / (n : ℝ) ≤ ∑ i, z i ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let m := (∑ i, z i) / (n : ℝ)
  have hs : 0 ≤ ∑ i, (z i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : (∑ i, (z i - m) ^ 2) =
      (∑ i, z i ^ 2) - (∑ i, z i) ^ 2 / (n : ℝ) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [m]
    field_simp
    ring
  linarith

private theorem diffs_cum (x : Fin 4 → ℝ) : differences (cumulative x) = x := by
  funext i
  fin_cases i <;> simp [cumulative, differences]

private theorem cells_pos {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (i : Fin 4) : 0 < ![a,b,c,d] i := by
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private theorem pencil_by_differences {a b c d : ℕ} (x : Fin 4 → ℝ) :
    signaturePencil a b c d x =
      x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 -
        ∑ i, blockWeight i * ((differences x i) ^ 2 / ((![a,b,c,d] i : ℕ) : ℝ)) := by
  simp [signaturePencil, pencil, differences, blockWeight, Fin.sum_univ_four, div_eq_mul_inv]
  ring

private theorem blockPencilLe {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (z : Vertex a b c d → ℝ) :
    matrixForm (distanceMatrix a b c d) z ≤ signaturePencil a b c d (cumulative (blockSums z)) := by
  rw [blockForm hd, telescopes, pencil_by_differences, diffs_cum]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (cell_variance (cells_pos ha hb hc hd i) (fun v => z ⟨i,v⟩))
    (by unfold blockWeight; split <;> norm_num)

private noncomputable def lift {a b c d : ℕ} (x : Fin 4 → ℝ) (p : Vertex a b c d) : ℝ :=
  differences x p.1 / ((![a,b,c,d] p.1 : ℕ) : ℝ)

private theorem lift_blockSums {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (x : Fin 4 → ℝ) : blockSums (lift (a:=a) (b:=b) (c:=c) (d:=d) x) =
        differences x := by
  ext i
  have hp : (0 : ℝ) < ((![a,b,c,d] i : ℕ) : ℝ) := by exact_mod_cast cells_pos ha hb hc hd i
  simp [blockSums, lift, nsmul_eq_mul, hp.ne', mul_div_cancel₀]

private theorem liftPencil {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (x : Fin 4 → ℝ) :
    matrixForm (distanceMatrix a b c d) (lift x) = signaturePencil a b c d x := by
  rw [blockForm hd, lift_blockSums ha hb hc hd, telescopes, cum_diffs, pencil_by_differences]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hp : (0 : ℝ) < ((![a,b,c,d] i : ℕ) : ℝ) := by exact_mod_cast cells_pos ha hb hc hd i
  simp [lift, nsmul_eq_mul]
  field_simp

private theorem planeTransport {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    PositivePlane (matrixForm (distanceMatrix a b c d)) ↔ PositivePlane (signaturePencil a b c d) := by
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨cumulative (blockSums x), cumulative (blockSums y), fun s t hst => ?_⟩
    have heq : cumulative (blockSums (fun v => s * x v + t * y v)) =
        fun i => s * cumulative (blockSums x) i + t * cumulative (blockSums y) i := by
      have hsum (i : Fin 4) : blockSums (fun v => s * x v + t * y v) i =
          s * blockSums x i + t * blockSums y i := by
        simp [blockSums, Finset.sum_add_distrib, Finset.mul_sum]
      funext i
      fin_cases i <;> simp [cumulative, hsum] <;> ring
    rw [← heq]
    exact (h s t hst).trans_le (blockPencilLe ha hb hc hd _)
  · rintro ⟨x,y,h⟩
    refine ⟨lift x, lift y, fun s t hst => ?_⟩
    have heq : lift (a:=a) (b:=b) (c:=c) (d:=d) (fun i => s * x i + t * y i) =
        fun v => s * lift x v + t * lift y v := by
      funext v
      generalize hi : v.1 = i
      fin_cases i <;> simp [lift, differences, hi, div_eq_mul_inv] <;> ring
    rw [← heq, liftPencil ha hb hc hd]
    exact h s t hst

/-- Schmidt and Tura's exact two-level criterion (Conjecture 8.3). -/
theorem two_positive_iff_listed (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) : TwoPositive a b c d ↔ Listed a b c d := by
  rw [TwoPositive, ← spectralPlane, planeTransport ha hb hc hd, classified a b c d ha hb hc hd]

end SchmidtTura
