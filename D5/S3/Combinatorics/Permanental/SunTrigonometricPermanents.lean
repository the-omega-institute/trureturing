/- GID: D5/S3/Combinatorics/Permanental/SunTrigonometricPermanents
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permanental/SunTrigonometricPermanents
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Sun’s odd composite sine and tangent permanent congruences. -/

module

public import D5.S3.Combinatorics.Permanental.SunTrigonometric.OddCyclicTrigColumns
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! The normalized sine and tangent permanents at odd composite order. -/

@[expose] public section

namespace D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents

open Finset Omega.OddCyclic

/-- Sun's normalized sine permanent from (1.19). -/
noncomputable def s (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n - 1) / 2) / Real.sqrt n *
    (Matrix.of fun j k : Fin ((n - 1) / 2) =>
      Real.sin (2 * Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / n)).permanent

/-- Sun's normalized tangent permanent from (1.22). -/
noncomputable def t (n : ℕ) : ℝ :=
  1 / Real.sqrt n *
    (Matrix.of fun j k : Fin ((n - 1) / 2) =>
      Real.tan (Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / n)).permanent

/-- The original composite divisibility statements. -/
def claim : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬Nat.Prime n →
    (∃ S : ℤ, s n = (S : ℝ) ∧ (n : ℤ) ∣ S) ∧
    (∃ T : ℤ, t n = (T : ℝ) ∧ (n : ℤ) ∣ T)

private theorem permanent_row_scaling {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (r : Fin m → ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ j k, A j k * (r j : ℂ) = (B j k : ℂ)) :
    (B.permanent : ℂ) = (∏ j, (r j : ℂ)) * A.permanent := by
  simp only [Matrix.permanent, Complex.ofReal_sum, Complex.ofReal_prod, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [← h, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun j => (r j : ℂ)), mul_comm]

private theorem product_indices (m : ℕ) : (∏ k : Fin m, (k.val + 1 : ℤ)) = (m.factorial : ℤ) := by
  exact_mod_cast (show (∏ k : Fin m, (k.val + 1 : ℕ)) = m.factorial by
    rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => k + 1), Finset.prod_range_add_one_eq_factorial])

private theorem s_matrix_at_size (n m : ℕ) (hm : (n - 1) / 2 = m) :
    s n = (2 : ℝ) ^ m / Real.sqrt n *
      (Matrix.of fun j k : Fin m =>
        Real.sin (2 * Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / n)).permanent := by
  subst m
  rfl

private theorem t_matrix_at_size (n m : ℕ) (hm : (n - 1) / 2 = m) :
    t n = 1 / Real.sqrt n *
      (Matrix.of fun j k : Fin m =>
        Real.tan (Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / n)).permanent := by
  subst m
  rfl

private theorem compare_sine (m : ℕ) :
    ∃ S : ℤ, s (m + m + 1) = (S : ℝ) ∧
      ((m + m + 1 : ℕ) : ℤ) ∣ S - (m.factorial : ℤ) ^ 2 := by
  let f (k : Fin m) := sineColumn (n := m + m + 1) (k.val + 1)
  obtain ⟨S, hS, hd⟩ := permanent_evaluate_positive m f (fun k => invert_sineColumn (k.val + 1))
  have hau : (∏ k : Fin m, augmentation (f k)) = (m.factorial : ℤ) := by
    simpa [f, augmentation_sineColumn] using product_indices m
  rw [hau, ← sq] at hd
  refine ⟨S, ?_, hd⟩
  have hm : (m + m + 1 - 1) / 2 = m := by omega
  have hr := permanent_row_scaling (Matrix.of fun j k => evaluate (positive m j) (f k))
    (fun j => Real.sin (2 * angle m j))
    (Matrix.of fun j k => Real.sin (2 * angle m j * (k.val + 1 : ℝ))) (by
      intro j k
      simpa [f] using evaluate_sineColumn_mul m j (k.val + 1))
  rw [hS, ← Complex.ofReal_prod, prod_sine] at hr
  have hr' := Complex.ofReal_injective (by exact_mod_cast hr :
    ((Matrix.of fun j k : Fin m =>
      Real.sin (2 * angle m j * (k.val + 1 : ℝ))).permanent : ℂ) =
        (((Real.sqrt (m + m + 1 : ℕ) / (2 : ℝ) ^ m) * (S : ℝ) : ℝ) : ℂ))
  rw [s_matrix_at_size _ _ hm]
  have hangle (j k : Fin m) :
      2 * Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (m + m + 1 : ℕ) =
        2 * angle m j * (k.val + 1 : ℝ) := by unfold angle; ring
  have hmat : (Matrix.of fun j k : Fin m =>
      Real.sin (2 * Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (m + m + 1 : ℕ))) =
        (Matrix.of fun j k : Fin m => Real.sin (2 * angle m j * (k.val + 1 : ℝ))) := by
    ext j k
    exact congrArg Real.sin (hangle j k)
  rw [hmat, hr']
  field_simp

private theorem compare_tangent (m : ℕ) :
    ∃ T : ℤ, t (m + m + 1) = (T : ℝ) ∧
      ((m + m + 1 : ℕ) : ℤ) ∣ T - (m.factorial : ℤ) ^ 2 := by
  let f (k : Fin m) := tangentColumn m (k.val + 1)
  obtain ⟨T, hT, hd⟩ := permanent_evaluate_positive m f (fun k => invert_tangentColumn m (k.val + 1))
  have hau : (∏ k : Fin m, augmentation (f k)) = (m.factorial : ℤ) := by
    simpa [f, augmentation_tangentColumn] using product_indices m
  rw [hau, ← sq] at hd
  refine ⟨T, ?_, hd⟩
  have hm : (m + m + 1 - 1) / 2 = m := by omega
  have hr := permanent_row_scaling (Matrix.of fun j k => evaluate (positive m j) (f k))
    (fun j => Real.tan (angle m j))
    (Matrix.of fun j k => Real.tan (angle m j * (k.val + 1 : ℝ))) (by
      intro j k
      simpa [f] using evaluate_tangentColumn_mul m j (k.val + 1))
  rw [hT, ← Complex.ofReal_prod, prod_tangent] at hr
  have hr' := Complex.ofReal_injective (by exact_mod_cast hr :
    ((Matrix.of fun j k : Fin m =>
      Real.tan (angle m j * (k.val + 1 : ℝ))).permanent : ℂ) =
        ((Real.sqrt (m + m + 1 : ℕ) * (T : ℝ) : ℝ) : ℂ))
  rw [t_matrix_at_size _ _ hm]
  have hangle (j k : Fin m) :
      Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (m + m + 1 : ℕ) =
        angle m j * (k.val + 1 : ℝ) := by unfold angle; ring
  have hmat : (Matrix.of fun j k : Fin m =>
      Real.tan (Real.pi * (j.val + 1 : ℝ) * (k.val + 1 : ℝ) / (m + m + 1 : ℕ))) =
        (Matrix.of fun j k : Fin m => Real.tan (angle m j * (k.val + 1 : ℝ))) := by
    ext j k
    exact congrArg Real.tan (hangle j k)
  rw [hmat, hr']
  field_simp

/-- For every odd order greater than one, both normalized permanents are
integers congruent to the square of the half-order factorial. -/
theorem factorialSquare (n : ℕ) (_hn : 1 < n) (ho : Odd n) :
    ∃ S T : ℤ, s n = (S : ℝ) ∧ t n = (T : ℝ) ∧
      (n : ℤ) ∣ S - (((n - 1) / 2).factorial : ℤ)^2 ∧
      (n : ℤ) ∣ T - (((n - 1) / 2).factorial : ℤ)^2 := by
  obtain ⟨m, rfl⟩ := ho
  rw [two_mul]
  have hm : (m + m + 1 - 1) / 2 = m := by omega
  obtain ⟨S, hs, hdS⟩ := compare_sine m
  obtain ⟨T, ht, hdT⟩ := compare_tangent m
  exact ⟨S, T, hs, ht, by simpa only [hm] using hdS, by simpa only [hm] using hdT⟩

private theorem dvd_factorial_square {n : ℕ} (hn : 1 < n) (ho : Odd n) (hp : ¬Nat.Prime n) :
    n ∣ ((n - 1) / 2).factorial ^ 2 := by
  obtain ⟨a, had, ha, han⟩ := Nat.exists_dvd_of_not_prime2 hn hp
  obtain ⟨b, hab⟩ := had
  have hb : 2 ≤ b := by
    by_contra! hsmall
    interval_cases b <;> simp_all
  have ⟨hoa, hob⟩ := Nat.odd_mul.mp (hab ▸ ho)
  have bound (x y : ℕ) (hx : 0 < x) (hy : 3 ≤ y) : x ≤ (x * y - 1) / 2 := by
    have h := Nat.mul_le_mul_left x hy
    omega
  have ha' : 3 ≤ a := by obtain ⟨a', ha'⟩ := hoa; omega
  have hb' : 3 ≤ b := by obtain ⟨b', hb'⟩ := hob; omega
  have hda : a ∣ ((n - 1) / 2).factorial :=
    Nat.dvd_factorial (by omega) (hab ▸ bound a b (by omega) hb')
  have hdb : b ∣ ((n - 1) / 2).factorial :=
    Nat.dvd_factorial (by omega) (by rw [hab, Nat.mul_comm]; exact bound b a (by omega) ha')
  simp only [hab, pow_two] at hda hdb ⊢
  exact Nat.mul_dvd_mul hda hdb

theorem result : claim := by
  intro n hn ho hnp
  obtain ⟨S, T, hs, ht, hsmod, htmod⟩ := factorialSquare n hn ho
  have hd : (n : ℤ) ∣ (((n - 1) / 2).factorial : ℤ) ^ 2 := by
    exact_mod_cast dvd_factorial_square hn ho hnp
  exact ⟨⟨S, hs, (dvd_sub_left hd).mp hsmod⟩, ⟨T, ht, (dvd_sub_left hd).mp htmod⟩⟩

end D5.S3.Combinatorics.Permanental.SunTrigonometricPermanents
