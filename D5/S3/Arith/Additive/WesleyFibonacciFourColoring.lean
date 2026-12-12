/- GID: D5/S3/Arith/Additive/WesleyFibonacciFourColoring
   generality: I
   mirror-B: D5/B/S3/Arith/Additive/WesleyFibonacciFourColoring
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: One four-coloring avoids monochromatic three-term Fibonacci diffsequences. -/

import D5.S3.Arith.Additive.FibonacciSuperAccessibility
import D5.S1.Recurrence.LucasEvenDescent
import D5.S1.Words.ReturnWords.GoldenArcFirstReturnCore
import D5.S3.Arith.FibonacciRank

/-!
# Four-color avoidance of three-term Fibonacci diffsequences

One natural-valued coloring uses only colors 1 through 4 and avoids monochromatic
three-term Fibonacci diffsequences. Restricting it to each positive initial
interval gives the first clause of William J. Wesley, arXiv:2211.05167v1,
Conjecture 11, and INTEGERS 25 (2025), A29, §4.3, Conjecture 1.
-/

namespace D5.S3.Arith.Additive.WesleyFibonacciFourColoring
open D5.S3.Arith.Additive.FibonacciSuperAccessibility
open D5.S1.Recurrence.LucasEvenDescent
open D5.S1.Words.GoldenArcFirstReturnInternal
noncomputable section

private theorem u_zero : (lucasU (4 : ℤ) (-1) (0 : ℤ)).toNat = 0 := by
  rw [(lucas_recurrence (4 : ℤ) (-1)).1]
  rfl

private theorem u_one : (lucasU (4 : ℤ) (-1) (1 : ℤ)).toNat = 1 := by
  rw [(lucas_recurrence (4 : ℤ) (-1)).2.1]
  rfl

private theorem u_int_rec (n : ℕ) :
    lucasU (4 : ℤ) (-1) (↑n + 2) =
      4 * lucasU (4 : ℤ) (-1) (↑n + 1) + lucasU (4 : ℤ) (-1) ↑n := by
  simpa using (lucas_recurrence (4 : ℤ) (-1)).2.2 (n : ℤ)

private theorem u_nonneg (n : ℕ) : 0 ≤ lucasU (4 : ℤ) (-1) (n : ℤ) := by
  simp only [lucasU, zpow_natCast, Units.val_pow_eq_pow_val]
  apply Matrix.pow_apply_nonneg
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [companion]

private theorem u_rec (n : ℕ) :
    (lucasU (4 : ℤ) (-1) (↑(n + 2))).toNat =
      4 * (lucasU (4 : ℤ) (-1) (↑(n + 1))).toNat +
        (lucasU (4 : ℤ) (-1) (↑n)).toNat := by
  have hp : 0 ≤ lucasU (4 : ℤ) (-1) (↑n + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using u_nonneg (n + 1)
  have he := congrArg Int.toNat (u_int_rec n)
  rw [Int.toNat_add (mul_nonneg (by norm_num) hp) (u_nonneg n), Int.toNat_mul (by norm_num) hp] at he
  simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, show (4 : ℤ).toNat = 4 from rfl] using he

private def h : ℕ → ℕ :=
  (⟨2, ![1, 4]⟩ : LinearRecurrence ℕ).mkSol ![2, 1]

private theorem h_zero : h 0 = 2 := by
  exact ((⟨2, ![1, 4]⟩ : LinearRecurrence ℕ).mkSol_eq_init ![2, 1] (0 : Fin 2))

private theorem h_one : h 1 = 1 := by
  exact ((⟨2, ![1, 4]⟩ : LinearRecurrence ℕ).mkSol_eq_init ![2, 1] (1 : Fin 2))

private theorem h_rec (n : ℕ) : h (n + 2) = 4 * h (n + 1) + h n := by
  simpa [h, Fin.sum_univ_two, add_comm] using
    (LinearRecurrence.is_sol_mkSol (⟨2, ![1, 4]⟩ : LinearRecurrence ℕ) ![2, 1] n)

private def lam : ℝ := 2 - Real.sqrt 5
private def alpha : ℝ := 1 / 4 - lam / 2

private lemma lam_sq : lam ^ 2 = 4 * lam + 1 := by
  dsimp [lam]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith

private lemma lam_bounds : -(1 / 4 : ℝ) < lam ∧ lam < 0 := by
  have hu : Real.sqrt 5 < (9 / 4 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hl : (2 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  dsimp [lam]
  constructor <;> linarith

private lemma uh_identity (n : ℕ) :
    4 * alpha * ((lucasU (4 : ℤ) (-1) (↑n)).toNat : ℝ) + 2 * lam ^ n = h n := by
  let E : LinearRecurrence ℝ := ⟨2, ![1, 4]⟩
  let g : ℕ → ℝ := fun k =>
    4 * alpha * ((lucasU (4 : ℤ) (-1) (↑k)).toNat : ℝ) + 2 * lam ^ k
  have hrecEq (k : ℕ) : g (k + 2) = 4 * g (k + 1) + g k := by
    dsimp [g]
    have hur := u_rec k
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hur
    rw [hur]
    push_cast
    simp only [pow_add, pow_one, lam_sq]
    ring
  have hg : E.IsSolution g := by
    intro k
    simpa [E, Fin.sum_univ_two, add_comm] using hrecEq k
  have hh : E.IsSolution (fun k => (h k : ℝ)) := by
    intro k
    have hc := congrArg (fun v : ℕ => (v : ℝ)) (h_rec k)
    simpa [E, Fin.sum_univ_two, add_comm] using hc
  have gi : ∀ i : Fin 2, g i = ![2, 1] i := by
    intro i
    fin_cases i
    · norm_num [g, u_zero]
    · norm_num [g, u_one, alpha]
      ring
  have hi : ∀ i : Fin 2, (h i : ℝ) = ![2, 1] i := by
    intro i
    fin_cases i <;> norm_num [h_zero, h_one]
  exact (E.eq_mk_of_is_sol_of_eq_init hg gi n).trans
    (E.eq_mk_of_is_sol_of_eq_init hh hi n).symm

private lemma h_residue (n : ℕ) : h n % 4 = if n % 2 = 0 then 2 else 1 := by
  let E : LinearRecurrence ℕ := ⟨2, ![1, 0]⟩
  let f : ℕ → ℕ := fun k => h k % 4
  let g : ℕ → ℕ := fun k => if k % 2 = 0 then 2 else 1
  have hf : E.IsSolution f := by
    intro k
    have hr : h (k + 2) % 4 = h k % 4 := by rw [h_rec]; omega
    simpa [E, f, Fin.sum_univ_two] using hr
  have hg : E.IsSolution g := by
    intro k
    have hp : (k + 2) % 2 = k % 2 := by omega
    simp [E, g, Fin.sum_univ_two, hp]
  have fi : ∀ i : Fin 2, f i = ![2, 1] i := by
    intro i
    fin_cases i <;> norm_num [f, h_zero, h_one]
  have gi : ∀ i : Fin 2, g i = ![2, 1] i := by
    intro i
    fin_cases i <;> norm_num [g]
  exact (E.eq_mk_of_is_sol_of_eq_init hf fi n).trans
    (E.eq_mk_of_is_sol_of_eq_init hg gi n).symm

private lemma fib_six_step (n : ℕ) :
    Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  simp only [show n + 6 = (n + 4) + 2 by omega,
    show n + 5 = (n + 3) + 2 by omega,
    show n + 4 = (n + 2) + 2 by omega,
    show n + 3 = (n + 1) + 2 by omega,
    Nat.fib_add_two]
  ring

private lemma fib_tripled (n : ℕ) : Nat.fib (3 * n) = 2 * (lucasU (4 : ℤ) (-1) (↑n)).toNat := by
  let E : LinearRecurrence ℕ := ⟨2, ![1, 4]⟩
  let f : ℕ → ℕ := fun k => Nat.fib (3 * k)
  let g : ℕ → ℕ := fun k => 2 * (lucasU (4 : ℤ) (-1) (↑k)).toNat
  have hf : E.IsSolution f := by
    intro k
    simpa [E, f, Fin.sum_univ_two, Nat.mul_add, add_comm] using fib_six_step (3 * k)
  have hg : E.IsSolution g := by
    intro k
    have hc := congrArg (fun v : ℕ => 2 * v) (u_rec k)
    simpa [E, g, Fin.sum_univ_two, Nat.mul_add, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm, add_comm] using hc
  have fi : ∀ i : Fin 2, f i = ![0, 2] i := by
    intro i
    fin_cases i <;> norm_num [f]
  have gi : ∀ i : Fin 2, g i = ![0, 2] i := by
    intro i
    fin_cases i <;> norm_num [g, u_zero, u_one]
  exact (E.eq_mk_of_is_sol_of_eq_init hf fi n).trans
    (E.eq_mk_of_is_sol_of_eq_init hg gi n).symm

private lemma lam_pow_small (n : ℕ) (hn : 1 ≤ n) : |lam ^ n| < (1 / 4 : ℝ) := by
  have hab : |lam| < (1 / 4 : ℝ) := by
    rw [abs_of_neg lam_bounds.2]
    linarith [lam_bounds.1]
  have hp : |lam| ^ n ≤ |lam| := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one (a := |lam|) (abs_nonneg lam) (by linarith [hab])
        (m := 1) (n := n) hn)
  have hp' : |lam ^ n| ≤ |lam| := by simpa [abs_pow] using hp
  exact hp'.trans_lt hab

private lemma phase_odd (n : ℕ) (hn : 1 ≤ n) (ho : n % 2 = 1) :
    Int.fract (alpha * ((lucasU (4 : ℤ) (-1) (↑n)).toNat : ℝ)) = 1 / 4 - lam ^ n / 2 := by
  have hr := h_residue n
  rw [ho] at hr
  norm_num at hr
  have hd := Nat.mod_add_div (h n) 4
  have hdc : (h n : ℝ) = 4 * ((h n / 4 : ℕ) : ℝ) + 1 := by
    have hdc' := congrArg (fun z : ℕ => (z : ℝ)) hd
    have hrc : ((h n % 4 : ℕ) : ℝ) = 1 := by exact_mod_cast hr
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hdc'
    rw [hrc] at hdc'
    nlinarith [hr]
  have hi := uh_identity n
  have habs := lam_pow_small n hn
  have hneg : lam ^ n < 0 := by
    apply (Nat.odd_iff.mpr ho).pow_neg
    exact lam_bounds.2
  apply Int.fract_eq_iff.mpr
  let q : ℤ := ((h n / 4 : ℕ) : ℤ)
  have hqreal : (q : ℝ) = ((h n / 4 : ℕ) : ℝ) := by
    change (((h n / 4 : ℕ) : ℤ) : ℝ) = ((h n / 4 : ℕ) : ℝ)
    simp only [Int.cast_natCast]
  refine ⟨?_, ?_, q, ?_⟩
  · have hl := (abs_lt.mp habs).1
    norm_num
    linarith
  · have hu := (abs_lt.mp habs).2
    norm_num
    linarith [(abs_lt.mp habs).1]
  · change alpha * ((lucasU (4 : ℤ) (-1) (↑n)).toNat : ℝ) - (1 / 4 - lam ^ n / 2) = (q : ℝ)
    nlinarith [hi, hdc, hqreal]

private lemma phase_even (n : ℕ) (hn : 1 ≤ n) (he : n % 2 = 0) :
    Int.fract (alpha * ((lucasU (4 : ℤ) (-1) (↑n)).toNat : ℝ)) = 1 / 2 - lam ^ n / 2 := by
  have hr := h_residue n
  rw [he] at hr
  norm_num at hr
  have hd := Nat.mod_add_div (h n) 4
  have hdc : (h n : ℝ) = 4 * ((h n / 4 : ℕ) : ℝ) + 2 := by
    have hdc' := congrArg (fun z : ℕ => (z : ℝ)) hd
    have hrc : ((h n % 4 : ℕ) : ℝ) = 2 := by exact_mod_cast hr
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hdc'
    rw [hrc] at hdc'
    nlinarith [hr]
  have hi := uh_identity n
  have habs := lam_pow_small n hn
  have hpos : 0 < lam ^ n := by
    apply (Nat.even_iff.mpr he).pow_pos
    exact ne_of_lt lam_bounds.2
  apply Int.fract_eq_iff.mpr
  let q : ℤ := ((h n / 4 : ℕ) : ℤ)
  have hqreal : (q : ℝ) = ((h n / 4 : ℕ) : ℝ) := by
    change (((h n / 4 : ℕ) : ℤ) : ℝ) = ((h n / 4 : ℕ) : ℝ)
    simp only [Int.cast_natCast]
  refine ⟨?_, ?_, q, ?_⟩
  · norm_num
    linarith [(abs_lt.mp habs).2]
  · norm_num
    linarith [hpos]
  · change alpha * ((lucasU (4 : ℤ) (-1) (↑n)).toNat : ℝ) - (1 / 2 - lam ^ n / 2) = (q : ℝ)
    nlinarith [hi, hdc, hqreal]

private lemma phase_u (n : ℕ) (hn : 1 ≤ n) :
    1 / 4 < forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n)).toNat) ∧ forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n)).toNat) < 1 / 2 := by
  simp only [forwardDisplacement, mul_comm]
  by_cases he : n % 2 = 0
  · rw [phase_even n hn he]
    have hp := lam_pow_small n hn
    have hp' := (abs_lt.mp hp).2
    have hpos : 0 < lam ^ n := by
      apply (Nat.even_iff.mpr he).pow_pos
      exact ne_of_lt lam_bounds.2
    constructor <;> norm_num <;> linarith
  · have ho : n % 2 = 1 := by omega
    rw [phase_odd n hn ho]
    have hp := lam_pow_small n hn
    have hp' := (abs_lt.mp hp).1
    have hneg : lam ^ n < 0 := by
      apply (Nat.odd_iff.mpr ho).pow_neg
      exact lam_bounds.2
    constructor <;> norm_num <;> linarith

private lemma fract_add_wrap_lt_half (a b : ℝ) (hs : 1 ≤ Int.fract a + Int.fract b)
    (hb : Int.fract b < 1 / 2) :
    Int.fract (a + b) < 1 / 2 := by
  rw [← Int.fract_fract_add_fract]
  have hlt : Int.fract a + Int.fract b < 2 := by
    linarith [Int.fract_lt_one a, Int.fract_lt_one b]
  have hlt' : Int.fract a + Int.fract b < 1 + 1 := by linarith
  have heq : Int.fract (Int.fract a + Int.fract b) =
      Int.fract a + Int.fract b - 1 := by
    apply Int.fract_eq_iff.mpr
    refine ⟨sub_nonneg.mpr hs, sub_lt_iff_lt_add.mpr hlt', 1, ?_⟩
    ring
  rw [heq]
  linarith [Int.fract_lt_one a]

private lemma phase_translate_no_wrap (x n : ℕ)
    (hs : forwardDisplacement alpha x + forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n)).toNat) < 1) :
    forwardDisplacement alpha (x + (lucasU (4 : ℤ) (-1) (↑n)).toNat) = forwardDisplacement alpha x + forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n)).toNat) := by
  have ho := fract_add_displacement_of_no_wrap (alpha := alpha)
    (x := forwardDisplacement alpha x) (lucasU (4 : ℤ) (-1) (↑n)).toNat
    (Int.fract_nonneg _) hs
  simpa only [forwardDisplacement, Nat.cast_add, add_mul, Int.fract_fract_add] using ho

private lemma phase_translate_wrap_lt_half (x n : ℕ) (hs : 1 ≤ forwardDisplacement alpha x + forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n)).toNat))
    (hp : forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n)).toNat) < 1 / 2) : forwardDisplacement alpha (x + (lucasU (4 : ℤ) (-1) (↑n)).toNat) < 1 / 2 := by
  simp only [forwardDisplacement, mul_comm] at *
  have heq : alpha * ((x + (lucasU (4 : ℤ) (-1) (↑n)).toNat : ℕ) : ℝ) = alpha * (x : ℝ) + alpha * ((lucasU (4 : ℤ) (-1) (↑n)).toNat : ℝ) := by
    push_cast
    ring
  rw [heq]
  apply fract_add_wrap_lt_half
  · simpa [forwardDisplacement, mul_comm] using hs
  · simpa [forwardDisplacement, mul_comm] using hp

private def chi (m : ℕ) : ℕ := if forwardDisplacement alpha m < 1 / 2 then 0 else 1

private lemma chi_range (m : ℕ) : chi m = 0 ∨ chi m = 1 := by
  unfold chi
  split <;> omega

private lemma chi_eq_zero_iff (m : ℕ) : chi m = 0 ↔ forwardDisplacement alpha m < 1 / 2 := by
  simp [chi]

private lemma chi_eq_one_iff (m : ℕ) : chi m = 1 ↔ ¬ forwardDisplacement alpha m < 1 / 2 := by
  simp [chi]

private lemma no_three_u (x0 x1 x2 : ℕ) (hx01 : x0 < x1) (hx12 : x1 < x2)
    (hd0 : ∃ n : ℕ, 1 ≤ n ∧ x1 - x0 = (lucasU (4 : ℤ) (-1) (↑n)).toNat)
    (hd1 : ∃ n : ℕ, 1 ≤ n ∧ x2 - x1 = (lucasU (4 : ℤ) (-1) (↑n)).toNat) :
    ¬ (chi x0 = chi x1 ∧ chi x1 = chi x2) := by
  rintro ⟨hc01, hc12⟩
  obtain ⟨n0, hn0, hd0⟩ := hd0
  obtain ⟨n1, hn1, hd1⟩ := hd1
  have hp0 := phase_u n0 hn0
  have hp1 := phase_u n1 hn1
  by_cases hc : chi x0 = 0
  · have hc1 : chi x1 = 0 := hc01 ▸ hc
    have hc2 : chi x2 = 0 := hc12 ▸ hc1
    have h0lt := (chi_eq_zero_iff x0).mp hc
    have h1lt := (chi_eq_zero_iff x1).mp hc1
    have h2lt := (chi_eq_zero_iff x2).mp hc2
    have hs0 : forwardDisplacement alpha x0 + forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n0)).toNat) < 1 := by linarith [hp0.2]
    have hs1 : forwardDisplacement alpha x1 + forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n1)).toNat) < 1 := by linarith [hp1.2]
    have heq0 : forwardDisplacement alpha x1 = forwardDisplacement alpha x0 + forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n0)).toNat) := by
      have hx : x1 = x0 + (lucasU (4 : ℤ) (-1) (↑n0)).toNat := by omega
      rw [hx]
      exact phase_translate_no_wrap x0 n0 hs0
    have heq1 : forwardDisplacement alpha x2 = forwardDisplacement alpha x1 + forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n1)).toNat) := by
      have hx : x2 = x1 + (lucasU (4 : ℤ) (-1) (↑n1)).toNat := by omega
      rw [hx]
      exact phase_translate_no_wrap x1 n1 hs1
    rw [heq1, heq0] at h2lt
    norm_num at h2lt hp0 hp1
    have hx0non : 0 ≤ forwardDisplacement alpha x0 := by
      exact Int.fract_nonneg _
    have hpsum : 1 / 2 < forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n0)).toNat) + forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n1)).toNat) := by
      linarith [hp0.1, hp1.1]
    linarith [h2lt, hpsum, hx0non]
  · have hc0 : chi x0 = 1 := by
      rcases chi_range x0 with h | h <;> omega
    have hc1 : chi x1 = 1 := hc01 ▸ hc0
    have hc2 : chi x2 = 1 := hc12 ▸ hc1
    have h0ge : 1 / 2 ≤ forwardDisplacement alpha x0 := by
      exact le_of_not_gt ((chi_eq_one_iff x0).mp hc0)
    have h1ge : 1 / 2 ≤ forwardDisplacement alpha x1 := by
      exact le_of_not_gt ((chi_eq_one_iff x1).mp hc1)
    have h2ge : 1 / 2 ≤ forwardDisplacement alpha x2 := by
      exact le_of_not_gt ((chi_eq_one_iff x2).mp hc2)
    have hs0 : forwardDisplacement alpha x0 + forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n0)).toNat) < 1 := by
      by_contra hn
      have hw := phase_translate_wrap_lt_half x0 n0 (le_of_not_gt hn) hp0.2
      have hx : x1 = x0 + (lucasU (4 : ℤ) (-1) (↑n0)).toNat := by omega
      have hw' : forwardDisplacement alpha x1 < 1 / 2 := by simpa [hx] using hw
      linarith [h1ge]
    have hs1 : forwardDisplacement alpha x1 + forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n1)).toNat) < 1 := by
      by_contra hn
      have hw := phase_translate_wrap_lt_half x1 n1 (le_of_not_gt hn) hp1.2
      have hx : x2 = x1 + (lucasU (4 : ℤ) (-1) (↑n1)).toNat := by omega
      have hw' : forwardDisplacement alpha x2 < 1 / 2 := by simpa [hx] using hw
      linarith [h2ge]
    have heq0 : forwardDisplacement alpha x1 = forwardDisplacement alpha x0 + forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n0)).toNat) := by
      have hx : x1 = x0 + (lucasU (4 : ℤ) (-1) (↑n0)).toNat := by omega
      rw [hx]
      exact phase_translate_no_wrap x0 n0 hs0
    have heq1 : forwardDisplacement alpha x2 = forwardDisplacement alpha x1 + forwardDisplacement alpha ((lucasU (4 : ℤ) (-1) (↑n1)).toNat) := by
      have hx : x2 = x1 + (lucasU (4 : ℤ) (-1) (↑n1)).toNat := by omega
      rw [hx]
      exact phase_translate_no_wrap x1 n1 hs1
    rw [heq1, heq0] at h2ge
    have hlt2 := Int.fract_lt_one ((x2 : ℝ) * alpha)
    change forwardDisplacement alpha x2 < 1 at hlt2
    norm_num at h2ge hlt2 hp0 hp1
    linarith [hp0.1, hp1.1]

private lemma fib_even_iff (n : ℕ) : Even (Nat.fib n) ↔ n % 3 = 0 := by
  rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero.symm]
  apply D5.S3.Arith.FibonacciRank.fibonacci_entry_point
    (by decide : 0 < 3) (by decide : 2 ∣ Nat.fib 3)
  intro j hj hjfib
  by_contra hn
  have hsmall : j = 1 ∨ j = 2 := by omega
  rcases hsmall with rfl | rfl <;> norm_num at hjfib

private lemma fib_even_repr {d : ℕ} (hd : d ∈ fibSet) (he : Even d) :
    ∃ n : ℕ, 1 ≤ n ∧ d = 2 * (lucasU (4 : ℤ) (-1) (↑n)).toNat := by
  rcases hd with ⟨k, hk, rfl⟩
  have hkm : k % 3 = 0 := (fib_even_iff k).mp he
  refine ⟨k / 3, ?_, ?_⟩
  · omega
  · have hkeq : k = 3 * (k / 3) := by omega
    calc
      Nat.fib k = Nat.fib (3 * (k / 3)) := by simpa using congrArg Nat.fib hkeq
      _ = 2 * (lucasU (4 : ℤ) (-1) (↑(k / 3))).toNat := fib_tripled (k / 3)

private def fourColor (n : ℕ) : ℕ := 1 + 2 * (n % 2) + chi (n / 2 + 1)

private lemma fourColor_range (n : ℕ) : 1 ≤ fourColor n ∧ fourColor n ≤ 4 := by
  have hm := Nat.mod_lt n (by omega : 0 < 2)
  rcases chi_range (n / 2 + 1) with h | h <;> simp [fourColor, h] <;> omega

private lemma fourColor_eq_parts {x y : ℕ} (h : fourColor x = fourColor y) :
    x % 2 = y % 2 ∧ chi (x / 2 + 1) = chi (y / 2 + 1) := by
  have hx := Nat.mod_lt x (by omega : 0 < 2)
  have hy := Nat.mod_lt y (by omega : 0 < 2)
  rcases chi_range (x / 2 + 1) with hcx | hcx <;>
    rcases chi_range (y / 2 + 1) with hcy | hcy <;>
      dsimp [fourColor] at h ⊢ <;> omega

/-- A single coloring of the naturals avoids three-term Fibonacci diffsequences. -/
theorem result :
    ∃ c : ℕ → ℕ, (∀ n : ℕ, 1 ≤ c n ∧ c n ≤ 4) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ¬ HasDiffSeq fibSet {n : ℕ | c n = j} 3 := by
  refine ⟨fourColor, fourColor_range, ?_⟩
  intro j _ _ hds
  rcases hds with ⟨x, _, hstep, hmem⟩
  have hs0 := hstep 0 (by omega)
  have hs1 := hstep 1 (by omega)
  norm_num at hs0 hs1
  let x0 := x 0
  let x1 := x 1
  let x2 := x 2
  have h01 : x0 < x1 ∧ x1 - x0 ∈ fibSet := by simpa [x0, x1] using hs0
  have h12 : x1 < x2 ∧ x2 - x1 ∈ fibSet := by simpa [x1, x2] using hs1
  have hc0 : fourColor x0 = j := by simpa [x0] using hmem 0 (by omega)
  have hc1 : fourColor x1 = j := by simpa [x1] using hmem 1 (by omega)
  have hc2 : fourColor x2 = j := by simpa [x2] using hmem 2 (by omega)
  have hp01 := fourColor_eq_parts (hc0.trans hc1.symm)
  have hp12 := fourColor_eq_parts (hc1.trans hc2.symm)
  have he0 : Even (x1 - x0) := by
    refine ⟨(x1 - x0) / 2, ?_⟩
    omega
  have he1 : Even (x2 - x1) := by
    refine ⟨(x2 - x1) / 2, ?_⟩
    omega
  obtain ⟨n0, hn0, hdu0⟩ := fib_even_repr h01.2 he0
  obtain ⟨n1, hn1, hdu1⟩ := fib_even_repr h12.2 he1
  let y0 := x0 / 2 + 1
  let y1 := x1 / 2 + 1
  let y2 := x2 / 2 + 1
  have hy01 : y0 < y1 := by dsimp [y0, y1]; omega
  have hy12 : y1 < y2 := by dsimp [y1, y2]; omega
  have hydu0 : y1 - y0 = (lucasU (4 : ℤ) (-1) (↑n0)).toNat := by dsimp [y0, y1]; omega
  have hydu1 : y2 - y1 = (lucasU (4 : ℤ) (-1) (↑n1)).toNat := by dsimp [y1, y2]; omega
  apply no_three_u y0 y1 y2 hy01 hy12
  · exact ⟨n0, hn0, hydu0⟩
  · exact ⟨n1, hn1, hydu1⟩
  · exact ⟨hp01.2, hp12.2⟩

end
end D5.S3.Arith.Additive.WesleyFibonacciFourColoring
