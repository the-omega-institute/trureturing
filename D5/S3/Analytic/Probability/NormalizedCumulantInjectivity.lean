/- GID: D5/S3/Analytic/Probability/NormalizedCumulantInjectivity
   generality: G
   mirror-B: D5/B/S3/Analytic/Probability/NormalizedCumulantInjectivity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Global real injectivity classification of four normalized cumulant polynomials. -/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue

/-! # Four normalized cumulant polynomials

The variance-difference coordinate is an arbitrary real number. The parameter also
ranges over all reals: outside the mixture-weight domain these formulas define
their polynomial extension, including at the two parameters whose square is one.
The finite-sum mixture equations and statistical rate conclusions are separate
from the polynomial identification statement here.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace D5.S3.Analytic.Probability.NormalizedCumulantInjectivity

/-- The normalized third cumulant polynomial. -/
def C3 (a d delta : ℝ) : ℝ := a * d ^ 3 + 3 * d * delta

/-- The normalized fourth cumulant polynomial. -/
def C4 (a d delta : ℝ) : ℝ :=
  (3 * a ^ 2 - 1) * d ^ 4 / 2 + 6 * a * d ^ 2 * delta + 3 * delta ^ 2

/-- The normalized fifth cumulant polynomial. -/
def C5 (a d delta : ℝ) : ℝ :=
  a * (3 * a ^ 2 - 2) * d ^ 5 + 5 * (3 * a ^ 2 - 1) * d ^ 3 * delta
    + 15 * a * d * delta ^ 2

/-- The normalized sixth cumulant polynomial. -/
def C6 (a d delta : ℝ) : ℝ :=
  (2 - 15 * a ^ 2 + 15 * (a ^ 2) ^ 2) * d ^ 6 / 2
    + 15 * a * (3 * a ^ 2 - 2) * d ^ 4 * delta
    + (45 / 2 : ℝ) * (3 * a ^ 2 - 1) * d ^ 2 * delta ^ 2 + 15 * a * delta ^ 3

/-- The complete four-coordinate polynomial observation of a real pair. -/
def Phi (a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (C3 a x.1 x.2, C4 a x.1 x.2, C5 a x.1 x.2, C6 a x.1 x.2)

private def R (A u : ℝ) := (1 + 3 * A) * u + 1 - A
private def D (A u : ℝ) := (1 - u) * (A - u)
private def T (A u : ℝ) := -15 * u ^ 2 + 15 * (1 + A) * u + 8 - 7 * A
private def J (A u : ℝ) := 3 * u ^ 2 - 3 * (2 + A) * u + 2 * A
private def K (A u : ℝ) :=
  9 * (1 + 5 * A) * u ^ 3 + 15 * (2 - 3 * A - 3 * A ^ 2) * u ^ 2
    + (9 - 35 * A) * u - 5 * A * (1 - A)
private def E (a u z : ℝ) :=
  3 * u * z ^ 2 + 2 * a * (3 * u - 1) * z + R (a ^ 2) u
private def P5 (a u z : ℝ) :=
  a * (5 * (1 - 3 * a ^ 2) * u ^ 2 - 10 * (1 - a ^ 2) * u - (1 + a ^ 2) / 3)
    + 10 * (3 * a ^ 2 - 1) * u * (1 - u) * z + 15 * a * u * (1 - u) * z ^ 2
private def P6 (a u z : ℝ) :=
  6 * (1 + 5 * a ^ 2) * u ^ 2 + 20 * (1 - a ^ 2) * u + 6 - 10 * a ^ 2
    + 5 * a * (3 * u + 1) * (3 * (1 + a ^ 2) * u + a ^ 2 - 3) * z
    + 15 * a * u * (3 * u + 1) * z ^ 2 * (z + 2 * a)
private def S (A u : ℝ) :=
  A * u * T A u ^ 2 + 10 * A * (3 * u - 1) * T A u * D A u
    + 75 * R A u * D A u ^ 2
private def Q (A u : ℝ) :=
  3 * D A u * K A u + A * (3 * u + 1) * J A u * T A u
private def W (A u : ℝ) :=
  105 * u ^ 4 + 120 * (1 + A) * u ^ 3 - 15 * (13 + 16 * A + 13 * A ^ 2) * u ^ 2
    - 10 * (1 + A) * (3 + 4 * A + 3 * A ^ 2) * u - 9 * A * (2 - A + 2 * A ^ 2)

private lemma reduced_impossible (a u z : ℝ) (ha : a ≠ 0) (hu : 0 < u)
    (hE : E a u z = 0)
    (hF : 15 * D (a ^ 2) u * z = a * T (a ^ 2) u)
    (hG : K (a ^ 2) u + 5 * a * (3 * u + 1) * J (a ^ 2) u * z = 0) : False := by
  have hA : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hquadratic : (3 * u) * (z * z) + (2 * a * (3 * u - 1)) * z
      + R (a ^ 2) u = 0 := by
    simpa only [E, pow_two] using hE
  have hdiscriminant := discrim_eq_sq_of_quadratic_eq_zero hquadratic
  have hbound : 0 ≤ a ^ 2 - 3 * (1 + a ^ 2) * u - 3 * u ^ 2 := by
    have hid : discrim (3 * u) (2 * a * (3 * u - 1)) (R (a ^ 2) u) =
        4 * (a ^ 2 - 3 * (1 + a ^ 2) * u - 3 * u ^ 2) := by
      dsimp [discrim, R]
      ring
    rw [hid] at hdiscriminant
    nlinarith only [hdiscriminant, sq_nonneg (2 * (3 * u) * z + 2 * a * (3 * u - 1))]
  have huThird : u < (1 / 3 : ℝ) := by
    by_contra hn
    have hn' : (1 / 3 : ℝ) ≤ u := le_of_not_gt hn
    have hp : 0 ≤ a ^ 2 * (3 * u - 1) := mul_nonneg hA.le (by linarith)
    nlinarith only [hbound, hp, hu, sq_nonneg u]
  have hS : S (a ^ 2) u = 0 := by
    calc
      S (a ^ 2) u = 75 * D (a ^ 2) u ^ 2 * E a u z
          - (u * (15 * D (a ^ 2) u * z + a * T (a ^ 2) u)
              + 10 * a * (3 * u - 1) * D (a ^ 2) u)
            * (15 * D (a ^ 2) u * z - a * T (a ^ 2) u) := by
        dsimp [S, E]
        ring
      _ = 0 := by rw [hE, hF]; ring
  have hQ : Q (a ^ 2) u = 0 := by
    calc
      Q (a ^ 2) u = 3 * D (a ^ 2) u *
          (K (a ^ 2) u + 5 * a * (3 * u + 1) * J (a ^ 2) u * z)
          - a * (3 * u + 1) * J (a ^ 2) u *
            (15 * D (a ^ 2) u * z - a * T (a ^ 2) u) := by
        dsimp [Q]
        ring
      _ = 0 := by rw [hG, hF]; ring
  have hcertificate (A u : ℝ) : S A u + 5 * Q A u = 2 * u * W A u := by
    dsimp [S, Q, W, R, D, T, J, K]
    ring
  have hW : W (a ^ 2) u < 0 := by
    have hu2 : u ^ 2 ≤ (1 / 9 : ℝ) := by
      have hp := mul_pos (show 0 < (1 / 3 : ℝ) - u by linarith)
        (show 0 < (1 / 3 : ℝ) + u by linarith)
      nlinarith only [hp]
    have hu3 : u ^ 3 ≤ u ^ 2 / 3 := by
      have hp := mul_le_mul_of_nonneg_right huThird.le (sq_nonneg u)
      nlinarith only [hp]
    have hu4 : u ^ 4 ≤ u ^ 2 / 9 := by
      have hp := mul_le_mul_of_nonneg_right hu2 (sq_nonneg u)
      nlinarith only [hp]
    have hhigh : 105 * u ^ 4 + 120 * (1 + a ^ 2) * u ^ 3 ≤
        (105 / 9 + 40 * (1 + a ^ 2)) * u ^ 2 := by
      have hp := mul_le_mul_of_nonneg_left hu3
        (show 0 ≤ 120 * (1 + a ^ 2) by positivity)
      nlinarith only [hp, hu4]
    have hlinear : 0 < 10 * (1 + a ^ 2) * (3 + 4 * a ^ 2 + 3 * (a ^ 2) ^ 2) * u := by
      positivity
    have hconstant : 0 < 9 * a ^ 2 * (2 - a ^ 2 + 2 * (a ^ 2) ^ 2) := by
      have hp : 0 < 2 - a ^ 2 + 2 * (a ^ 2) ^ 2 := by
        nlinarith only [sq_nonneg (a ^ 2 - 1), sq_nonneg (a ^ 2), hA]
      exact mul_pos (mul_pos (by norm_num) hA) hp
    have hmargin : 0 < (430 / 3 + 200 * a ^ 2 + 195 * (a ^ 2) ^ 2) * u ^ 2 := by
      exact mul_pos (by positivity) (sq_pos_of_pos hu)
    dsimp [W]
    nlinarith only [hhigh, hlinear, hconstant, hmargin]
  have hnegative : 2 * u * W (a ^ 2) u < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hW
  rw [← hcertificate, hS, hQ] at hnegative
  norm_num at hnegative

private lemma normalized_pair_impossible (a h v w : ℝ) (ha : a ≠ 0)
    (h3 : C3 a (h + 1) (v + w) = C3 a (h - 1) (v - w))
    (h4 : C4 a (h + 1) (v + w) = C4 a (h - 1) (v - w))
    (h5 : C5 a (h + 1) (v + w) = C5 a (h - 1) (v - w))
    (h6 : C6 a (h + 1) (v + w) = C6 a (h - 1) (v - w)) : False := by
  have hv : v = -a * (h ^ 2 + 1 / 3) - h * w := by
    dsimp [C3] at h3
    nlinarith only [h3]
  rw [hv] at h4 h5 h6
  by_cases hh : h = 0
  · subst h
    have haw : a * w = 0 := by
      dsimp [C4] at h4
      nlinarith only [h4]
    have hw : w = 0 := (mul_eq_zero.mp haw).resolve_left ha
    subst w
    have hbad : a * (1 + a ^ 2) = 0 := by
      dsimp [C5] at h5
      nlinarith only [h5]
    exact (mul_ne_zero ha (by positivity)) hbad
  · let z := w / h
    have hw : w = h * z := by
      dsimp [z]
      field_simp [hh] <;> ring
    rw [hw] at h4 h5 h6
    have hE : E a (h ^ 2) z = 0 := by
      have hid : C4 a (h + 1) (-a * (h ^ 2 + 1 / 3) - h * (h * z) + h * z)
          - C4 a (h - 1) (-a * (h ^ 2 + 1 / 3) - h * (h * z) - h * z)
          = (-4 * h) * E a (h ^ 2) z := by
        dsimp [C4, E, R]
        ring
      rw [h4, sub_self] at hid
      exact (mul_eq_zero.mp hid.symm).resolve_left (mul_ne_zero (by norm_num) hh)
    have hP5 : P5 a (h ^ 2) z = 0 := by
      have hid : C5 a (h + 1) (-a * (h ^ 2 + 1 / 3) - h * (h * z) + h * z)
          - C5 a (h - 1) (-a * (h ^ 2 + 1 / 3) - h * (h * z) - h * z)
          = 2 * P5 a (h ^ 2) z := by
        dsimp [C5, P5]
        ring
      rw [h5, sub_self] at hid
      nlinarith only [hid]
    have hP6 : P6 a (h ^ 2) z = 0 := by
      have hid : C6 a (h + 1) (-a * (h ^ 2 + 1 / 3) - h * (h * z) + h * z)
          - C6 a (h - 1) (-a * (h ^ 2 + 1 / 3) - h * (h * z) - h * z)
          = (2 * h) * P6 a (h ^ 2) z := by
        dsimp [C6, P6]
        ring
      rw [h6, sub_self] at hid
      exact (mul_eq_zero.mp hid.symm).resolve_left (mul_ne_zero (by norm_num) hh)
    have hF : 15 * D (a ^ 2) (h ^ 2) * z = a * T (a ^ 2) (h ^ 2) := by
      apply sub_eq_zero.mp
      calc
        15 * D (a ^ 2) (h ^ 2) * z - a * T (a ^ 2) (h ^ 2) =
            (3 / 2 : ℝ) * P5 a (h ^ 2) z
              - (15 / 2 : ℝ) * a * (1 - h ^ 2) * E a (h ^ 2) z := by
          dsimp [D, T, P5, E, R]
          ring
        _ = 0 := by rw [hP5, hE]; ring
    have hG : K (a ^ 2) (h ^ 2) + 5 * a * (3 * h ^ 2 + 1) * J (a ^ 2) (h ^ 2) * z = 0 := by
      calc
        _ = (3 * h ^ 2 / 2) * P6 a (h ^ 2) z
            - (5 / 2 : ℝ) * a * (3 * h ^ 2 + 1) * (3 * h ^ 2 * z + 2 * a)
              * E a (h ^ 2) z := by
          dsimp [K, J, P6, E, R]
          ring
        _ = 0 := by rw [hP6, hE]; ring
    exact reduced_impossible a (h ^ 2) z ha (sq_pos_of_ne_zero hh) hE hF hG

private lemma scale_c3 (a d delta s : ℝ) :
    C3 a (s * d) (s ^ 2 * delta) = s ^ 3 * C3 a d delta := by dsimp [C3]; ring
private lemma scale_c4 (a d delta s : ℝ) :
    C4 a (s * d) (s ^ 2 * delta) = s ^ 4 * C4 a d delta := by dsimp [C4]; ring
private lemma scale_c5 (a d delta s : ℝ) :
    C5 a (s * d) (s ^ 2 * delta) = s ^ 5 * C5 a d delta := by dsimp [C5]; ring
private lemma scale_c6 (a d delta s : ℝ) :
    C6 a (s * d) (s ^ 2 * delta) = s ^ 6 * C6 a d delta := by dsimp [C6]; ring

private lemma injective_of_ne_zero (a : ℝ) (ha : a ≠ 0) : Function.Injective (Phi a) := by
  rintro ⟨d, delta⟩ ⟨e, gamma⟩ heq
  have h3 : C3 a d delta = C3 a e gamma := congrArg Prod.fst heq
  have h4 : C4 a d delta = C4 a e gamma := congrArg (fun x => x.2.1) heq
  have h5 : C5 a d delta = C5 a e gamma := congrArg (fun x => x.2.2.1) heq
  have h6 : C6 a d delta = C6 a e gamma := congrArg (fun x => x.2.2.2) heq
  by_cases hde : d = e
  · subst e
    have hdg : delta = gamma := by
      by_cases hd : d = 0
      · subst d
        have hh : a * (delta ^ 3 - gamma ^ 3) = 0 := by
          dsimp [C6] at h6
          nlinarith only [h6]
        have hc : delta ^ 3 = gamma ^ 3 := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ha)
        exact (show Odd 3 by decide).pow_injective hc
      · have hh : d * (delta - gamma) = 0 := by
          dsimp [C3] at h3
          nlinarith only [h3]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hd)
    exact Prod.ext rfl hdg
  · exfalso
    let s : ℝ := 2 / (d - e)
    have hgap : s * d - s * e = 2 := by
      dsimp [s]
      field_simp [sub_ne_zero.mpr hde] <;> ring
    let h := (s * d + s * e) / 2
    let v := (s ^ 2 * delta + s ^ 2 * gamma) / 2
    let w := (s ^ 2 * delta - s ^ 2 * gamma) / 2
    have hd : s * d = h + 1 := by dsimp [h]; linarith only [hgap]
    have he : s * e = h - 1 := by dsimp [h]; linarith only [hgap]
    have hdelta : s ^ 2 * delta = v + w := by dsimp [v, w]; ring
    have hgamma : s ^ 2 * gamma = v - w := by dsimp [v, w]; ring
    have h3' : C3 a (h + 1) (v + w) = C3 a (h - 1) (v - w) := by
      rw [← hd, ← he, ← hdelta, ← hgamma, scale_c3, scale_c3, h3]
    have h4' : C4 a (h + 1) (v + w) = C4 a (h - 1) (v - w) := by
      rw [← hd, ← he, ← hdelta, ← hgamma, scale_c4, scale_c4, h4]
    have h5' : C5 a (h + 1) (v + w) = C5 a (h - 1) (v - w) := by
      rw [← hd, ← he, ← hdelta, ← hgamma, scale_c5, scale_c5, h5]
    have h6' : C6 a (h + 1) (v + w) = C6 a (h - 1) (v - w) := by
      rw [← hd, ← he, ← hdelta, ← hgamma, scale_c6, scale_c6, h6]
    exact normalized_pair_impossible a h v w ha h3' h4' h5' h6'

/-- The four fixed real polynomial observations identify every input pair exactly
when the asymmetry parameter is nonzero. -/
theorem phi_injective_iff (a : ℝ) : Function.Injective (Phi a) ↔ a ≠ 0 := by
  constructor
  · intro hinj ha
    subst a
    have heq : Phi 0 (0, 1) = Phi 0 (0, -1) := by
      norm_num [Phi, C3, C4, C5, C6]
    have hpair := hinj heq
    have hvariance := congrArg Prod.snd hpair
    norm_num at hvariance
  · exact injective_of_ne_zero a

private lemma prefix_collision (a : ℝ) (ha : a ≠ 0) :
    ∃ d e delta gamma : ℝ, d - e = 2 ∧
      C3 a d delta = C3 a e gamma ∧
      C4 a d delta = C4 a e gamma ∧
      C5 a d delta = C5 a e gamma := by
  have hA : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  let H : ℝ → ℝ := fun u => a ^ 2 - 3 * (1 + a ^ 2) * u - 3 * u ^ 2
  have hHcont : Continuous H := by dsimp [H]; fun_prop
  have hH0 : 0 < H 0 := by simpa [H] using hA
  have hHthird : H (1 / 3) < 0 := by dsimp [H]; nlinarith only []
  obtain ⟨r, hr, hHr⟩ := intermediate_value_Icc'
    (show (0 : ℝ) ≤ 1 / 3 by norm_num) hHcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (H (1 / 3)) (H 0) from ⟨hHthird.le, hH0.le⟩)
  have hr0 : 0 < r := by
    by_contra hn
    have heq : r = 0 := le_antisymm (le_of_not_gt hn) hr.1
    rw [heq] at hHr
    exact (ne_of_gt hH0) hHr
  have hrThird : r < (1 / 3 : ℝ) := by
    by_contra hn
    have heq : r = 1 / 3 := le_antisymm hr.2 (le_of_not_gt hn)
    rw [heq] at hHr
    exact (ne_of_lt hHthird) hHr
  have hroot : a ^ 2 - 3 * (1 + a ^ 2) * r - 3 * r ^ 2 = 0 := hHr
  have hrA : r < a ^ 2 := by
    nlinarith only [hroot, hr0, sq_nonneg r, mul_pos hA hr0]
  have hDpos (u : ℝ) (hu : u ∈ Set.Icc 0 r) : 0 < D (a ^ 2) u := by
    dsimp [D]
    exact mul_pos (by linarith only [hu.2, hrThird]) (by linarith only [hu.2, hrA])
  have hSE (u z : ℝ) (hF : 15 * D (a ^ 2) u * z = a * T (a ^ 2) u) :
      S (a ^ 2) u = 75 * D (a ^ 2) u ^ 2 * E a u z := by
    calc
      S (a ^ 2) u = 75 * D (a ^ 2) u ^ 2 * E a u z
          - (u * (15 * D (a ^ 2) u * z + a * T (a ^ 2) u)
              + 10 * a * (3 * u - 1) * D (a ^ 2) u)
            * (15 * D (a ^ 2) u * z - a * T (a ^ 2) u) := by
        dsimp [S, E]
        ring
      _ = _ := by rw [hF]; ring
  have hS0 : S (a ^ 2) 0 < 0 := by
    have hid : S (a ^ 2) 0 = -5 * (a ^ 2) ^ 2 * (1 + a ^ 2) := by
      dsimp [S, T, D, R]
      ring
    rw [hid]
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hA)) (by positivity)
  have hSr : 0 ≤ S (a ^ 2) r := by
    let z := a * T (a ^ 2) r / (15 * D (a ^ 2) r)
    have hDr := hDpos r ⟨hr0.le, le_rfl⟩
    have hF : 15 * D (a ^ 2) r * z = a * T (a ^ 2) r := by
      dsimp [z]
      field_simp [ne_of_gt hDr] <;> ring
    have hcomplete : 3 * r * E a r z =
        (3 * r * z + a * (3 * r - 1)) ^ 2 - H r := by
      dsimp [E, R, H]
      ring
    have hEr : 0 ≤ E a r z := by
      rw [hHr, sub_zero] at hcomplete
      exact nonneg_of_mul_nonneg_right
        (hcomplete.symm ▸ sq_nonneg (3 * r * z + a * (3 * r - 1)))
        (by positivity : 0 < 3 * r)
    rw [hSE r z hF]
    exact mul_nonneg (by positivity) hEr
  have hScont : Continuous (S (a ^ 2)) := by
    change Continuous (fun u : ℝ => S (a ^ 2) u)
    dsimp [S, T, D, R]
    fun_prop
  obtain ⟨u, hu, hSu⟩ := intermediate_value_Icc hr0.le hScont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (S (a ^ 2) 0) (S (a ^ 2) r) from ⟨hS0.le, hSr⟩)
  have hu0 : 0 < u := by
    by_contra hn
    have heq : u = 0 := le_antisymm (le_of_not_gt hn) hu.1
    rw [heq] at hSu
    exact (ne_of_lt hS0) hSu
  have hDu := hDpos u hu
  let z := a * T (a ^ 2) u / (15 * D (a ^ 2) u)
  have hF : 15 * D (a ^ 2) u * z = a * T (a ^ 2) u := by
    dsimp [z]
    field_simp [ne_of_gt hDu] <;> ring
  have hE : E a u z = 0 := by
    have hid := hSE u z hF
    rw [hSu] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left (by positivity)
  let h := Real.sqrt u
  have hh : h ^ 2 = u := Real.sq_sqrt hu0.le
  let v := -a * (h ^ 2 + 1 / 3) - h * (h * z)
  refine ⟨h + 1, h - 1, v + h * z, v - h * z, by ring, ?_, ?_, ?_⟩
  · dsimp [v, C3]
    ring
  · apply sub_eq_zero.mp
    calc
      C4 a (h + 1) (v + h * z) - C4 a (h - 1) (v - h * z) =
          -4 * h * E a (h ^ 2) z := by dsimp [v, C4, E, R]; ring
      _ = 0 := by rw [hh, hE]; ring
  · apply sub_eq_zero.mp
    calc
      C5 a (h + 1) (v + h * z) - C5 a (h - 1) (v - h * z) =
          (4 / 3 : ℝ) * (15 * D (a ^ 2) (h ^ 2) * z - a * T (a ^ 2) (h ^ 2))
            + 10 * a * (1 - h ^ 2) * E a (h ^ 2) z := by
        dsimp [v, C5, D, T, E, R]
        ring
      _ = 0 := by rw [hh, hF, hE]; ring

/-- In every neighborhood of the origin, the first three observations collide at
different separations while the sixth discrepancy violates every proposed
pairwise Hölder estimate with exponent greater than one sixth. All coordinates
and the nonzero asymmetry parameter are arbitrary real numbers. -/
theorem prefix_sixth_order_obstruction (a : ℝ) (ha : a ≠ 0)
    (rho : ℝ) (hrho : 0 < rho) (alpha : ℝ) (halpha : (1 / 6 : ℝ) < alpha)
    (C : ℝ) (hC : 0 < C) :
    ∃ d e delta gamma : ℝ,
      |d| < rho ∧ |e| < rho ∧ |delta| < rho ∧ |gamma| < rho ∧ d ≠ e ∧
      C3 a d delta = C3 a e gamma ∧
      C4 a d delta = C4 a e gamma ∧
      C5 a d delta = C5 a e gamma ∧
      0 < |C6 a d delta - C6 a e gamma| ∧
      C * Real.rpow |C6 a d delta - C6 a e gamma| alpha < |d - e| := by
  simp only [Real.rpow_eq_pow]
  obtain ⟨d0, e0, delta0, gamma0, hgap, h3, h4, h5⟩ := prefix_collision a ha
  have h6 : C6 a d0 delta0 ≠ C6 a e0 gamma0 := by
    intro heq
    have hp : Phi a (d0, delta0) = Phi a (e0, gamma0) := by
      exact Prod.ext h3 (Prod.ext h4 (Prod.ext h5 heq))
    have hd : d0 = e0 := congrArg Prod.fst ((phi_injective_iff a).mpr ha hp)
    rw [hd, sub_self] at hgap
    norm_num at hgap
  let kappa := |C6 a d0 delta0 - C6 a e0 gamma0|
  have hkappa : 0 < kappa := abs_pos.mpr (sub_ne_zero.mpr h6)
  let beta := 6 * alpha - 1
  have hbeta : 0 < beta := by dsimp [beta]; linarith only [halpha]
  let M := 1 + |d0| + |e0| + |delta0| + |gamma0|
  have hM : 0 < M := by dsimp [M]; positivity
  have hdM : |d0| ≤ M := by
    dsimp [M]
    linarith only [abs_nonneg e0, abs_nonneg delta0, abs_nonneg gamma0]
  have heM : |e0| ≤ M := by
    dsimp [M]
    linarith only [abs_nonneg d0, abs_nonneg delta0, abs_nonneg gamma0]
  have hdeltaM : |delta0| ≤ M := by
    dsimp [M]
    linarith only [abs_nonneg d0, abs_nonneg e0, abs_nonneg gamma0]
  have hgammaM : |gamma0| ≤ M := by
    dsimp [M]
    linarith only [abs_nonneg d0, abs_nonneg e0, abs_nonneg delta0]
  let b := (C * kappa ^ alpha)⁻¹
  have hb : 0 < b := inv_pos.mpr (mul_pos hC (Real.rpow_pos_of_pos hkappa alpha))
  let t := min (1 / 2 : ℝ) (min (rho / (2 * M)) (b ^ beta⁻¹))
  have ht : 0 < t := lt_min (by norm_num)
    (lt_min (div_pos hrho (by positivity)) (Real.rpow_pos_of_pos hb _))
  have htHalf : t ≤ 1 / 2 := min_le_left _ _
  have htRho : t ≤ rho / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have htPower : t ≤ b ^ beta⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have htM : t * M ≤ rho / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * M by positivity)).mp htRho
    nlinarith only [hh]
  have htSq : t ^ 2 ≤ t := by nlinarith only [ht, htHalf]
  have hsmall (x : ℝ) (hx : |x| ≤ M) : |t * x| < rho := by
    rw [abs_mul, abs_of_pos ht]
    have hh := mul_le_mul_of_nonneg_left hx ht.le
    linarith only [hh, htM, hrho]
  have hsmallSq (x : ℝ) (hx : |x| ≤ M) : |t ^ 2 * x| < rho := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    have hh := mul_le_mul_of_nonneg_right htSq (abs_nonneg x)
    have hh' := mul_le_mul_of_nonneg_left hx ht.le
    linarith only [hh, hh', htM, hrho]
  have hscaledGap : |t * d0 - t * e0| = 2 * t := by
    calc
      |t * d0 - t * e0| = |t * (d0 - e0)| := by congr 1; ring
      _ = 2 * t := by rw [hgap, abs_mul, abs_of_pos ht]; norm_num <;> ring
  have hscaledSixth :
      |C6 a (t * d0) (t ^ 2 * delta0) - C6 a (t * e0) (t ^ 2 * gamma0)| =
        t ^ 6 * kappa := by
    rw [scale_c6, scale_c6, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 6)]
  have hpower : t ^ beta ≤ b := by
    have hh := Real.rpow_le_rpow ht.le htPower hbeta.le
    rwa [Real.rpow_inv_rpow hb.le (ne_of_gt hbeta)] at hh
  have hbound : C * kappa ^ alpha * t ^ beta ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hpower
      (mul_pos hC (Real.rpow_pos_of_pos hkappa alpha)).le
    have hid : C * kappa ^ alpha * b = 1 := by
      exact mul_inv_cancel₀ (ne_of_gt (mul_pos hC (Real.rpow_pos_of_pos hkappa alpha)))
    rwa [hid] at hh
  have hrealPower : (t ^ 6) ^ alpha = t * t ^ beta := by
    rw [← Real.rpow_natCast_mul ht.le 6 alpha]
    norm_num only [Nat.cast_ofNat]
    have hexp : (6 : ℝ) * alpha = 1 + beta := by dsimp [beta]; ring
    rw [hexp, Real.rpow_add ht, Real.rpow_one]
  refine ⟨t * d0, t * e0, t ^ 2 * delta0, t ^ 2 * gamma0,
    hsmall d0 hdM, hsmall e0 heM, hsmallSq delta0 hdeltaM,
    hsmallSq gamma0 hgammaM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hz : |t * d0 - t * e0| = 0 := by rw [heq, sub_self, abs_zero]
    rw [hscaledGap] at hz
    linarith only [ht, hz]
  · rw [scale_c3, scale_c3, h3]
  · rw [scale_c4, scale_c4, h4]
  · rw [scale_c5, scale_c5, h5]
  · rw [hscaledSixth]
    exact mul_pos (pow_pos ht 6) hkappa
  · rw [hscaledSixth, hscaledGap, Real.mul_rpow (by positivity : 0 ≤ t ^ 6) hkappa.le,
      hrealPower]
    have hh := mul_le_mul_of_nonneg_left hbound ht.le
    calc
      C * (t * t ^ beta * kappa ^ alpha) =
          t * (C * kappa ^ alpha * t ^ beta) := by ring
      _ ≤ t := by simpa only [mul_one] using hh
      _ < 2 * t := by linarith only [ht]

end D5.S3.Analytic.Probability.NormalizedCumulantInjectivity

end
