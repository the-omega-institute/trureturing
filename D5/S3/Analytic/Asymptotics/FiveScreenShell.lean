/- GID: D5/S3/Analytic/Asymptotics/FiveScreenShell
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/FiveScreenShell
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five optical screens have a sharp minimax error for a centered impulse. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Paired optical traces determine the sharp uncertainty of an impulsive jump. -/

namespace FiveScreenShell

/-- The centered five-screen estimate recovers the jump with an exact
slope-jump and quartic bias and a sharp deterministic noise bound. Two allowed traces
with opposite jumps give identical zero data. -/
theorem five_screen_shell_minimax (h D M δ : ℝ) (hh : 0 < h) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    let noiseNumerator := 8 * δ
    let node : Fin 5 → ℝ := ![-2 * h, -h, 0, h, 2 * h]
    let trace := fun a b c d F q J t : ℝ =>
      a + b*t + c*t^2 + d*t^3 + q*t^4/24 + F*|t|^3/12 + J*|t|/2
    let estimate := fun Y : Fin 5 → ℝ =>
      (-(1/2)*Y 0 + 2*Y 1 - 3*Y 2 + 2*Y 3 - (1/2)*Y 4)/h
    let radius := D*h^2/3 + M*h^3/2 + noiseNumerator/h
    (∀ a b c d F q J : ℝ,
      estimate (fun i => trace a b c d F q J (node i)) = J-F*h^2/3-q*h^3/2) ∧
    (∀ (a b c d F q J : ℝ) (e : Fin 5 → ℝ), |F| ≤ D → |q| ≤ M → (∀ i, |e i| ≤ δ) →
      |estimate (fun i => trace a b c d F q J (node i) + e i) - J| ≤ radius) ∧
    (∃ a c : ℝ, ∃ e : Fin 5 → ℝ, |D| ≤ D ∧ |(-D)| ≤ D ∧
      |M| ≤ M ∧ |(-M)| ≤ M ∧ (∀ i, |e i| ≤ δ) ∧
      (∀ i, trace a 0 c 0 D M radius (node i) + e i = 0) ∧
      (∀ i, trace (-a) 0 (-c) 0 (-D) (-M) (-radius) (node i) - e i = 0)) ∧
    (∀ F : (Fin 5 → ℝ) → ℝ, radius ≤ max |F 0-radius| |F 0+radius|) := by
  let node : Fin 5 → ℝ := ![-2 * h, -h, 0, h, 2 * h]
  let trace := fun a b c d F q J t : ℝ =>
    a + b*t + c*t^2 + d*t^3 + q*t^4/24 + F*|t|^3/12 + J*|t|/2
  let estimate := fun Y : Fin 5 → ℝ =>
    (-(1/2)*Y 0 + 2*Y 1 - 3*Y 2 + 2*Y 3 - (1/2)*Y 4)/h
  let radius := D*h^2/3 + M*h^3/2 + 8*δ/h
  have h2 : 0 ≤ 2*h := mul_nonneg (by norm_num) hh.le
  have hrecover (a b c d F q J : ℝ) :
      estimate (fun i => trace a b c d F q J (node i)) = J-F*h^2/3-q*h^3/2 := by
    change (-(1/2)*trace a b c d F q J (-2*h) + 2*trace a b c d F q J (-h) -
      3*trace a b c d F q J 0 + 2*trace a b c d F q J h -
      (1/2)*trace a b c d F q J (2*h))/h = _
    dsimp only [trace]
    rw [show -2*h = -(2*h) by ring, abs_neg, abs_neg, abs_zero,
      abs_of_nonneg h2, abs_of_nonneg hh.le]
    field_simp [hh.ne']
    ring
  have hnoise (e : Fin 5 → ℝ) (he : ∀ i, |e i| ≤ δ) :
      |estimate e| ≤ 8*δ/h := by
    dsimp only [estimate]
    rw [abs_div, abs_of_pos hh]
    apply (div_le_div_iff_of_pos_right hh).2
    apply abs_le.mpr
    have h0 := abs_le.mp (he 0)
    have h1 := abs_le.mp (he 1)
    have h2' := abs_le.mp (he 2)
    have h3 := abs_le.mp (he 3)
    have h4 := abs_le.mp (he 4)
    constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2'.1,h2'.2,h3.1,h3.2,h4.1,h4.2]
  refine ⟨hrecover, ?_, ?_, ?_⟩
  · intro a b c d F q J e hF hq he
    change |estimate (fun i => trace a b c d F q J (node i) + e i) - J| ≤ radius
    have hadd : estimate (fun i => trace a b c d F q J (node i) + e i) =
        estimate (fun i => trace a b c d F q J (node i)) + estimate e := by
      dsimp only [estimate]
      ring
    rw [hadd, hrecover]
    have hquartic : |-(q*h^3/2)| ≤ M*h^3/2 := by
      rw [abs_neg, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hh.le _),
        abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq (pow_nonneg hh.le _))
        (by norm_num)
    have hcubic : |-(F*h^2/3)| ≤ D*h^2/3 := by
      rw [abs_neg, abs_div, abs_mul, abs_of_nonneg (sq_nonneg h),
        abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ))]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hF (sq_nonneg _))
        (by norm_num)
    calc
      _ = |(-(F*h^2/3) + -(q*h^3/2)) + estimate e| := by congr 1; ring
      _ ≤ (|-(F*h^2/3)| + |-(q*h^3/2)|) + |estimate e| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ radius := add_le_add (add_le_add hcubic hquartic) (hnoise e he)
  · let a := -δ
    let c := (2*δ - M*h^4/24 - D*h^3/12 - radius*h/2)/h^2
    let e : Fin 5 → ℝ := ![δ,-δ,δ,-δ,δ]
    have hc : c*h^2 = 2*δ - M*h^4/24 - D*h^3/12 - radius*h/2 :=
      div_mul_cancel₀ _ (pow_ne_zero _ hh.ne')
    have hr : radius*h = D*h^3/3+M*h^4/2+8*δ := by
      have hd : (8*δ/h)*h = 8*δ := div_mul_cancel₀ _ hh.ne'
      dsimp only [radius]
      linarith only [hd,
        show (D*h^2/3 + M*h^3/2 + 8*δ/h)*h =
          D*h^3/3 + M*h^4/2 + (8*δ/h)*h by ring]
    have hmid : trace a 0 c 0 D M radius h = δ := by
      dsimp only [trace,a]
      rw [abs_of_pos hh]
      ring_nf at hc ⊢
      linarith only [hc]
    have hout : trace a 0 c 0 D M radius (2*h) = -δ := by
      dsimp only [trace,a]
      rw [abs_of_nonneg h2]
      ring_nf at hc hr ⊢
      linarith only [hc,hr]
    have heven (t : ℝ) : trace a 0 c 0 D M radius (-t) = trace a 0 c 0 D M radius t := by
      dsimp only [trace]
      rw [abs_neg]
      ring
    have hzero (i : Fin 5) : trace a 0 c 0 D M radius (node i) + e i = 0 := by
      fin_cases i
      · change trace a 0 c 0 D M radius (-2*h) + δ = 0
        rw [show -2*h = -(2*h) by ring, heven, hout, neg_add_cancel]
      · change trace a 0 c 0 D M radius (-h) + -δ = 0
        rw [heven, hmid, add_neg_cancel]
      · change trace a 0 c 0 D M radius 0 + δ = 0
        dsimp only [trace,a]
        simp
      · change trace a 0 c 0 D M radius h + -δ = 0
        rw [hmid, add_neg_cancel]
      · change trace a 0 c 0 D M radius (2*h) + δ = 0
        rw [hout, neg_add_cancel]
    have hcap : |M| ≤ M := (abs_of_nonneg hM).le
    have hnegCap : |(-M)| ≤ M := by rw [abs_neg]; exact hcap
    have hcapD : |D| ≤ D := (abs_of_nonneg hD).le
    have hnegCapD : |(-D)| ≤ D := by rw [abs_neg]; exact hcapD
    refine ⟨a,c,e,hcapD,hnegCapD,hcap,hnegCap,?_,hzero,?_⟩
    · intro i
      fin_cases i <;> first
        | exact le_of_eq (abs_of_nonneg hδ)
        | change |(-δ)| ≤ δ; rw [abs_neg, abs_of_nonneg hδ]
    · intro i
      change trace (-a) 0 (-c) 0 (-D) (-M) (-radius) (node i) - e i = 0
      have hs : trace (-a) 0 (-c) 0 (-D) (-M) (-radius) (node i) =
          -(trace a 0 c 0 D M radius (node i)) := by
        dsimp only [trace]
        ring
      rw [hs]
      linarith only [hzero i]
  · intro F
    change radius ≤ max |F 0-radius| |F 0+radius|
    have hl := (neg_le_abs (F 0-radius)).trans (le_max_left |F 0-radius| |F 0+radius|)
    have hr := (le_abs_self (F 0+radius)).trans (le_max_right |F 0-radius| |F 0+radius|)
    linarith only [hl,hr]

end FiveScreenShell
