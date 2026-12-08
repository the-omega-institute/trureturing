/- GID: D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64SharpRetention
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalPreparation/Klein64SharpRetention
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two strictly attainable outputs uniquely identify any prescribed rational retention. -/
import D5.S3.Algebra.EllipticCurves.Klein64SplitCubic
import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

namespace D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64SharpRetention

open D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage

/-- A rational transverse coordinate completes two-coordinate preparation of one target. -/
private def attainable (X Z m : ℚ) : Prop :=
  0 < m ∧ m ≤ 1 ∧ ∃ transverse : ℚ, (X / m) ^ 2 + Z ^ 2 + transverse ^ 2 = 1

/-- Positive transverse square is precisely a strict physical deficit. -/
private def strictAttainable (X Z m : ℚ) : Prop :=
  0 < m ∧ m ≤ 1 ∧
    ∃ transverse : ℚ, transverse ≠ 0 ∧ (X / m) ^ 2 + Z ^ 2 + transverse ^ 2 = 1

private def turnX (x y e : ℚ) : ℚ := ((1 - e ^ 2) * x + 2 * e * y) / (1 + e ^ 2)
private def turnY (x y e : ℚ) : ℚ := ((1 - e ^ 2) * y - 2 * e * x) / (1 + e ^ 2)

private theorem turn_sq (x y e : ℚ) :
    turnX x y e ^ 2 + turnY x y e ^ 2 = x ^ 2 + y ^ 2 := by
  unfold turnX turnY
  field_simp [show 1 + e ^ 2 ≠ 0 by positivity]
  ring

private theorem small_turn (x y : ℚ) (hx : 0 < x) (hy : 0 < y) :
    let a := min (y / (4 * x)) (1 / 2)
    0 < a ∧
    (∀ e ∈ Set.Ioo 0 a, x < turnX x y e ∧ 0 < turnY x y e) ∧
    StrictMonoOn (turnX x y) (Set.Ioo 0 a) := by
  let a := min (y / (4 * x)) (1 / 2)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have bound (e : ℚ) (he : e ∈ Set.Ioo 0 a) :
      0 < e ∧ e < 1 / 2 ∧ e * x < y / 4 := by
    have ke := he.2.trans_le (min_le_left _ _)
    have hp := (lt_div_iff₀ (show 0 < 4 * x by positivity)).mp ke
    exact ⟨he.1, he.2.trans_le (min_le_right _ _), by linarith⟩
  refine ⟨ha, ?_, ?_⟩
  · intro e he
    obtain ⟨ep, ele, ex⟩ := bound e he
    have hb : e ^ 2 < 1 / 4 := by nlinarith [mul_pos (sub_pos.mpr ele) (show 0 < 1 / 2 + e by positivity)]
    have hc : 0 < y - e * x := by linarith
    constructor
    · unfold turnX
      apply (lt_div_iff₀ (by positivity : (0 : ℚ) < 1 + e ^ 2)).2
      nlinarith only [mul_pos ep hc]
    · unfold turnY
      apply (div_pos_iff_of_pos_right (by positivity : (0 : ℚ) < 1 + e ^ 2)).2
      nlinarith only [mul_pos (sub_pos.mpr hb) hy, ex, hy]
  · intro e₁ h₁ e₂ h₂ hlt
    obtain ⟨p₁, u₁, ex₁⟩ := bound e₁ h₁
    obtain ⟨p₂, u₂, ex₂⟩ := bound e₂ h₂
    have hprod : e₁ * e₂ < 1 / 4 :=
      (mul_lt_mul_of_pos_right u₁ p₂).trans (by linarith)
    have hscore : 0 < y * (1 - e₁ * e₂) - x * (e₁ + e₂) := by
      nlinarith only [mul_pos hy (sub_pos.mpr hprod), ex₁, ex₂, hy]
    unfold turnX
    apply (div_lt_div_iff₀ (by positivity : (0 : ℚ) < 1 + e₁ ^ 2)
      (by positivity : (0 : ℚ) < 1 + e₂ ^ 2)).2
    nlinarith only [mul_pos (sub_pos.mpr hlt) hscore]

/-- Every nonvertical target with one strict rational preparation has infinitely many. -/
private theorem single_strict_infinite {X Z m : ℚ} (nonvertical : X ≠ 0)
    (witness : strictAttainable X Z m) : {r | strictAttainable X Z r}.Infinite := by
  obtain ⟨mp, mmax, c, cn, hp⟩ := witness
  let x : ℚ := m⁻¹
  let y : ℚ := |c / X|
  have xp : 0 < x := inv_pos.mpr mp
  have yp : 0 < y := abs_pos.mpr (div_ne_zero cn nonvertical)
  have x1 : 1 ≤ x := by
    change 1 ≤ m⁻¹
    rw [← one_div]
    apply (le_div_iff₀ mp).2
    simpa using mmax
  have spatial : X ^ 2 * (x ^ 2 + y ^ 2) + Z ^ 2 = 1 := by
    rw [show y ^ 2 = (c / X) ^ 2 by exact sq_abs _]
    dsimp only [x]
    have eq : X ^ 2 * ((m⁻¹) ^ 2 + (c / X) ^ 2) + Z ^ 2 =
        (X / m) ^ 2 + Z ^ 2 + c ^ 2 := by field_simp [mp.ne', nonvertical] <;> ring
    rw [eq, hp]
  let a := min (y / (4 * x)) (1 / 2)
  obtain ⟨ha, good, mono⟩ := small_turn x y xp yp
  let act := fun e : ℚ => (turnX x y e)⁻¹
  apply Set.infinite_of_injOn_mapsTo (s := Set.Ioo 0 a) (f := act)
  · intro e₁ he₁ e₂ he₂ eq
    exact mono.injOn he₁ he₂ (inv_injective eq)
  · intro e he
    have he' := good e he
    have xt : 0 < turnX x y e := xp.trans he'.1
    have xgt : 1 ≤ turnX x y e := x1.trans he'.1.le
    have xinv : (turnX x y e)⁻¹ ≤ 1 := by
      rw [← one_div]
      apply (div_le_iff₀ xt).2
      simpa using xgt
    refine ⟨inv_pos.mpr xt, xinv, X * turnY x y e, mul_ne_zero nonvertical he'.2.ne', ?_⟩
    change (X / (turnX x y e)⁻¹) ^ 2 + Z ^ 2 + (X * turnY x y e) ^ 2 = 1
    rw [div_inv_eq_mul]
    calc
      _ = X ^ 2 * (turnX x y e ^ 2 + turnY x y e ^ 2) + Z ^ 2 := by ring
      _ = 1 := by rw [turn_sq, spatial]
  · exact Set.Ioo_infinite ha

/-- The two specified physical targets reduce to their two exact rational deficits. -/
private theorem two_target_reduction (m₀ m : ℚ) (hm₀ : 0 < m₀) (hm : 0 < m) (hmax : m ≤ 1) :
    (attainable (25 * m₀ / 33) (8 / 33) m ∧ attainable (3 * m₀ / 5) 0 m) ↔
      ∃ y z : ℚ, (m₀ / m) ^ 2 + y ^ 2 = 41 / 25 ∧
        (m₀ / m) ^ 2 + z ^ 2 = 25 / 9 := by
  have hx : 25 * m₀ / 33 ≠ 0 := by positivity
  have hz : 3 * m₀ / 5 ≠ 0 := by positivity
  constructor
  · rintro ⟨⟨_, _, c, hc⟩, ⟨_, _, d, hd⟩⟩
    refine ⟨c / (25 / 33), d / (3 / 5), ?_, ?_⟩
    · field_simp [hm.ne'] at hc ⊢
      nlinarith only [hc]
    · field_simp [hm.ne'] at hd ⊢
      nlinarith only [hd]
  · rintro ⟨y, z, hy, hZ⟩
    refine ⟨⟨hm, hmax, (25 / 33) * y, ?_⟩, ⟨hm, hmax, (3 / 5) * z, ?_⟩⟩
    · field_simp [hm.ne'] at hy ⊢
      nlinarith only [hy]
    · field_simp [hm.ne'] at hZ ⊢
      nlinarith only [hZ]

private theorem abscissa369_not_square : ¬ IsSquare (369 : ℚ) := by
  intro h
  have hi : IsSquare (369 : ℤ) := by
    apply Rat.isSquare_intCast_iff.mp
    exact_mod_cast h
  obtain ⟨i, hi⟩ := hi
  have hz : (5 : ZMod 7) = (i : ZMod 7) * (i : ZMod 7) := by
    have casted := congrArg (fun n : ℤ => (n : ZMod 7)) hi
    norm_num [Int.cast_mul] at casted ⊢
    exact (show (5 : ZMod 7) = (369 : ZMod 7) by decide) |>.trans casted
  have obstruction : ∀ a : ZMod 7, (5 : ZMod 7) ≠ a * a := by decide +kernel
  exact obstruction _ hz

/-- The required classification of rational curve abscissas implies the exact physical filter. -/
private theorem physical_filter
    (curve : ∀ x Y : ℚ, Y ^ 2 = x * (x - 369) * (x - 625) →
      x = 0 ∨ x = 225 ∨ x = 369 ∨ x = 625 ∨ x = 1025)
    {r y z : ℚ} (r_pos : 0 < r) (hy : r ^ 2 + y ^ 2 = 41 / 25)
    (hz : r ^ 2 + z ^ 2 = 25 / 9) :
    r = 1 := by
  let x : ℚ := 225 * r ^ 2
  let Y : ℚ := 3375 * r * y * z
  have h1 : x - 369 = -(15 * y)^2 := by dsimp [x]; nlinarith only [hy]
  have h2 : x - 625 = -(15 * z)^2 := by dsimp [x]; nlinarith only [hz]
  have root : Y ^ 2 = x * (x - 369) * (x - 625) := by
    rw [h1, h2]
    dsimp [x, Y]
    ring
  have xpos : 0 < x := by dsimp [x]; positivity
  have xle : x ≤ 369 := by linarith only [h1, sq_nonneg (15 * y)]
  have hxSq : IsSquare x := ⟨15 * r, by dsimp [x]; ring⟩
  rcases curve x Y root with eq | eq | eq | eq | eq
  · linarith only [xpos, eq]
  · dsimp [x] at eq
    nlinarith only [eq, mul_pos r_pos (show 0 < r + 1 by positivity),
      (mul_eq_zero.mp (show (r-1) * (r+1) = 0 by nlinarith only [eq])).resolve_right
        (show r + 1 ≠ 0 by positivity)]
  · exact (abscissa369_not_square (eq ▸ hxSq)).elim
  · linarith only [xle, eq]
  · linarith only [xle, eq]

/-- The assigned rational retention realizes the two strict targets with explicit completions. -/
private theorem assigned_strict (m : ℚ) (hpos : 0 < m) (hle : m ≤ 1) :
    strictAttainable (25 * m / 33) (8 / 33) m ∧ strictAttainable (3 * m / 5) 0 m := by
  refine ⟨⟨hpos, hle, 20 / 33, by norm_num, ?_⟩, ⟨hpos, hle, 4 / 5, by norm_num, ?_⟩⟩
  · field_simp [hpos.ne']
    ring
  · field_simp [hpos.ne']
    ring


private theorem rational_abscissa_filter (x y : ℚ)
    (eqn : y^2 = x*(x-369)*(x-625)) :
    x = 0 ∨ x = 225 ∨ x = 369 ∨ x = 625 ∨ x = 1025 :=
  D5.S3.Algebra.EllipticCurves.Klein64SplitCubic.rational_abscissas x y eqn

/-- The two named strict targets identify the prescribed retention, even among closed completions. -/
private theorem two_targets_identify (m₀ m : ℚ) (hm₀ : 0 < m₀) (hm₀Bound : m₀ ≤ 1)
    (hm : 0 < m) (hmBound : m ≤ 1) :
    (attainable (25*m₀/33) (8/33) m ∧ attainable (3*m₀/5) 0 m) ↔ m = m₀ := by
  constructor
  · intro h
    obtain ⟨y,z,hy,hz⟩ := (two_target_reduction m₀ m hm₀ hm hmBound).mp h
    have ratio := physical_filter rational_abscissa_filter (div_pos hm₀ hm) hy hz
    exact (div_eq_one_iff_eq hm.ne').mp ratio |>.symm
  · intro same
    subst m
    obtain ⟨⟨hp,hb,u,-,hu⟩,⟨hq,hc,v,-,hv⟩⟩ := assigned_strict m₀ hm₀ hm₀Bound
    exact ⟨⟨hp,hb,u,hu⟩,⟨hq,hc,v,hv⟩⟩

private theorem preparable_iff (X Z m : ℚ) (positive : 0 < m) (allowed : m ≤ 1) :
    PurePreparable 2 (X/m) Z ↔ attainable X Z m := by
  rw [pure_image_classification.2.2.1]
  change (∃ u : ℚ, 1 - (X/m)^2 - Z^2 = u^2) ↔ _
  constructor
  · rintro ⟨u,h⟩
    exact ⟨positive,allowed,u,by linarith only [h]⟩
  · rintro ⟨_,_,u,h⟩
    exact ⟨u,by linarith only [h]⟩

private theorem strict_preparable_iff (X Z m : ℚ) (positive : 0 < m) (allowed : m ≤ 1) :
    PurePreparable 2 (X/m) Z ∧ 0 < deficit (X/m) Z ↔ strictAttainable X Z m := by
  rw [preparable_iff X Z m positive allowed]
  constructor
  · rintro ⟨⟨_,_,u,h⟩,strict⟩
    unfold deficit at strict
    have nz : u ≠ 0 := by
      intro e
      simp [e] at h
      linarith only [h,strict]
    exact ⟨positive,allowed,u,nz,h⟩
  · rintro ⟨_,_,u,nz,h⟩
    exact ⟨⟨positive,allowed,u,h⟩,by
      unfold deficit
      linarith only [h,sq_pos_of_ne_zero nz]⟩

/-- The two specified outputs determine a prescribed rational retention even when a
rational preparation with zero deficit is permitted. -/
theorem two_outputs_identify (m₀ m : ℚ) (positive₀ : 0 < m₀) (allowed₀ : m₀ ≤ 1)
    (positive : 0 < m) (allowed : m ≤ 1) :
    (PurePreparable 2 ((25*m₀/33)/m) (8/33) ∧ PurePreparable 2 ((3*m₀/5)/m) 0) ↔
      m = m₀ := by
  rw [preparable_iff _ _ m positive allowed, preparable_iff _ _ m positive allowed]
  exact two_targets_identify m₀ m positive₀ allowed₀ positive allowed

/-- The prescribed retention yields positive deficits for both outputs and admits the
two rational Gram preparations. -/
theorem prescribed_outputs_strict (m : ℚ) (positive : 0 < m) (allowed : m ≤ 1) :
    (PurePreparable 2 ((25*m/33)/m) (8/33) ∧ 0 < deficit ((25*m/33)/m) (8/33)) ∧
      (PurePreparable 2 ((3*m/5)/m) 0 ∧ 0 < deficit ((3*m/5)/m) 0) := by
  rw [strict_preparable_iff _ _ _ positive allowed, strict_preparable_iff _ _ _ positive allowed]
  exact assigned_strict m positive allowed

/-- Each single output that has a strict preparation at one rational retention has
strict preparations at infinitely many rational retentions. -/
theorem single_output_infinitely_many (X Z m : ℚ) (positive : 0 < m) (allowed : m ≤ 1)
    (preparable : PurePreparable 2 (X/m) Z) (strict : 0 < deficit (X/m) Z) :
    {t : ℚ | 0 < t ∧ t ≤ 1 ∧ PurePreparable 2 (X/t) Z ∧ 0 < deficit (X/t) Z}.Infinite := by
  by_cases vertical : X = 0
  · subst X
    apply (Set.Ioo_infinite (show (0 : ℚ) < 1 by norm_num)).mono
    intro t ht
    exact ⟨ht.1,ht.2.le,by simpa using preparable,by simpa using strict⟩
  · have existing := (strict_preparable_iff X Z m positive allowed).mp ⟨preparable,strict⟩
    apply (single_strict_infinite vertical existing).mono
    intro t ht
    change strictAttainable X Z t at ht
    exact ⟨ht.1,ht.2.1,(strict_preparable_iff X Z t ht.1 ht.2.1).mpr ht⟩

end D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64SharpRetention
