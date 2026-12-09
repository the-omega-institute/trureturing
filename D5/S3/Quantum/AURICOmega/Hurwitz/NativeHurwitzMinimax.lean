/- GID: D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=none
   digest: Native Hurwitz words have optimal half-fidelity error one quarter with exactly 32 signed optimal operators. -/

import D5.S3.Quantum.AURICOmega.HurwitzGateRelation
import Mathlib.Analysis.Quaternion
import Mathlib.Topology.Instances.Rat
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic

open scoped Quaternion
open D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (twoSided axisI axisJ axisK simultaneous_signs)

namespace D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzMinimax

/-- The eight axis units, eight positive-real Hurwitz units, and their negatives. -/
def unit (i : Fin 24) : ℍ[ℚ] :=
  if i.val < 8 then (![1,-1,axisI,-axisI,axisJ,-axisJ,axisK,-axisK] : Fin 8 → ℍ[ℚ]) (Fin.ofNat 8 i.val)
  else if i.val < 16 then HurwitzGateRelation.rotor (Fin.ofNat 8 i.val)
  else -HurwitzGateRelation.rotor (Fin.ofNat 8 i.val)

private instance : DecidableEq ℍ[ℚ] := fun a b =>
  decidable_of_iff (a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK)
    ⟨fun ⟨hr, hi, hj, hk⟩ => Quaternion.ext a b hr hi hj hk,
      fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem units_norm : ∀ i : Fin 24, Quaternion.normSq (unit i) = 1 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem units_closed : ∀ i j : Fin 24, ∃ k : Fin 24, unit i * unit j = unit k := by
  decide +kernel

private theorem units_exponent : ∀ i : Fin 24, (unit i)^12 = 1 := by decide +kernel

private theorem origin_fidelity : ∀ i : Fin 24,
    (unit i).re ^ 2 = 0 ∨ (unit i).re ^ 2 = 1/4 ∨ (unit i).re ^ 2 = 1 := by
  decide +kernel

private theorem units_conjugate : ∀ i : Fin 24, ∃ j : Fin 24, star (unit i) = unit j := by
  decide +kernel

def fidelity (u v x : ℍ[ℚ]) : ℚ :=
  (((star x * twoSided u v x).re) / Quaternion.normSq x)^2

private theorem native_gate_error_floor (i j : Fin 24) :
    (1/4 : ℚ) ≤ |fidelity (unit i) (unit j) 1 - 1/2| := by
  obtain ⟨k,hk⟩ := units_conjugate j
  obtain ⟨l,hl⟩ := units_closed i k
  have values := origin_fidelity l
  have identity : fidelity (unit i) (unit j) 1 = (unit l).re^2 := by
    simp [fidelity, twoSided, hk, hl]
  rw [identity]
  rcases values with h | h | h <;> rw [h] <;> norm_num

private theorem one_sided_fidelity {u x : ℍ[ℚ]} (hne : Quaternion.normSq x ≠ 0) :
    fidelity u 1 x = u.re^2 := by
  have scalar : (star x * (u * x)).re = u.re * Quaternion.normSq x := by
    obtain ⟨a,b,c,d⟩ := x
    obtain ⟨e,f,g,h⟩ := u
    simp [Quaternion.normSq_def']
    ring
  simp only [fidelity, twoSided, star_one, mul_one, scalar, mul_div_cancel_right₀ _ hne]

private theorem single_factor_attains :
    ∃ i : Fin 24, ∀ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 →
      |fidelity (unit i) 1 x - 1/2| = 1/4 := by
  refine ⟨8, fun x positive => ?_⟩
  rw [one_sided_fidelity positive]
  have realHalf : (unit 8).re = 1/2 := by decide +kernel
  rw [realHalf]
  norm_num

open HurwitzGateRelation (Gate Spin rotor left right action)
open HurwitzChiralParity (doubledRotor)

private theorem two_sided_comp (u₁ v₁ u₂ v₂ x : ℍ[ℚ]) :
    twoSided u₂ v₂ (twoSided u₁ v₁ x) = twoSided (u₂*u₁) (v₂*v₁) x := by
  simp only [twoSided, star_mul, mul_assoc]

private def gatePair (a b : Spin) : Gate :=
  ⟨8*a.val+b.val, by omega⟩

private theorem gatePair_left (a b : Spin) : left (gatePair a b) = a := by
  apply Fin.ext
  change (8*a.val+b.val)/8 = a.val
  omega

private theorem gatePair_right (a b : Spin) : right (gatePair a b) = b := by
  apply Fin.ext
  change (8*a.val+b.val)%8 = b.val
  omega

private theorem gate_at_pair (a b : Spin) : action (gatePair a b) = twoSided (rotor a) (rotor b) := by
  unfold action
  rw [gatePair_left, gatePair_right]

/-- List order puts the first-applied gate at the tail of the composition. -/
def wordAction : List Gate → ℍ[ℚ] → ℍ[ℚ]
  | [] => id
  | g :: w => action g ∘ wordAction w

theorem native_word_factors (w : List Gate) :
    ∃ i j : Fin 24, wordAction w = twoSided (unit i) (unit j) := by
  induction w with
  | nil =>
    refine ⟨0, 0, ?_⟩
    have one : unit 0 = 1 := by decide +kernel
    funext x
    simp [wordAction, one, twoSided]
  | cons g w ih =>
    obtain ⟨i,j,word⟩ := ih
    have repr (s : Spin) : ∃ k : Fin 24, rotor s = unit k := by
      refine ⟨⟨8+s.val, by omega⟩, ?_⟩
      have lo : ¬ 8 + s.val < 8 := by omega
      have hi : 8 + s.val < 16 := by omega
      have index : Fin.ofNat 8 (8+s.val) = s := by apply Fin.ext; change (8+s.val)%8 = s.val; omega
      simp only [unit, lo, ite_false, hi, ite_true, index]
    obtain ⟨a,ha⟩ := repr (left g)
    obtain ⟨b,hb⟩ := repr (right g)
    obtain ⟨k,hk⟩ := units_closed a i
    obtain ⟨l,hl⟩ := units_closed b j
    refine ⟨k,l,?_⟩
    funext x
    change action g (wordAction w x) = _
    rw [word]
    change twoSided (rotor (left g)) (rotor (right g)) (twoSided (unit i) (unit j) x) = _
    rw [ha,hb,two_sided_comp,hk,hl]

private theorem iterate_factors (u v : ℍ[ℚ]) (n : ℕ) (x : ℍ[ℚ]) :
    (twoSided u v)^[n] x = twoSided (u^n) (v^n) x := by
  induction n with
  | zero => simp [twoSided]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, two_sided_comp, pow_succ', pow_succ']

/-- All native words have order dividing twelve on the whole input space. -/
theorem native_word_twelfth (w : List Gate) : (wordAction w)^[12] = id := by
  obtain ⟨i,j,h⟩ := native_word_factors w
  funext x
  rw [h, iterate_factors, units_exponent, units_exponent]
  simp [twoSided]

private theorem half_rotor_two_steps :
    ∀ i : Fin 24, (unit i).re ^ 2 = 1/4 →
      ∃ a b : Spin, rotor b * rotor a = unit i := by decide +kernel

private theorem one_two_steps : ∃ a b : Spin, rotor b * rotor a = 1 := by
  exact ⟨0, 7, by decide +kernel⟩

/-- Every left one-sided half-real Hurwitz unit has a two-instruction native realization. -/
private theorem realize_left_half_rotor (i : Fin 24) (hi : (unit i).re ^ 2 = 1/4) :
    ∃ a b : Gate, wordAction [b,a] = twoSided (unit i) 1 := by
  obtain ⟨a,b,rot⟩ := half_rotor_two_steps i hi
  obtain ⟨c,d,one⟩ := one_two_steps
  refine ⟨gatePair a c, gatePair b d, ?_⟩
  funext x
  change action (gatePair b d) (action (gatePair a c) x) = _
  rw [gate_at_pair, gate_at_pair, two_sided_comp, rot, one]

/-- Every right one-sided half-real Hurwitz unit has a two-instruction native realization. -/
private theorem realize_right_half_rotor (i : Fin 24) (hi : (unit i).re ^ 2 = 1/4) :
    ∃ a b : Gate, wordAction [b,a] = twoSided 1 (unit i) := by
  obtain ⟨a,b,rot⟩ := half_rotor_two_steps i hi
  obtain ⟨c,d,one⟩ := one_two_steps
  refine ⟨gatePair c a, gatePair d b, ?_⟩
  funext x
  change action (gatePair d b) (action (gatePair c a) x) = _
  rw [gate_at_pair, gate_at_pair, two_sided_comp, rot, one]

private def phaseProbe (i : Fin 3) : ℍ[ℚ] :=
  ![⟨1, 1, 1, 1⟩, ⟨1, 0, 0, -1⟩, ⟨1, -1, -1, 1⟩] i

private def overlapNumerator (u v x : ℍ[ℚ]) : ℚ :=
  (star x * twoSided u v x).re

private theorem opposing_overlap_probes :
    ∀ i j : Fin 24, (unit i).re ^ 2 < 1 → (unit j).re ^ 2 < 1 →
      (∃ l : Fin 3, overlapNumerator (unit i) (unit j) (phaseProbe l) ≤ 0) ∧
      (∃ r : Fin 3, 0 ≤ overlapNumerator (unit i) (unit j) (phaseProbe r)) := by
  decide +kernel

private def realify (x : ℍ[ℚ]) : ℍ[ℝ] := ⟨x.re, x.imI, x.imJ, x.imK⟩

private theorem realify_mul (x y : ℍ[ℚ]) : realify (x*y) = realify x * realify y := by
  ext <;> simp [realify, sub_eq_add_neg]

private theorem realify_star (x : ℍ[ℚ]) : realify (star x) = star (realify x) := by
  ext <;> simp [realify]

private theorem realify_normSq (x : ℍ[ℚ]) : Quaternion.normSq (realify x) = ((Quaternion.normSq x : ℚ) : ℝ) := by
  simp [Quaternion.normSq_def', realify]

private def interpolate {R : Type*} [CommRing R] (x y : ℍ[R]) (t : R) : ℍ[R] :=
  (1-t) • x + t • y

private theorem realify_interpolate (x y : ℍ[ℚ]) (t : ℚ) :
    realify (interpolate x y t) = interpolate (realify x) (realify y) (t : ℝ) := by
  ext <;> simp [realify, interpolate]

private theorem phaseProbe_re : ∀ i : Fin 3, (phaseProbe i).re = 1 := by decide +kernel

private theorem overlap_cast (u v x : ℍ[ℚ]) :
    (overlapNumerator u v x : ℝ) = (star (realify x) * (realify u * realify x * star (realify v))).re := by
  change (realify (star x * (u * x * star v))).re = _
  rw [realify_mul, realify_mul, realify_mul, realify_star, realify_star]

/-- If neither factor is central, rational inputs can approach the maximal possible error, 1/2. -/
private theorem noncentral_approaches_half (i j : Fin 24) (hi : (unit i).re^2 < 1)
    (hj : (unit j).re^2 < 1) (ε : ℝ) (pos : 0 < ε) :
    ∃ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 ∧
      (1 : ℝ)/2 - ε < ((|fidelity (unit i) (unit j) x - 1/2| : ℚ) : ℝ) := by
  obtain ⟨⟨l, hl⟩,⟨r, hr⟩⟩ := opposing_overlap_probes i j hi hj
  let X : ℝ → ℍ[ℝ] := interpolate (realify (phaseProbe l)) (realify (phaseProbe r))
  let F : ℝ → ℝ := fun t =>
    (star (X t) * (realify (unit i) * X t * star (realify (unit j)))).re
  have hx : Continuous X := by
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hf : Continuous F := Quaternion.continuous_re.comp
    (hx.star.mul ((continuous_const.mul hx).mul continuous_const))
  have atZero : X 0 = realify (phaseProbe l) := by simp [X, interpolate]
  have atOne : X 1 = realify (phaseProbe r) := by simp [X, interpolate]
  have leftNonpos : F 0 ≤ 0 := by
    simpa only [F, atZero, ← overlap_cast, Rat.cast_nonpos] using hl
  have rightNonneg : 0 ≤ F 1 := by
    simpa only [F, atOne, ← overlap_cast, Rat.cast_nonneg] using hr
  obtain ⟨t,_,root⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F 0) (F 1) from ⟨leftNonpos,rightNonneg⟩)
  have realPart (v : ℝ) : (X v).re = 1 := by
    simp [X, interpolate, realify, phaseProbe_re]
  have nonzero (v : ℝ) : Quaternion.normSq (X v) ≠ 0 := by
    rw [Quaternion.normSq_ne_zero]
    intro zero
    have h := realPart v
    rw [zero] at h
    norm_num at h
  let error : ℝ → ℝ := fun v => |(F v / Quaternion.normSq (X v))^2 - 1/2|
  have continuousError : Continuous error :=
    ((hf.div (Quaternion.continuous_normSq.comp hx) nonzero).pow 2 |>.sub continuous_const).abs
  have atRoot : error t = 1/2 := by simp [error, root, abs_of_nonpos]
  have near : t ∈ {u | (1 : ℝ)/2 - ε < error u} := by
    change (1 : ℝ)/2 - ε < error t
    rw [atRoot]
    linarith
  obtain ⟨_, qNear, ⟨q,rfl⟩⟩ :=
    ((Rat.denseRange_cast : DenseRange (fun q : ℚ => (q : ℝ))).inter_open_nonempty
      _ (isOpen_lt continuous_const continuousError) ⟨t, near⟩)
  let x := interpolate (phaseProbe l) (phaseProbe r) q
  have hxq : realify x = X q := realify_interpolate _ _ _
  refine ⟨x, ?_, ?_⟩
  · intro zero
    have contradiction := nonzero (q : ℝ)
    rw [← hxq, realify_normSq, zero, Rat.cast_zero] at contradiction
    exact contradiction rfl
  · change (1 : ℝ)/2 - ε < error (q : ℝ) at qNear
    have phase : F (q : ℝ) = (overlapNumerator (unit i) (unit j) x : ℝ) := by
      simp only [F, ← hxq, overlap_cast]
    have norm : Quaternion.normSq (X (q : ℝ)) = ((Quaternion.normSq x : ℚ) : ℝ) := by
      rw [← hxq, realify_normSq]
    have castError : ((|fidelity (unit i) (unit j) x - 1/2| : ℚ) : ℝ) = error (q : ℝ) := by
      change ((|((overlapNumerator (unit i) (unit j) x) / Quaternion.normSq x)^2 - 1/2| : ℚ) : ℝ) = _
      rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_pow, Rat.cast_div, Rat.cast_div]
      rw [show error (q : ℝ) = |(F (q : ℝ) / Quaternion.normSq (X (q : ℝ)))^2 - 1/2| from rfl]
      rw [phase, norm]
      norm_num
    rw [← castError] at qNear
    exact qNear

private theorem right_sided_fidelity {v x : ℍ[ℚ]} (hne : Quaternion.normSq x ≠ 0) :
    fidelity 1 v x = v.re^2 := by
  have scalar : (star x * (x * star v)).re = v.re * Quaternion.normSq x := by
    obtain ⟨a,b,c,d⟩ := x
    obtain ⟨e,f,g,h⟩ := v
    simp [Quaternion.normSq_def']
    ring
  simp only [fidelity, twoSided, one_mul, scalar, mul_div_cancel_right₀ _ hne]

private theorem fidelity_signs (u v x : ℍ[ℚ]) :
    fidelity (-u) v x = fidelity u v x ∧ fidelity u (-v) x = fidelity u v x := by
  have left : twoSided (-u) v x = -(twoSided u v x) := by
    simp only [twoSided, neg_mul]
  have right : twoSided u (-v) x = -(twoSided u v x) := by
    simp only [twoSided, star_neg, mul_neg]
  simp only [fidelity, left, right, mul_neg, QuaternionAlgebra.re_neg, neg_div, neg_sq, and_self]

private theorem unit_error_upper (i j : Fin 24) (x : ℍ[ℚ]) (hx : Quaternion.normSq x ≠ 0) :
    |fidelity (unit i) (unit j) x - 1/2| ≤ 1/2 := by
  let y := star x * twoSided (unit i) (unit j) x
  have yNorm : Quaternion.normSq y = (Quaternion.normSq x)^2 := by
    simp [y, twoSided, map_mul, Quaternion.normSq_star, units_norm, pow_two]
  have coor : y.re^2 ≤ (Quaternion.normSq x)^2 := by
    rw [← yNorm, Quaternion.normSq_def']
    nlinarith [sq_nonneg y.imI, sq_nonneg y.imJ, sq_nonneg y.imK]
  have upper : fidelity (unit i) (unit j) x ≤ 1 := by
    change (y.re / Quaternion.normSq x)^2 ≤ 1
    rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero hx), one_mul]
    exact coor
  have lower : 0 ≤ fidelity (unit i) (unit j) x := sq_nonneg _
  rw [abs_le]
  constructor <;> linarith

private theorem unit_central_cases :
    ∀ i : Fin 24, (unit i).re^2 < 1 ∨ unit i = 1 ∨ unit i = -1 := by decide +kernel

/-- Uniform error exactly one quarter characterizes the one-sided half-real factors. -/
private theorem unit_pair_optimal_iff (i j : Fin 24) :
    (∀ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 →
       |fidelity (unit i) (unit j) x - 1/2| ≤ 1/4) ↔
    ((unit i).re^2 = 1/4 ∧ (unit j = 1 ∨ unit j = -1)) ∨
      ((unit j).re^2 = 1/4 ∧ (unit i = 1 ∨ unit i = -1)) := by
  have leftCase (u : ℍ[ℚ]) (h : u.re^2 = 0 ∨ u.re^2 = 1/4 ∨ u.re^2 = 1) :
      (∀ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 → |fidelity u 1 x - 1/2| ≤ 1/4) ↔
        u.re^2 = 1/4 := by
    constructor
    · intro H
      have h1 := H 1 (by simp)
      rw [one_sided_fidelity (by simp)] at h1
      rcases h with h | h | h
      · rw [h] at h1
        norm_num at h1
      · exact h
      · rw [h] at h1
        norm_num at h1
    · intro half x hx
      rw [one_sided_fidelity hx, half]
      norm_num
  have rightCase (v : ℍ[ℚ]) (h : v.re^2 = 0 ∨ v.re^2 = 1/4 ∨ v.re^2 = 1) :
      (∀ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 → |fidelity 1 v x - 1/2| ≤ 1/4) ↔
        v.re^2 = 1/4 := by
    have equal : (∀ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 → |fidelity 1 v x - 1/2| ≤ 1/4) ↔
        ∀ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 → |fidelity v 1 x - 1/2| ≤ 1/4 := by
      constructor <;> intro H x hx <;> specialize H x hx
      · rwa [right_sided_fidelity hx, ← one_sided_fidelity (u := v) hx] at H
      · rwa [one_sided_fidelity hx, ← right_sided_fidelity (v := v) hx] at H
    exact equal.trans (leftCase v h)
  constructor
  · intro H
    rcases unit_central_cases j with jn | jp | jm
    · rcases unit_central_cases i with inon | ip | im
      · obtain ⟨x,hx,hnear⟩ := noncentral_approaches_half i j inon jn (1/8) (by norm_num)
        have le := (Rat.cast_le (K := ℝ)).mpr (H x hx)
        norm_num only [Rat.cast_div, Rat.cast_ofNat] at le
        linarith
      · refine Or.inr ⟨(rightCase _ (origin_fidelity j)).mp ?_, Or.inl ip⟩
        simpa only [ip] using H
      · refine Or.inr ⟨(rightCase _ (origin_fidelity j)).mp ?_, Or.inr im⟩
        simpa only [im, (fidelity_signs 1 _ _).1] using H
    · refine Or.inl ⟨(leftCase _ (origin_fidelity i)).mp ?_, Or.inl jp⟩
      simpa only [jp] using H
    · refine Or.inl ⟨(leftCase _ (origin_fidelity i)).mp ?_, Or.inr jm⟩
      simpa only [jm, (fidelity_signs _ 1 _).2] using H
  · rintro (⟨h,hc | hc⟩ | ⟨h,hc | hc⟩)
    · simpa only [hc] using (leftCase _ (origin_fidelity i)).mpr h
    · simpa only [hc, (fidelity_signs _ 1 _).2] using (leftCase _ (origin_fidelity i)).mpr h
    · simpa only [hc] using (rightCase _ (origin_fidelity j)).mpr h
    · simpa only [hc, (fidelity_signs 1 _ _).1] using (rightCase _ (origin_fidelity j)).mpr h

private theorem rotor_signed_re (a : Fin 8) : (rotor a).re = 1/2 := rfl

private theorem rotor_noncentral (a : Fin 8) : (rotor a).imJ ≠ 0 := by
  by_cases h : a.val / 2 % 2 = 0 <;> norm_num [rotor, doubledRotor, h]

private theorem rotor_injective : Function.Injective rotor := by
  intro a b h
  have hi : (a.val / 4 == 0) = (b.val / 4 == 0) := by
    have e := congrArg (fun q : ℍ[ℚ] => q.imI) h
    cases ha : (a.val / 4 == 0) <;> cases hb : (b.val / 4 == 0) <;>
      first | rfl | norm_num [rotor, doubledRotor, ha, hb] at e
  have hj : (a.val / 2 % 2 == 0) = (b.val / 2 % 2 == 0) := by
    have e := congrArg (fun q : ℍ[ℚ] => q.imJ) h
    cases ha : (a.val / 2 % 2 == 0) <;> cases hb : (b.val / 2 % 2 == 0) <;>
      first | rfl | norm_num [rotor, doubledRotor, ha, hb] at e
  have hk : (a.val % 2 == 0) = (b.val % 2 == 0) := by
    have e := congrArg (fun q : ℍ[ℚ] => q.imK) h
    cases ha : (a.val % 2 == 0) <;> cases hb : (b.val % 2 == 0) <;>
      first | rfl | norm_num [rotor, doubledRotor, ha, hb] at e
  have h1 : (a.val / 4 = 0) = (b.val / 4 = 0) := by
    simpa using congrArg (fun c : Bool => c = true) hi
  have h2 : (a.val / 2 % 2 = 0) = (b.val / 2 % 2 = 0) := by
    simpa using congrArg (fun c : Bool => c = true) hj
  have h3 : (a.val % 2 = 0) = (b.val % 2 = 0) := by
    simpa using congrArg (fun c : Bool => c = true) hk
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  have eq1 : a.val / 4 = b.val / 4 := by
    by_cases bit : a.val / 4 = 0
    · have bit' := h1 ▸ bit
      omega
    · have bit' : b.val / 4 ≠ 0 := fun zero => bit (Eq.mpr h1 zero)
      omega
  have eq2 : a.val / 2 % 2 = b.val / 2 % 2 := by
    by_cases bit : a.val / 2 % 2 = 0
    · have bit' := h2 ▸ bit
      omega
    · have bit' : b.val / 2 % 2 ≠ 0 := fun zero => bit (Eq.mpr h2 zero)
      omega
  have eq3 : a.val % 2 = b.val % 2 := by
    by_cases bit : a.val % 2 = 0
    · have bit' := h3 ▸ bit
      omega
    · have bit' : b.val % 2 ≠ 0 := fun zero => bit (Eq.mpr h3 zero)
      omega
  omega

private theorem left_right_separate (u v : ℍ[ℚ]) (noncentral : u.imJ ≠ 0)
    (equal : ∀ x : ℍ[ℚ], u*x = x*v) : False := by
  have same : u = v := by simpa using equal 1
  have k := congrArg (fun q : ℍ[ℚ] => q.imK) (equal axisI)
  rw [← same] at k
  apply noncentral
  simp [axisI] at k
  linarith

private def signedRotor (a : Fin 16) : ℍ[ℚ] :=
  if a.val < 8 then rotor (Fin.ofNat 8 a.val) else -rotor (Fin.ofNat 8 a.val)

private theorem signedRotor_noncentral (a : Fin 16) : (signedRotor a).imJ ≠ 0 := by
  by_cases h : a.val < 8 <;> simp [signedRotor, h, rotor_noncentral]

private theorem signedRotor_injective : Function.Injective signedRotor := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  by_cases sa : a.val < 8 <;> by_cases sb : b.val < 8
  · have base : rotor (Fin.ofNat 8 a.val) = rotor (Fin.ofNat 8 b.val) := by
      simpa [signedRotor, sa, sb] using h
    have indices := rotor_injective base
    have eq := congrArg (fun i : Fin 8 => i.val) indices
    simp only [Fin.val_ofNat] at eq
    apply Fin.ext
    omega
  · have re := congrArg (fun x : ℍ[ℚ] => x.re) h
    norm_num [signedRotor,sa,sb,rotor_signed_re] at re
  · have re := congrArg (fun x : ℍ[ℚ] => x.re) h
    norm_num [signedRotor,sa,sb,rotor_signed_re] at re
  · have base : rotor (Fin.ofNat 8 a.val) = rotor (Fin.ofNat 8 b.val) := by
      simpa [signedRotor, sa, sb] using h
    have eq := congrArg (fun i : Fin 8 => i.val) (rotor_injective base)
    simp only [Fin.val_ofNat] at eq
    apply Fin.ext
    omega

private theorem signedRotor_projective {a b : Fin 16}
    (h : signedRotor a = -(signedRotor b)) : Fin.ofNat 8 a.val = Fin.ofNat 8 b.val := by
  by_cases sa : a.val < 8 <;> by_cases sb : b.val < 8
  · have re := congrArg (fun x : ℍ[ℚ] => x.re) h
    norm_num [signedRotor,sa,sb,rotor_signed_re] at re
  · apply rotor_injective
    simpa [signedRotor, sa, sb] using h
  · apply rotor_injective
    simpa [signedRotor, sa, sb] using h
  · have re := congrArg (fun x : ℍ[ℚ] => x.re) h
    norm_num [signedRotor,sa,sb,rotor_signed_re] at re

private def slot (i : Fin 16) : Fin 24 := ⟨8 + i.val, by omega⟩

private theorem unit_slot (a : Fin 16) : unit (slot a) = signedRotor a := by
  have notAxis : ¬ (slot a).val < 8 := by simp [slot]
  have index : Fin.ofNat 8 (slot a).val = Fin.ofNat 8 a.val := by
    apply Fin.ext
    simp [slot]
  by_cases h : a.val < 8
  · have pos : (slot a).val < 16 := by dsimp [slot]; omega
    simp only [unit, notAxis, ite_false, pos, ite_true, index, signedRotor, h]
  · have neg : ¬ (slot a).val < 16 := by dsimp [slot]; omega
    simp only [unit, notAxis, ite_false, neg, index, signedRotor, h]

/-- First the sixteen left multipliers, then the sixteen right multipliers. -/
def optimalOperator (i : Fin 2 × Fin 16) : ℍ[ℚ] → ℍ[ℚ] :=
  let rotor := unit (slot i.2)
  if i.1 = 0 then twoSided rotor 1 else twoSided 1 rotor

private theorem operator_left {i : Fin 2 × Fin 16} (side : i.1 = 0) (x : ℍ[ℚ]) :
    optimalOperator i x = signedRotor i.2 * x := by
  simp [optimalOperator, side, unit_slot, twoSided]

private theorem operator_right {i : Fin 2 × Fin 16} (side : i.1 ≠ 0) (x : ℍ[ℚ]) :
    optimalOperator i x = x * star (signedRotor i.2) := by
  simp [optimalOperator, side, unit_slot, twoSided]

private theorem side_eq_of_nonzero {a b : Fin 2} (ha : a ≠ 0) (hb : b ≠ 0) :
    a = b := by
  have va : a.val ≠ 0 := fun h => ha (Fin.ext h)
  have vb : b.val ≠ 0 := fun h => hb (Fin.ext h)
  exact Fin.ext (by omega)

theorem optimal_operators_distinct : Function.Injective optimalOperator := by
  intro i j equal
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
  · have same : signedRotor i.2 = signedRotor j.2 := by
      simpa [operator_left hi, operator_left hj] using congrFun equal 1
    exact Prod.ext (hi.trans hj.symm) (signedRotor_injective same)
  · exact (left_right_separate _ _ (signedRotor_noncentral i.2) fun x => by
      simpa [operator_left hi, operator_right hj] using congrFun equal x).elim
  · exact (left_right_separate _ _ (signedRotor_noncentral j.2) fun x => by
      simpa [operator_right hi, operator_left hj] using congrFun equal.symm x).elim
  · have same : star (signedRotor i.2) = star (signedRotor j.2) := by
      simpa [operator_right hi, operator_right hj] using congrFun equal 1
    exact Prod.ext (side_eq_of_nonzero hi hj) (signedRotor_injective (star_injective same))

def projectiveClass (i : Fin 2 × Fin 16) : Fin 2 × Fin 8 :=
  (i.1, Fin.ofNat 8 i.2.val)

private theorem opposite_operator_class {i j : Fin 2 × Fin 16}
    (opposite : ∀ x, optimalOperator i x = -(optimalOperator j x)) :
    projectiveClass i = projectiveClass j := by
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
  · have same : signedRotor i.2 = -signedRotor j.2 := by
      simpa [operator_left hi, operator_left hj] using opposite 1
    exact Prod.ext (hi.trans hj.symm) (signedRotor_projective same)
  · exact (left_right_separate _ (-star (signedRotor j.2)) (signedRotor_noncentral i.2) fun x => by
      simpa only [operator_left hi, operator_right hj, mul_neg] using opposite x).elim
  · have reversed (x : ℍ[ℚ]) : optimalOperator j x = -(optimalOperator i x) := by
      rw [opposite x, neg_neg]
    exact (left_right_separate _ (-star (signedRotor i.2)) (signedRotor_noncentral j.2) fun x => by
      simpa only [operator_left hj, operator_right hi, mul_neg] using reversed x).elim
  · have same : star (signedRotor i.2) = -(star (signedRotor j.2)) := by
      simpa [operator_right hi, operator_right hj] using opposite 1
    have signed : signedRotor i.2 = -signedRotor j.2 := by
      simpa using congrArg star same
    exact Prod.ext (side_eq_of_nonzero hi hj) (signedRotor_projective signed)

/-- The sixteen projective classes identify exactly the opposite lifts. -/
theorem projective_operator_iff (i j : Fin 2 × Fin 16) :
    ((∀ x, optimalOperator i x = optimalOperator j x) ∨
      (∀ x, optimalOperator i x = -(optimalOperator j x))) ↔
    projectiveClass i = projectiveClass j := by
  constructor
  · rintro (same | opposite)
    · exact congrArg projectiveClass (optimal_operators_distinct (funext same))
    · exact opposite_operator_class opposite
  · rintro eq
    obtain ⟨si,a⟩ := i
    obtain ⟨sj,b⟩ := j
    have hs : si = sj := congrArg Prod.fst eq
    subst sj
    have hn : Fin.ofNat 8 a.val = Fin.ofNat 8 b.val := congrArg Prod.snd eq
    have hv : a.val % 8 = b.val % 8 := congrArg Fin.val hn
    by_cases halves : (a.val < 8) = (b.val < 8)
    · have same : a = b := Fin.ext (by
        have av := a.isLt
        have bv := b.isLt
        have together := Iff.of_eq halves
        omega)
      subst b
      exact .inl fun _ => rfl
    · have signed : signedRotor a = -signedRotor b := by
        unfold signedRotor
        by_cases ha : a.val < 8
        · have hb : ¬b.val < 8 := fun hb => halves (Eq.propIntro (fun _ => hb) (fun _ => ha))
          rw [ite_eq_left ha, ite_eq_right hb, neg_neg, hn]
        · have hb : b.val < 8 := by
            by_contra hb
            exact halves (Eq.propIntro (fun impossible => (ha impossible).elim)
              (fun impossible => (hb impossible).elim))
          rw [ite_eq_right ha, ite_eq_left hb, hn]
      refine .inr fun x => ?_
      by_cases side : si = 0
      · rw [operator_left (i := (si,a)) side, operator_left (i := (si,b)) side, signed, neg_mul]
      · rw [operator_right (i := (si,a)) side, operator_right (i := (si,b)) side, signed,
          star_neg, mul_neg]

private def sample (i : Fin 4) : ℍ[ℚ] := ![1, axisI, axisJ, axisK] i

private theorem slot_half : ∀ i : Fin 16, (unit (slot i)).re^2 = 1/4 := by decide +kernel

private theorem half_slots : ∀ i : Fin 24, (unit i).re^2 = 1/4 → ∃ k, slot k = i := by
  decide +kernel

private theorem half_neg : ∀ i : Fin 24, (unit i).re^2 = 1/4 →
    ∃ k : Fin 16, unit (slot k) = -unit i := by
  decide +kernel

def operatorFidelity (f : ℍ[ℚ] → ℍ[ℚ]) (x : ℍ[ℚ]) : ℚ :=
  (((star x * f x).re) / Quaternion.normSq x)^2

theorem optimal_native_operators (f : ℍ[ℚ] → ℍ[ℚ]) :
    ((∃ word, wordAction word = f) ∧
      ∀ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 → |operatorFidelity f x - 1/2| ≤ 1/4) ↔
       ∃ i : Fin 2 × Fin 16, optimalOperator i = f := by
  constructor
  · rintro ⟨⟨word,rfl⟩, optimal⟩
    obtain ⟨i,j,wordEq⟩ := native_word_factors word
    rw [wordEq] at optimal
    change (∀ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 → |fidelity (unit i) (unit j) x - 1/2| ≤ 1/4) at optimal
    rcases (unit_pair_optimal_iff i j).mp optimal with ⟨half, central | central⟩ | ⟨half, central | central⟩
    · obtain ⟨k,rfl⟩ := half_slots i half
      exact ⟨(0,k), by rw [wordEq,central]; simp [optimalOperator,slot]⟩
    · obtain ⟨k,hk⟩ := half_neg i half
      refine ⟨(0,k),?_⟩
      rw [wordEq,central]
      change twoSided (unit (slot k)) 1 = twoSided (unit i) (-1)
      funext x
      rw [hk, ← simultaneous_signs (unit i) (-1) x, neg_neg]
    · obtain ⟨k,rfl⟩ := half_slots j half
      exact ⟨(1,k), by rw [wordEq,central]; simp [optimalOperator,slot]⟩
    · obtain ⟨k,hk⟩ := half_neg j half
      refine ⟨(1,k),?_⟩
      rw [wordEq,central]
      change twoSided 1 (unit (slot k)) = twoSided (-1) (unit j)
      funext x
      rw [hk, ← simultaneous_signs (-1) (unit j) x, neg_neg]
  · rintro ⟨⟨side,k⟩,rfl⟩
    have massOne : unit 0 = 1 := by decide +kernel
    fin_cases side
    · change (∃ word, wordAction word = twoSided (unit (slot k)) 1) ∧
          (∀ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 →
            |fidelity (unit (slot k)) 1 x - 1/2| ≤ 1/4)
      obtain ⟨a,b,word⟩ := realize_left_half_rotor _ (slot_half k)
      refine ⟨⟨[b,a],word⟩, ?_⟩
      rw [← massOne]
      exact (unit_pair_optimal_iff _ _).mpr (.inl ⟨slot_half k, .inl massOne⟩)
    · change (∃ word, wordAction word = twoSided 1 (unit (slot k))) ∧
          (∀ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 →
            |fidelity 1 (unit (slot k)) x - 1/2| ≤ 1/4)
      obtain ⟨a,b,word⟩ := realize_right_half_rotor _ (slot_half k)
      refine ⟨⟨[b,a],word⟩, ?_⟩
      rw [← massOne]
      exact (unit_pair_optimal_iff _ _).mpr (.inr ⟨slot_half k, .inl massOne⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem too_short :
    (∀ i : Fin 2 × Fin 16, ∃ k : Fin 4, optimalOperator i (sample k) ≠ sample k) ∧
      ∀ i : Fin 2 × Fin 16, ∀ g : Gate, ∃ k : Fin 4,
        optimalOperator i (sample k) ≠ action g (sample k) := by
  decide +kernel

theorem optimal_native_length_two (i : Fin 2 × Fin 16) :
    (∃ word : List Gate, word.length = 2 ∧ wordAction word = optimalOperator i) ∧
      ∀ word : List Gate, word.length < 2 → wordAction word ≠ optimalOperator i := by
  constructor
  · obtain ⟨side,k⟩ := i
    fin_cases side
    · obtain ⟨a,b,eq⟩ := realize_left_half_rotor (slot k) (slot_half k)
      exact ⟨[b,a], rfl, eq⟩
    · obtain ⟨a,b,eq⟩ := realize_right_half_rotor (slot k) (slot_half k)
      exact ⟨[b,a], rfl, eq⟩
  · intro word short equal
    cases word with
    | nil =>
      obtain ⟨k, distinct⟩ := too_short.1 i
      exact distinct (congrFun equal.symm _)
    | cons g tail =>
      cases tail with
      | nil =>
        obtain ⟨k, distinct⟩ := too_short.2 i g
        exact distinct (congrFun equal.symm _)
      | cons a tail => simp at short

/-- No nonzero rational input has exactly half fidelity, for any rational bilateral gate. -/
private theorem rational_fidelity_ne_half (u v x : ℍ[ℚ]) : fidelity u v x ≠ 1/2 := by
  intro h
  unfold fidelity at h
  have obstruction := congrArg (padicValRat 2) h
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have half : padicValRat 2 (1/2 : ℚ) = -1 := by
    rw [padicValRat.div (by decide) (by decide), padicValRat.one,
      show padicValRat 2 (2 : ℚ) = 1 from padicValRat.self (by decide : 1 < (2 : ℕ))]
    norm_num
  rw [padicValRat.pow, half] at obstruction
  omega

private def secondStepProbe (i : Fin 10) : ℍ[ℚ] :=
  ![1, axisI, axisJ, axisK, 1+axisI, 1+axisJ, 1+axisK,
    axisI+axisJ, axisI+axisK, axisJ+axisK] i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem detects_second_step :
    ∀ i j : Fin 24, ∃ k : Fin 10,
      overlapNumerator ((unit i)^2) ((unit j)^2) (secondStepProbe k) ≠ 0 := by
  decide +kernel

/-- Some rational input has nonzero signed overlap with the twice-applied native word. -/
theorem native_word_second_nonorthogonal (word : List Gate) :
    ∃ x : ℍ[ℚ], (star x * wordAction word (wordAction word x)).re ≠ 0 := by
  obtain ⟨i,j, factors⟩ := native_word_factors word
  obtain ⟨k,witness⟩ := detects_second_step i j
  refine ⟨secondStepProbe k, ?_⟩
  rw [factors,two_sided_comp]
  simpa only [overlapNumerator, pow_two] using witness


/-- Every native word has an input with error at least one quarter, and a native word
attains that bound on every nonzero rational input. -/
theorem native_minimax :
    (∀ (word : List Gate) (x : ℍ[ℚ]), operatorFidelity (wordAction word) x ≠ 1/2) ∧
    (∀ word : List Gate, (1/4 : ℚ) ≤ |operatorFidelity (wordAction word) 1 - 1/2|) ∧
    (∃ word : List Gate, ∀ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 →
      |operatorFidelity (wordAction word) x - 1/2| = 1/4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro word x
    obtain ⟨i,j,h⟩ := native_word_factors word
    rw [h]
    exact rational_fidelity_ne_half (unit i) (unit j) x
  · intro word
    obtain ⟨i,j,h⟩ := native_word_factors word
    rw [h]
    exact native_gate_error_floor i j
  · obtain ⟨i, attain⟩ := single_factor_attains
    have half : (unit i).re^2 = 1/4 := by
      have result := attain 1 (by simp)
      rw [one_sided_fidelity (by simp)] at result
      rcases origin_fidelity i with zero | half | full
      · rw [zero] at result
        norm_num at result
      · exact half
      · rw [full] at result
        norm_num at result
    obtain ⟨a,b,h⟩ := realize_left_half_rotor i half
    refine ⟨[b,a], fun x hx => ?_⟩
    rw [h]
    exact attain x hx

/-- For noncentral pairs, one half is the least upper bound of the errors on rational rays. -/
theorem noncentral_error_isLUB (i j : Fin 24) (hi : (unit i).re^2 < 1)
    (hj : (unit j).re^2 < 1) :
    IsLUB {e : ℝ | ∃ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 ∧
      e = ((|fidelity (unit i) (unit j) x - 1/2| : ℚ) : ℝ)} (1/2) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    have upper := (Rat.cast_le (K := ℝ)).mpr (unit_error_upper i j x hx)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using upper
  · intro b hb
    by_contra! smaller
    obtain ⟨x,hx,happrox⟩ := noncentral_approaches_half i j hi hj (1/2-b) (sub_pos.mpr smaller)
    have h := hb ⟨x,hx,rfl⟩
    linarith

end D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzMinimax
