/- GID: D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzMinimax
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=none
   digest: Native Hurwitz words have optimal half-fidelity error one quarter with exactly 32 signed optimal operators. -/

import D5.S3.Quantum.AURICOmega.HurwitzGateRelation
import D5.S3.Quantum.AURICOmega.Hurwitz.NativeHurwitzRealOverlap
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

private def overlapNumerator (u v x : ℍ[ℚ]) : ℚ :=
  (star x * twoSided u v x).re

private def realify (x : ℍ[ℚ]) : ℍ[ℝ] := ⟨x.re, x.imI, x.imJ, x.imK⟩

private theorem realify_mul (x y : ℍ[ℚ]) : realify (x*y) = realify x * realify y := by
  ext <;> simp [realify, sub_eq_add_neg]

private theorem realify_star (x : ℍ[ℚ]) : realify (star x) = star (realify x) := by
  ext <;> simp [realify]

private theorem realify_normSq (x : ℍ[ℚ]) : Quaternion.normSq (realify x) = ((Quaternion.normSq x : ℚ) : ℝ) := by
  simp [Quaternion.normSq_def', realify]

private theorem overlap_cast (u v x : ℍ[ℚ]) :
    (overlapNumerator u v x : ℝ) = (star (realify x) * (realify u * realify x * star (realify v))).re := by
  change (realify (star x * (u * x * star v))).re = _
  rw [realify_mul, realify_mul, realify_mul, realify_star, realify_star]

private theorem realify_dense : DenseRange realify := by
  let toQ : (Fin 4 → ℝ) → ℍ[ℝ] :=
    Quaternion.linearIsometryEquivTuple.symm ∘ WithLp.toLp 2
  have dense : DenseRange (Pi.map fun _ : Fin 4 => (fun q : ℚ => (q : ℝ))) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have surj : Function.Surjective toQ :=
    Quaternion.linearIsometryEquivTuple.symm.surjective.comp (WithLp.equiv 2 (Fin 4 → ℝ)).symm.surjective
  have cont : Continuous toQ :=
    Quaternion.linearIsometryEquivTuple.symm.continuous.comp (PiLp.continuous_toLp 2 _)
  intro q
  apply closure_mono ?_ ((surj.denseRange.comp dense cont) q)
  rintro _ ⟨v,rfl⟩
  exact ⟨⟨v 0,v 1,v 2,v 3⟩,rfl⟩

private def realUnit (i : Fin 24) : unitary ℍ[ℝ] :=
  ⟨realify (unit i), Unitary.mem_iff.mpr (by
    have norm : Quaternion.normSq (realify (unit i)) = 1 := by rw [realify_normSq,units_norm]; norm_num
    exact ⟨by rw [Quaternion.star_mul_self,norm,Quaternion.coe_one],
      by rw [Quaternion.self_mul_star,norm,Quaternion.coe_one]⟩)⟩

private theorem noncentral_quarter (i : Fin 24) (hi : (unit i).re^2 < 1) :
    ((realUnit i : ℍ[ℝ]).re)^2 ≤ 1/4 := by
  change (((unit i).re : ℚ) : ℝ)^2 ≤ 1/4
  have bound : (unit i).re^2 ≤ 1/4 := by
    rcases origin_fidelity i with h | h | h <;> linarith
  have castBound : ((((unit i).re)^2 : ℚ) : ℝ) ≤ ((1/4 : ℚ) : ℝ) := by
    exact_mod_cast bound
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using castBound

private theorem real_zero_overlap (i j : Fin 24) (hi : (unit i).re^2 < 1)
    (hj : (unit j).re^2 < 1) :
    ∃ x : unitary ℍ[ℝ], (star (x : ℍ[ℝ]) * (realify (unit i) * x * star (realify (unit j)))).re = 0 := by
  let a := (realUnit i : ℍ[ℝ]).re
  let b := (realUnit j : ℍ[ℝ]).re
  have ha : a^2 ≤ 1/4 := noncentral_quarter i hi
  have hb : b^2 ≤ 1/4 := noncentral_quarter j hj
  have absa : |a| ≤ 1/2 := by rw [abs_le]; constructor <;> nlinarith
  have absb : |b| ≤ 1/2 := by rw [abs_le]; constructor <;> nlinarith
  have center : |a*b| ≤ 1/4 := by
    rw [abs_mul]
    nlinarith [mul_le_mul absa absb (abs_nonneg b) (by norm_num : (0:ℝ) ≤ 1/2)]
  have la : Real.sqrt (3/4) ≤ Real.sqrt (1-a^2) := Real.sqrt_le_sqrt (by linarith)
  have lb : Real.sqrt (3/4) ≤ Real.sqrt (1-b^2) := Real.sqrt_le_sqrt (by linarith)
  have radius : (3/4 : ℝ) ≤ Real.sqrt (1-a^2) * Real.sqrt (1-b^2) := by
    have h := mul_le_mul la lb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← pow_two, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4)] at h
    exact h
  have witness : (0:ℝ) ∈ Set.range (fun x : unitary ℍ[ℝ] =>
      (star (x : ℍ[ℝ]) * (realUnit i : ℍ[ℝ]) * x * star (realUnit j : ℍ[ℝ])).re) := by
    rw [NativeHurwitzRealOverlap.signed_overlap_interval]
    change a*b-Real.sqrt (1-a^2)*Real.sqrt (1-b^2) ≤ 0 ∧
      0 ≤ a*b+Real.sqrt (1-a^2)*Real.sqrt (1-b^2)
    rw [abs_le] at center
    constructor <;> linarith
  obtain ⟨x, hx⟩ := witness
  change (star (x : ℍ[ℝ]) * realify (unit i) * x * star (realify (unit j))).re = 0 at hx
  exact ⟨x,by simpa only [mul_assoc] using hx⟩

/-- If both factors are noncentral, the real overlap interval contains zero.
Density of rational inputs gives approximate equality in the error bound. -/
private theorem noncentral_approaches_half (i j : Fin 24) (hi : (unit i).re^2 < 1)
    (hj : (unit j).re^2 < 1) (ε : ℝ) (pos : 0 < ε) :
    ∃ x : ℍ[ℚ], Quaternion.normSq x ≠ 0 ∧
      (1 : ℝ)/2 - ε < ((|fidelity (unit i) (unit j) x - 1/2| : ℚ) : ℝ) := by
  obtain ⟨z, hz⟩ := real_zero_overlap i j hi hj
  let F (x : ℍ[ℝ]) := (star x * (realify (unit i)*x*star (realify (unit j)))).re
  have hF : Continuous F := Quaternion.continuous_re.comp
    (continuous_id.star.mul ((continuous_const.mul continuous_id).mul continuous_const))
  let near := {x : ℍ[ℝ] | (F x)^2 < ε * (Quaternion.normSq x)^2}
  have openNear : IsOpen near :=
    isOpen_lt (hF.pow 2) (continuous_const.mul (Quaternion.continuous_normSq.pow 2))
  have normZ : Quaternion.normSq (z : ℍ[ℝ]) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, CStarRing.norm_coe_unitary, mul_one]
  have witness : (z : ℍ[ℝ]) ∈ near := by
    change (F z)^2 < ε * (Quaternion.normSq (z : ℍ[ℝ]))^2
    have fz : F z = 0 := hz
    rw [fz,normZ]
    simpa using pos
  obtain ⟨_, close, ⟨x,rfl⟩⟩ := realify_dense.inter_open_nonempty near openNear ⟨z,witness⟩
  have estimate : (overlapNumerator (unit i) (unit j) x : ℝ)^2 <
      ε * ((Quaternion.normSq x : ℚ) : ℝ)^2 := by
    change (F (realify x))^2 < ε * (Quaternion.normSq (realify x))^2 at close
    simpa only [F, ← overlap_cast, realify_normSq] using close
  have nonzero : Quaternion.normSq x ≠ 0 := by
    intro zero
    rw [zero,Rat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at estimate
    exact (sq_nonneg _).not_gt estimate
  refine ⟨x,nonzero,?_⟩
  have hv : (fidelity (unit i) (unit j) x : ℝ) < ε := by
    change (((overlapNumerator (unit i) (unit j) x / Quaternion.normSq x)^2 : ℚ) : ℝ) < ε
    rw [Rat.cast_pow,Rat.cast_div,div_pow,div_lt_iff₀ (sq_pos_of_ne_zero (by exact_mod_cast nonzero))]
    exact estimate
  rw [Rat.cast_abs,Rat.cast_sub]
  norm_num
  have h := neg_le_abs ((fidelity (unit i) (unit j) x : ℝ) - 1/2)
  linarith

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

private theorem slot_half : ∀ i : Fin 16, (unit (slot i)).re^2 = 1/4 := by decide +kernel

private theorem half_slots : ∀ i : Fin 24, (unit i).re^2 = 1/4 → ∃ k, slot k = i := by
  decide +kernel

private theorem half_neg : ∀ i : Fin 24, (unit i).re^2 = 1/4 →
    ∃ k : Fin 16, unit (slot k) = -unit i := by
  decide +kernel

private def rotorSign (s : Bool) : ℚ := if s then 1 else -1

private def rotorCode (s t u : Bool) : Spin :=
  ⟨(if s then 0 else 4) + (if t then 0 else 2) + (if u then 0 else 1), by
    cases s <;> cases t <;> cases u <;> decide⟩

private theorem rotor_code (s t u : Bool) :
    rotor (rotorCode s t u) = ⟨1/2, rotorSign s/2, rotorSign t/2, rotorSign u/2⟩ := by
  have si : (rotorCode s t u).val / 4 == 0 ↔ s = true := by
    cases s <;> cases t <;> cases u <;> decide
  have sj : ((rotorCode s t u).val / 2 % 2 == 0) = t := by
    cases s <;> cases t <;> cases u <;> decide
  have sk : ((rotorCode s t u).val % 2 == 0) = u := by
    cases s <;> cases t <;> cases u <;> decide
  have si' : ((rotorCode s t u).val / 4 == 0) = s := Bool.eq_iff_iff.mpr si
  simp only [rotor, si', sj, sk]
  cases s <;> cases t <;> cases u <;> rfl

private theorem rotor_bits (i : Spin) :
    rotor i = ⟨1/2, rotorSign (i.val / 4 == 0)/2,
      rotorSign (i.val / 2 % 2 == 0)/2, rotorSign (i.val % 2 == 0)/2⟩ := by
  have local_eq (s t u : Bool) :
      (⟨((doubledRotor s t u).re : ℚ)/2, ((doubledRotor s t u).imI : ℚ)/2,
        ((doubledRotor s t u).imJ : ℚ)/2, ((doubledRotor s t u).imK : ℚ)/2⟩ : ℍ[ℚ]) =
        ⟨1/2, rotorSign s/2, rotorSign t/2, rotorSign u/2⟩ := by
    cases s <;> cases t <;> cases u <;> rfl
  exact local_eq _ _ _

private theorem sign_sq (s : Bool) : rotorSign s^2 = 1 := by cases s <;> norm_num [rotorSign]
private theorem sign_not (s : Bool) : rotorSign (!s) = -rotorSign s := by cases s <;> norm_num [rotorSign]
private theorem sign_beq (s t : Bool) : rotorSign (s == t) = rotorSign s * rotorSign t := by
  cases s <;> cases t <;> norm_num [rotorSign]

/-- Two alternating signed spin rotors multiply to the prescribed positive lift. -/
private theorem positive_lift_is_product (i : Spin) : ∃ a b : Spin, rotor b * rotor a = rotor i := by
  let x := i.val / 4 == 0
  let y := i.val / 2 % 2 == 0
  let z := i.val % 2 == 0
  refine ⟨rotorCode x (x == z) (!(x == y)), rotorCode x (!(x == z)) (x == y), ?_⟩
  rw [rotor_code,rotor_code,rotor_bits i]
  change _ = (⟨1/2,rotorSign x/2,rotorSign y/2,rotorSign z/2⟩ : ℍ[ℚ])
  simp only [sign_not,sign_beq]
  have hx := sign_sq x
  have hy := sign_sq y
  have hz := sign_sq z
  have xy : (rotorSign x * rotorSign y)^2 = 1 := by rw [mul_pow,hx,hy,mul_one]
  have xz : (rotorSign x * rotorSign z)^2 = 1 := by rw [mul_pow,hx,hz,mul_one]
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
  · simp
    nlinarith
  · simp
    ring
  · simp
    nlinarith [show rotorSign x^2 * rotorSign y = rotorSign y by rw [hx,one_mul]]
  · simp
    nlinarith [show rotorSign x^2 * rotorSign z = rotorSign z by rw [hx,one_mul]]

private theorem negative_lift_is_product (i : Spin) : ∃ a b : Spin, rotor b * rotor a = -rotor i := by
  let x := i.val / 4 == 0
  let y := i.val / 2 % 2 == 0
  let z := i.val % 2 == 0
  let k := rotorCode (!x) (!y) (!z)
  refine ⟨k,k,?_⟩
  rw [rotor_code (!x) (!y) (!z), rotor_bits i]
  change _ = -(⟨1/2,rotorSign x/2,rotorSign y/2,rotorSign z/2⟩ : ℍ[ℚ])
  simp only [sign_not]
  have hx := sign_sq x
  have hy := sign_sq y
  have hz := sign_sq z
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
  · simp
    nlinarith
  · simp
    ring
  · simp
    ring
  · simp
    ring

private theorem rotor_unit_norm (a : Spin) : Quaternion.normSq (rotor a) = 1 := by
  have upper : a.val < 8 := a.isLt
  have e : Fin.ofNat 8 a.val = a := by
    apply Fin.ext
    simp
  have u : unit (slot ⟨a.val, by omega⟩) = rotor a := by
    rw [unit_slot]
    change (if a.val < 8 then rotor (Fin.ofNat 8 a.val) else -rotor (Fin.ofNat 8 a.val)) = rotor a
    rw [ite_eq_left upper, e]
  rw [← u]
  exact units_norm _

private theorem half_rotor_two_steps (i : Fin 24) (hi : (unit i).re^2 = 1/4) :
    ∃ a b : Spin, rotor b * rotor a = unit i := by
  obtain ⟨k,rfl⟩ := half_slots i hi
  rw [unit_slot,signedRotor]
  by_cases h : k.val < 8
  · rw [ite_eq_left h]
    exact positive_lift_is_product _
  · rw [ite_eq_right h]
    exact negative_lift_is_product _

private theorem one_two_steps : ∃ a b : Spin, rotor b * rotor a = 1 := by
  let i : Spin := 0
  let x := i.val / 4 == 0
  let y := i.val / 2 % 2 == 0
  let z := i.val % 2 == 0
  let j := rotorCode (!x) (!y) (!z)
  have conjugate : rotor j = star (rotor i) := by
    rw [rotor_code (!x) (!y) (!z), rotor_bits i]
    change (⟨1/2,rotorSign (!x)/2,rotorSign (!y)/2,rotorSign (!z)/2⟩ : ℍ[ℚ]) =
      star ⟨1/2,rotorSign x/2,rotorSign y/2,rotorSign z/2⟩
    ext <;> simp [sign_not,neg_div]
  refine ⟨i,j,?_⟩
  rw [conjugate,Quaternion.star_mul_self,rotor_unit_norm,Quaternion.coe_one]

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

private theorem optimal_operator_ne_identity (i : Fin 2 × Fin 16) :
    optimalOperator i ≠ id := by
  intro equal
  have atOne := congrFun equal 1
  have noncentral := signedRotor_noncentral i.2
  by_cases side : i.1 = 0
  · rw [operator_left side, mul_one] at atOne
    exact noncentral (congrArg (fun q : ℍ[ℚ] => q.imJ) atOne)
  · rw [operator_right side, one_mul] at atOne
    have unstar : signedRotor i.2 = 1 := by simpa using congrArg star atOne
    exact noncentral (congrArg (fun q : ℍ[ℚ] => q.imJ) unstar)

private theorem optimal_operator_ne_native (i : Fin 2 × Fin 16) (g : Gate) :
    optimalOperator i ≠ action g := by
  intro equal
  let a := rotor (left g)
  let b := rotor (right g)
  let u := signedRotor i.2
  have anorm : star a * a = 1 := by
    rw [Quaternion.star_mul_self, rotor_unit_norm (left g)]
    norm_num
  have bnorm : star b * b = 1 := by
    rw [Quaternion.star_mul_self, rotor_unit_norm (right g)]
    norm_num
  by_cases side : i.1 = 0
  · have reduced (x : ℍ[ℚ]) : (star a*u)*x = x*star b := by
      have e : u*x = a*x*star b := by
        simpa [operator_left side, action, twoSided, a,b,u] using congrFun equal x
      calc
        _ = star a*(u*x) := by rw [mul_assoc]
        _ = x*star b := by rw [e, ← mul_assoc, ← mul_assoc, anorm, one_mul]
    have same : star a * u = star b := by simpa using reduced 1
    have imaginary : (star b).imJ ≠ 0 := by
      simpa [b] using rotor_noncentral (right g)
    exact left_right_separate _ _ (same ▸ imaginary) reduced
  · have reduced (x : ℍ[ℚ]) : a*x = x*(star u*b) := by
      have e : x*star u = a*x*star b := by
        simpa [operator_right side, action, twoSided, a,b,u] using congrFun equal x
      calc
        _ = (a*x*star b)*b := by rw [mul_assoc (a*x), bnorm, mul_one]
        _ = _ := by rw [← e, mul_assoc]
    exact left_right_separate _ _ (rotor_noncentral (left g)) reduced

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
    | nil => exact optimal_operator_ne_identity i equal.symm
    | cons g tail =>
      cases tail with
      | nil => exact optimal_operator_ne_native i g (by simpa [wordAction] using equal.symm)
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

private theorem norm_one_real_neg_one {q : ℍ[ℚ]} (normalized : Quaternion.normSq q = 1)
    (real : q.re = -1) : q = -1 := by
  have length := normalized
  rw [Quaternion.normSq_def', real] at length
  have hi : q.imI = 0 := by nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK]
  have hj : q.imJ = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imK]
  have hk : q.imK = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ]
  ext <;> simp [real,hi,hj,hk]

/-- Some rational input has nonzero signed overlap with the twice-applied native word. -/
theorem native_word_second_nonorthogonal (word : List Gate) :
    ∃ x : ℍ[ℚ], (star x * wordAction word (wordAction word x)).re ≠ 0 := by
  by_contra! vanishes
  let F := wordAction word
  let Q (x : ℍ[ℚ]) := F (F x)
  let P (x : ℍ[ℚ]) := Q (Q x)
  change ∀ x, (star x * Q x).re = 0 at vanishes
  obtain ⟨i,j,wordEq⟩ := native_word_factors word
  have factor (x : ℍ[ℚ]) : F x = twoSided (unit i) (unit j) x := congrFun wordEq x
  have add (x y : ℍ[ℚ]) : F (x+y) = F x + F y := by
    simp only [factor,twoSided,mul_add,add_mul]
  have neg (x : ℍ[ℚ]) : F (-x) = -(F x) := by
    simp only [factor,twoSided,mul_neg,neg_mul]
  have norm (x : ℍ[ℚ]) : Quaternion.normSq (F x) = Quaternion.normSq x := by
    simp [factor,twoSided,map_mul,Quaternion.normSq_star,units_norm]
  have qAdd (x y : ℍ[ℚ]) : Q (x+y) = Q x + Q y := by simp only [Q,add]
  have pNeg (x : ℍ[ℚ]) : P (-x) = -(P x) := by simp only [P,Q,neg]
  have qOne : Quaternion.normSq (Q 1) = 1 := by simp [Q,norm]
  have pNorm : Quaternion.normSq (P 1) = 1 := by simp [P,Q,norm]
  have weighted : (star (Q 1) * Q 1).re = 1 := by
    rw [Quaternion.star_mul_self,qOne]
    norm_num
  have cross := vanishes (1 + Q 1)
  rw [qAdd,star_add,add_mul,mul_add,mul_add,
    QuaternionAlgebra.re_add,QuaternionAlgebra.re_add,QuaternionAlgebra.re_add,
    vanishes 1,vanishes (Q 1),weighted] at cross
  have real : (P 1).re = -1 := by
    change (Q (Q 1)).re = -1
    simpa [star_one,one_mul,add_comm] using (eq_neg_of_add_eq_zero_left cross)
  have pOne : P 1 = -1 := norm_one_real_neg_one pNorm real
  have twice : P (P 1) = 1 := by rw [pOne,pNeg,pOne,neg_neg]
  have period : P (P (P 1)) = 1 := congrFun (native_word_twelfth word) 1
  rw [twice,pOne] at period
  have contradiction := congrArg (fun q : ℍ[ℚ] => q.re) period
  norm_num at contradiction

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
