/- GID: D5/S3/Arith/CyclotomicFields/ExceptionalCayley
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ExceptionalCayley
   mirror-E: none(waiver:exact-exceptional-cayley-gap-coordinates)
   anchors: []
   utility: none
   digest: Signed raw Cayley power thresholds and exact primitive fibers on the reduced finite quadratic orbit. -/

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Arith.CyclotomicFields.ExceptionalCayley

private theorem coprime_three (k : ℤ) : IsCoprime (3 : ℤ) (1 + 3*k) :=
  ⟨-k, 1, by ring⟩

private theorem mul_right_dvd_three_pow (n : ℕ) (a b : ℤ)
    (h : IsCoprime (3 : ℤ) b) :
    (3 : ℤ)^n ∣ a*b ↔ (3 : ℤ)^n ∣ a :=
  ⟨h.pow_left.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

/-- The actual primitive gap centers and their coefficients have identical
3-power congruences, with no inverse operation in the statement. -/
private theorem primitive_center_isometry (a b d e : ℤ) (n : ℕ)
    (ha : (3 : ℤ) ∣ a) (hb : (3 : ℤ) ∣ b)
    (hd : d*(1-a)^2 ≡ 16*a [ZMOD (3 : ℤ)^n])
    (he : e*(1-b)^2 ≡ 16*b [ZMOD (3 : ℤ)^n]) :
    (d ≡ e [ZMOD (3 : ℤ)^n]) ↔ (a ≡ b [ZMOD (3 : ℤ)^n]) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have hua : IsCoprime (3 : ℤ) ((1-a)^2) := by
    apply IsCoprime.pow_right
    rw [hu, show 1-(3 : ℤ)*u = 1+3*(-u) by ring]
    exact coprime_three _
  have hub : IsCoprime (3 : ℤ) ((1-b)^2) := by
    apply IsCoprime.pow_right
    rw [hv, show 1-(3 : ℤ)*v = 1+3*(-v) by ring]
    exact coprime_three _
  have h16 : IsCoprime (3 : ℤ) 16 := coprime_three 5
  have hK : IsCoprime (3 : ℤ) ((1-a*b)*16) := by
    apply IsCoprime.mul_right _ h16
    rw [hu, hv, show 1-(3 : ℤ)*u*(3*v) = 1+3*(-3*u*v) by ring]
    exact coprime_three _
  have hcross := (hd.mul (show (1-b)^2 ≡ (1-b)^2 [ZMOD (3 : ℤ)^n] by rfl)).sub
    (he.mul (show (1-a)^2 ≡ (1-a)^2 [ZMOD (3 : ℤ)^n] by rfl))
  have hcross' : (d-e)*((1-a)^2*(1-b)^2) ≡ (a-b)*((1-a*b)*16)
      [ZMOD (3 : ℤ)^n] := by convert hcross using 1 <;> ring
  have hzero : ((d-e)*((1-a)^2*(1-b)^2) ≡ 0 [ZMOD (3 : ℤ)^n]) ↔
      ((a-b)*((1-a*b)*16) ≡ 0 [ZMOD (3 : ℤ)^n]) :=
    ⟨fun h => hcross'.symm.trans h, fun h => hcross'.trans h⟩
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hzero' := (Int.modEq_zero_iff_dvd.trans
    (mul_right_dvd_three_pow n _ _ (hua.mul_right hub))).symm.trans
    (hzero.trans (Int.modEq_zero_iff_dvd.trans (mul_right_dvd_three_pow n _ _ hK)))
  rw [show e-d = -(d-e) by ring, show b-a = -(a-b) by ring]
  simpa only [dvd_neg] using hzero'

/-- Cubing the raw coefficients of u + v√a. -/
def rawCube (a : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1^3 + 3*a*z.1*z.2^2, z.2*(3*z.1^2 + a*z.2^2))

/-- The raw coefficients of the primitive generator to power 3^(k+1). -/
def rawTower (a : ℤ) : ℕ → ℤ × ℤ
  | 0 => rawCube a (1, 1)
  | k+1 => rawCube a (rawTower a k)

private theorem rawTower_mod_three (a : ℤ) (ha : (3 : ℤ) ∣ a) (k : ℕ) :
    (rawTower a k).1 ≡ 1 [ZMOD 3] ∧ (3 : ℤ) ∣ (rawTower a k).2 := by
  induction k with
  | zero =>
    change (1^3+3*a*1*1^2 : ℤ) ≡ 1 [ZMOD 3] ∧
      (3 : ℤ) ∣ 1*(3*1^2+a*1^2)
    constructor
    · rw [Int.modEq_iff_dvd]
      exact ⟨-a, by ring⟩
    · obtain ⟨b, hb⟩ := ha
      exact ⟨1+b, by rw [hb]; ring⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih.2
    have hu : 3 ∣ (rawTower a k).1-1 := by
      obtain ⟨q, hq⟩ := ih.1.symm.dvd
      exact ⟨q, hq⟩
    obtain ⟨q, hq⟩ := hu
    have hU : (rawTower a k).1 = 1+3*q := by
      calc
        _ = 1+((rawTower a k).1-1) := by ring
        _ = _ := by rw [hq]
    simp only [rawTower, rawCube]
    constructor
    · rw [Int.modEq_iff_dvd, hU]
      refine ⟨-(3*q+9*q^2+9*q^3+a*(1+3*q)*(rawTower a k).2^2), ?_⟩
      ring
    · rw [hm]
      exact ⟨m*(3*(rawTower a k).1^2+a*(3*m)^2), by ring⟩

/-- Every raw power at index 3^(k+1) measures the same exceptional
initial jump, shifted by exactly k. The statement includes saturation
and does not require a modular representative for the normalized parameter. -/
theorem rawTower_threshold (a : ℤ) (ha : (3 : ℤ) ∣ a) (k n : ℕ) :
    (3 : ℤ)^(n+k) ∣ (rawTower a k).2 ↔ (3 : ℤ)^n ∣ 3+a := by
  induction k with
  | zero => simp [rawTower, rawCube]
  | succ k ih =>
    obtain ⟨r, hr⟩ := (rawTower_mod_three a ha k).1.symm.dvd
    obtain ⟨v, hv⟩ := (rawTower_mod_three a ha k).2
    obtain ⟨u, hu⟩ := ha
    let U := (rawTower a k).1
    let V := (rawTower a k).2
    have hU : U = 1+3*r := by
      change U-1 = 3*r at hr
      calc
        U = 1+(U-1) := by ring
        _ = _ := by rw [hr]
    have hV : V = 3*v := hv
    have hf : V*(3*U^2+a*V^2) =
        3*(V*(1+3*(2*r+3*r^2+3*u*v^2))) := by
      conv_lhs => rw [hU, hV, hu]
      conv_rhs => rw [hV]
      ring
    change (3 : ℤ)^((n+k)+1) ∣ V*(3*U^2+a*V^2) ↔ _
    rw [hf, pow_succ', mul_dvd_mul_iff_left (show (3 : ℤ) ≠ 0 by decide)]
    exact (mul_right_dvd_three_pow (n+k) V _ (coprime_three _)).trans ih

private def raw (a : ℤ) (r : ℕ) : QuadraticAlgebra ℤ a 0 :=
  (⟨1, 1⟩ : QuadraticAlgebra ℤ a 0)^r

private theorem cube_coefficients {R : Type*} [CommRing R] {a : R}
    (z : QuadraticAlgebra R a 0) :
    z^3 = ⟨z.re^3 + 3*a*z.re*z.im^2, z.im*(3*z.re^2 + a*z.im^2)⟩ := by
  rcases z with ⟨u,v⟩
  simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.mk_mul_mk]
  congr 1 <;> ring

private theorem tower_eq_raw (a : ℤ) (d : ℕ) :
    raw a (3^(d+1)) = ⟨(rawTower a d).1, (rawTower a d).2⟩ := by
  induction d with
  | zero =>
    unfold raw
    norm_num [rawTower, rawCube, cube_coefficients]
  | succ d ih =>
    rw [show 3^(d+1+1) = 3^(d+1)*3 by ring]
    unfold raw at *
    rw [pow_mul, ih, cube_coefficients]
    rfl

private theorem raw_mod_three (a : ℤ) (ha : 3 ∣ a) (r : ℕ) :
    (raw a r).re ≡ 1 [ZMOD 3] ∧ (raw a r).im ≡ (r : ℤ) [ZMOD 3] := by
  induction r with
  | zero => exact ⟨by rfl, by rfl⟩
  | succ r ih =>
    have ha0 := Int.modEq_zero_iff_dvd.mpr ha
    unfold raw at *
    rw [pow_succ]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, mul_one]
    constructor
    · simpa using ih.1.add (ha0.mul ih.2)
    · simpa [Nat.cast_succ, add_comm] using ih.1.add ih.2

-- An arbitrary integral power of a raw pair with even coordinate one modulo
-- three has odd coordinate divisible by the input odd coordinate.
private theorem power_odd_factor (a U V : ℤ) (ha : 3 ∣ a)
    (hU : U ≡ 1 [ZMOD 3]) (u : ℕ) :
    let z := (⟨U,V⟩ : QuadraticAlgebra ℤ a 0)^u
    z.re ≡ 1 [ZMOD 3] ∧ ∃ c : ℤ, z.im = V*c ∧ c ≡ (u : ℤ) [ZMOD 3] := by
  induction u with
  | zero => exact ⟨by rfl, 0, by change (0:ℤ) = V*0; simp, by rfl⟩
  | succ u ih =>
    dsimp only at ih ⊢
    obtain ⟨hre,c,hc,hcm⟩ := ih
    rw [pow_succ]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    constructor
    · have ha0 := Int.modEq_zero_iff_dvd.mpr ha
      simpa using (hre.mul hU).add ((ha0.mul (Int.ModEq.refl _)).mul (Int.ModEq.refl V))
    · refine ⟨((⟨U,V⟩ : QuadraticAlgebra ℤ a 0)^u).re + c*U, ?_, ?_⟩
      · rw [hc]; ring
      · simpa [Nat.cast_succ, add_comm] using hre.add (hcm.mul hU)

private theorem int_coprime_of_mod_three (c : ℤ) (hc : ¬ 3 ∣ c) :
    IsCoprime (3 : ℤ) c := by
  have hh : c = 3*(c/3) + c%3 := by omega
  have hrem : c%3 = 1 ∨ c%3 = 2 := by omega
  rcases hrem with h | h
  · refine ⟨-(c/3), 1, ?_⟩
    change -(c/3)*3 + 1*c = 1
    omega
  · refine ⟨c/3+1, -1, ?_⟩
    change (c/3+1)*3 + (-1)*c = 1
    omega

private theorem tower_threshold_all (a : ℤ) (ha : 3 ∣ a) (d k : ℕ) :
    (3 : ℤ)^k ∣ (rawTower a d).2 ↔ (3 : ℤ)^k ∣ (3+a)*3^d := by
  by_cases h : d ≤ k
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm d n, rawTower_threshold a ha, pow_add]
    rw [mul_dvd_mul_iff_right (pow_ne_zero _ (by decide : (3:ℤ) ≠ 0))]
  · have hd : k ≤ d := by omega
    have hpow : (3:ℤ)^k ∣ 3^d := pow_dvd_pow _ hd
    exact iff_of_true (hpow.trans (by simpa using (rawTower_threshold a ha d 0).mpr (one_dvd _)))
      (dvd_mul_of_dvd_right hpow _)

private theorem multiple_three_odd (a : ℤ) (ha : 3 ∣ a) (b k : ℕ) :
    (3 : ℤ)^k ∣ (raw a (3*b)).im ↔ (3 : ℤ)^k ∣ (3+a)*(b : ℤ) := by
  by_cases hb : b = 0
  · subst b
    change (3:ℤ)^k ∣ 0 ↔ (3:ℤ)^k ∣ (3+a)*0
    simp
  let d := b.factorization 3
  have hd : 3^d ∣ b := Nat.ordProj_dvd _ _
  obtain ⟨u, hu⟩ := hd
  have hnu : ¬ 3 ∣ u := by
    intro h
    have hn := Nat.pow_succ_factorization_not_dvd hb (by decide : Nat.Prime 3)
    apply hn
    change 3^(d+1) ∣ b
    calc
      3^(d+1) = 3^d*3 := pow_succ _ _
      _ ∣ 3^d*u := Nat.mul_dvd_mul_left _ h
      _ = b := hu.symm
  have hraw : raw a (3*b) =
      (⟨(rawTower a d).1,(rawTower a d).2⟩ : QuadraticAlgebra ℤ a 0)^u := by
    rw [hu, show 3*(3^d*u) = 3^(d+1)*u by ring]
    unfold raw
    rw [pow_mul, ← tower_eq_raw]
    rfl
  obtain ⟨_,c,hc,hcm⟩ := power_odd_factor a _ _ ha (rawTower_mod_three a ha d).1 u
  have hncu : ¬ (3 : ℤ) ∣ (u : ℤ) := by exact_mod_cast hnu
  have hnc : ¬ 3 ∣ c := fun h => hncu (hcm.dvd_iff.mp h)
  rw [hraw,hc,mul_right_dvd_three_pow k _ _ (int_coprime_of_mod_three _ hnc),
    tower_threshold_all a ha, hu, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
    mul_right_dvd_three_pow k _ _ (int_coprime_of_mod_three _ hncu)]

private abbrev R (k : ℕ) := ZMod (3^k)

private def finiteRaw (a : ℤ) (k r : ℕ) :
    QuadraticAlgebra (R k) (a : R k) 0 := (⟨1,1⟩ : QuadraticAlgebra (R k) (a : R k) 0)^r

private def slope (a : ℤ) (k r : ℕ) : R k :=
    (finiteRaw a k r).im * (finiteRaw a k r).re⁻¹

private theorem finiteRaw_eq (a : ℤ) (k r : ℕ) :
    finiteRaw a k r = ⟨((raw a r).re : R k), ((raw a r).im : R k)⟩ := by
  induction r with
  | zero =>
    change (1 : QuadraticAlgebra (R k) (a : R k) 0) = ⟨((1:ℤ):R k), ((0:ℤ):R k)⟩
    simp
  | succ r ih =>
    unfold finiteRaw at *
    unfold raw at *
    rw [pow_succ, ih, pow_succ]
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private theorem cast_unit (k : ℕ) (c : ℤ) (hc : ¬ 3 ∣ c) :
    IsUnit (c : R k) := by
  obtain ⟨u,v,he⟩ := (int_coprime_of_mod_three c hc).pow_left (m := k)
  have h := congrArg (fun x : ℤ => (x : R k)) he
  have hz' : (3 : R k)^k = 0 := by
    have hzero := ZMod.natCast_self (3^k)
    push_cast at hzero
    exact hzero
  push_cast at h
  rw [hz', mul_zero, zero_add] at h
  exact IsUnit.of_mul_eq_one _ (mul_comm _ _ |>.trans h)

private theorem re_unit (a : ℤ) (ha : 3 ∣ a) (k r : ℕ) :
    IsUnit (finiteRaw a k r).re := by
  rw [finiteRaw_eq]
  apply cast_unit
  intro h
  have h' := (raw_mod_three a ha r).1.dvd_iff.mp h
  norm_num at h'

private theorem norm_unit (a : ℤ) (ha : 3 ∣ a) (k r : ℕ) :
    IsUnit ((finiteRaw a k r).re^2 - (a : R k)*(finiteRaw a k r).im^2) := by
  rw [finiteRaw_eq]
  change IsUnit (((raw a r).re : R k)^2 - (a : R k)*((raw a r).im : R k)^2)
  rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_mul, ← Int.cast_sub]
  apply cast_unit
  have h := ((raw_mod_three a ha r).1.pow 2).sub
    ((Int.modEq_zero_iff_dvd.mpr ha).mul (Int.ModEq.refl ((raw a r).im^2)))
  intro hd
  have := h.dvd_iff.mp hd
  norm_num at this

private theorem slope_eq_iff_cross (a : ℤ) (ha : 3 ∣ a) (k r t : ℕ) :
    slope a k r = slope a k t ↔
      (finiteRaw a k r).im * (finiteRaw a k t).re =
        (finiteRaw a k t).im * (finiteRaw a k r).re := by
  have hr := ZMod.mul_inv_of_unit _ (re_unit a ha k r)
  have ht := ZMod.mul_inv_of_unit _ (re_unit a ha k t)
  unfold slope
  constructor
  · intro h
    calc
      _ = ((finiteRaw a k r).im * (finiteRaw a k r).re⁻¹) *
          ((finiteRaw a k r).re * (finiteRaw a k t).re) := by linear_combination -((finiteRaw a k r).im * (finiteRaw a k t).re)*hr
      _ = _ := by rw [h]; linear_combination ((finiteRaw a k t).im * (finiteRaw a k r).re)*ht
  · intro h
    calc
      _ = ((finiteRaw a k r).im * (finiteRaw a k t).re) *
          ((finiteRaw a k r).re⁻¹ * (finiteRaw a k t).re⁻¹) := by linear_combination -((finiteRaw a k r).im * (finiteRaw a k r).re⁻¹)*ht
      _ = _ := by rw [h]; linear_combination ((finiteRaw a k t).im * (finiteRaw a k t).re⁻¹)*hr

private theorem slope_add_eq_iff (a : ℤ) (ha : 3 ∣ a) (k t d : ℕ) :
    slope a k (t+d) = slope a k t ↔ (finiteRaw a k d).im = 0 := by
  rw [slope_eq_iff_cross a ha]
  have he : finiteRaw a k (t+d) = finiteRaw a k t * finiteRaw a k d := by
    simp [finiteRaw,pow_add]
  rw [he, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]
  have hfactor :
      ((finiteRaw a k t).re * (finiteRaw a k d).im +
        (finiteRaw a k t).im * (finiteRaw a k d).re +
        0 * (finiteRaw a k t).im * (finiteRaw a k d).im) * (finiteRaw a k t).re -
      (finiteRaw a k t).im *
        ((finiteRaw a k t).re * (finiteRaw a k d).re +
          (a : R k) * (finiteRaw a k t).im * (finiteRaw a k d).im) =
      ((finiteRaw a k t).re^2 - (a : R k)*(finiteRaw a k t).im^2) *
        (finiteRaw a k d).im := by ring
  rw [← sub_eq_zero, hfactor]
  constructor
  · intro h
    apply (norm_unit a ha k t).mul_left_cancel
    simpa using h
  · intro h
    simp [h]

private theorem finite_im_zero (a : ℤ) (k r : ℕ) :
    (finiteRaw a k r).im = 0 ↔ (3 : ℤ)^k ∣ (raw a r).im := by
  rw [finiteRaw_eq]
  change (((raw a r).im : ℤ) : R k) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_cast

private theorem slope_difference_of_le (a : ℤ) (ha : 3 ∣ a) (r t k : ℕ)
    (hle : t ≤ r) (hrt : r ≡ t [MOD 3]) :
    slope a k r = slope a k t ↔
      (3 : ℤ)^k ∣ (3+a)*(((r : ℤ)-(t : ℤ))/3) := by
  have hd : 3 ∣ r-t := by
    have h := hrt.symm.dvd
    omega
  obtain ⟨b,hb⟩ := hd
  have hr : r = t+3*b := by omega
  rw [hr, slope_add_eq_iff a ha, finite_im_zero, multiple_three_odd a ha]
  have hdiv : (((t+3*b : ℕ) : ℤ) - (t : ℤ))/3 = b := by push_cast; omega
  rw [hdiv]

private theorem exceptional_dvd (a : ℤ) (ha : a ≡ 6 [ZMOD 9]) : 3 ∣ a := by
  change a%9 = 6%9 at ha
  omega

private theorem within_sign_slope_difference (a : ℤ) (r t k : ℕ)
    (ha : a ≡ 6 [ZMOD 9]) (_hr : ¬ 3 ∣ r) (hrt : r ≡ t [MOD 3]) :
  (fun (raw : ℕ → QuadraticAlgebra (ZMod (3^k)) (a : ZMod (3^k)) 0) =>
    (raw r).im * (raw r).re⁻¹ = (raw t).im * (raw t).re⁻¹ ↔
      (3 : ℤ)^k ∣ (3+a)*(((r : ℤ)-(t : ℤ))/3))
  (fun i => (⟨1, 1⟩ : QuadraticAlgebra (ZMod (3^k)) (a : ZMod (3^k)) 0)^i) := by
  change slope a k r = slope a k t ↔ _
  by_cases h : t ≤ r
  · exact slope_difference_of_le a (exceptional_dvd a ha) r t k h hrt
  · have he := slope_difference_of_le a (exceptional_dvd a ha) t r k (by omega) hrt.symm
    have hm : (r : ℤ) % 3 = (t : ℤ) % 3 := by exact_mod_cast hrt
    have hneg : ((r : ℤ)-(t : ℤ))/3 = -(((t : ℤ)-(r : ℤ))/3) := by omega
    rw [eq_comm, he, hneg, mul_neg, dvd_neg]

private def reduction (h : l ≤ k) : R k →+* R l :=
  ZMod.castHom (pow_dvd_pow (3 : ℕ) h) (R l)

private theorem reduce_inverse {k l : ℕ} (h : l ≤ k) (x : R k) (hx : IsUnit x) :
    reduction h x⁻¹ = (reduction h x)⁻¹ := by
  have hh := congrArg (reduction h) (ZMod.mul_inv_of_unit x hx)
  rw [map_mul, map_one] at hh
  exact (hx.map (reduction h)).mul_left_cancel
    (hh.trans (ZMod.mul_inv_of_unit _ (hx.map (reduction h))).symm)

private theorem reduce_raw (a : ℤ) {k l : ℕ} (h : l ≤ k) (r : ℕ) :
    reduction h (finiteRaw a k r).re = (finiteRaw a l r).re ∧
      reduction h (finiteRaw a k r).im = (finiteRaw a l r).im := by
  rw [finiteRaw_eq, finiteRaw_eq]
  change reduction h ((raw a r).re : R k) = _ ∧ reduction h ((raw a r).im : R k) = _
  simp

private theorem reduce_slope (a : ℤ) (ha : 3 ∣ a) {k l : ℕ} (h : l ≤ k) (r : ℕ) :
    reduction h (slope a k r) = slope a l r := by
  unfold slope
  rw [map_mul, reduce_inverse h _ (re_unit a ha _ _), (reduce_raw a h r).1, (reduce_raw a h r).2]

private theorem mod_three_raw (a : ℤ) (ha : 3 ∣ a) (r : ℕ) :
    (finiteRaw a 1 r).re = 1 ∧ (finiteRaw a 1 r).im = (r : R 1) := by
  rw [finiteRaw_eq]
  have h := raw_mod_three a ha r
  constructor
  · exact (ZMod.intCast_eq_intCast_iff _ 1 3).mpr h.1
  · exact_mod_cast (ZMod.intCast_eq_intCast_iff _ (r : ℤ) 3).mpr h.2

private theorem slope_mod_three (a : ℤ) (ha : 3 ∣ a) (r : ℕ) :
    slope a 1 r = (r : R 1) := by
  unfold slope
  rw [(mod_three_raw a ha r).1, (mod_three_raw a ha r).2]
  simp

private theorem slope_zero (a : ℤ) (ha : 3 ∣ a) (k r : ℕ) :
    slope a k r = 0 ↔ (finiteRaw a k r).im = 0 := by
  have h := ZMod.mul_inv_of_unit _ (re_unit a ha k r)
  unfold slope
  constructor
  · intro he
    linear_combination (finiteRaw a k r).re * he - (finiteRaw a k r).im * h
  · intro he
    simp [he]

private def depth (s : ℕ) (a : ℤ) :=
  ((Finset.range (s+1)).filter (fun k => (3 : ℤ)^k ∣ 3+a)).sup id

private theorem depth_le_dvd (s : ℕ) (a : ℤ) :
    depth s a ≤ s ∧ (3 : ℤ)^(depth s a) ∣ 3+a := by
  let F := (Finset.range (s+1)).filter (fun k => (3 : ℤ)^k ∣ 3+a)
  have hne : F.Nonempty := ⟨0, by simp [F]⟩
  have hm : F.sup id ∈ id '' (F : Set ℕ) := Finset.sup_mem_of_nonempty hne
  obtain ⟨j,hj,he⟩ := hm
  have hj' := Finset.mem_filter.mp hj
  have hjle := Finset.mem_range.mp hj'.1
  change depth s a ≤ s ∧ _
  rw [show depth s a = j by exact he.symm]
  exact ⟨by omega, hj'.2⟩

private theorem depth_iff (s : ℕ) (a : ℤ) (k : ℕ) (hk : k ≤ s) :
    (3 : ℤ)^k ∣ 3+a ↔ k ≤ depth s a := by
  constructor
  · intro h
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)
  · intro h
    exact (pow_dvd_pow _ h).trans (depth_le_dvd s a).2

private theorem depth_product (s : ℕ) (a b : ℤ) (k : ℕ) (hk : k ≤ s) :
    (3 : ℤ)^k ∣ (3+a)*b ↔ (3 : ℤ)^(k-depth s a) ∣ b := by
  let j := depth s a
  obtain ⟨c,hc⟩ := (depth_le_dvd s a).2
  change 3+a = (3:ℤ)^j*c at hc
  change (3:ℤ)^k ∣ (3+a)*b ↔ (3:ℤ)^(k-j) ∣ b
  by_cases h : k ≤ j
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    exact iff_of_true (dvd_mul_of_dvd_left ((depth_iff s a k hk).mpr h) _) (one_dvd _)
  · have hc3 : ¬ 3 ∣ c := by
      intro hd
      have hdiv : (3:ℤ)^(j+1) ∣ 3+a := by
        rw [hc, pow_succ]; exact mul_dvd_mul_left _ hd
      have hj := (depth_iff s a (j+1) (by omega)).mp hdiv
      change j+1 ≤ j at hj
      omega
    rw [hc, mul_assoc, show (3:ℤ)^k = 3^j*3^(k-j) by rw [←pow_add]; congr 1; omega,
      mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (3:ℤ) ≠ 0))]
    rw [mul_comm c b, mul_right_dvd_three_pow _ _ _ (int_coprime_of_mod_three c hc3)]

private theorem slope_order (s : ℕ) (a : ℤ) (ha : 3 ∣ a) (k r : ℕ)
    (hk : k ≤ s) (hk0 : 1 ≤ k) :
    slope a k r = 0 ↔ 3^(1+(k-depth s a)) ∣ r := by
  constructor
  · intro h
    have hd := congrArg (reduction hk0) h
    rw [map_zero, reduce_slope a ha, slope_mod_three a ha, ZMod.natCast_eq_zero_iff] at hd
    change 3 ∣ r at hd
    obtain ⟨b,hb⟩ := hd
    rw [hb, pow_add, pow_one]
    apply Nat.mul_dvd_mul_left
    rw [slope_zero a ha, finite_im_zero, hb, multiple_three_odd a ha, depth_product s a _ k hk] at h
    exact_mod_cast h
  · intro h
    rw [pow_add, pow_one] at h
    obtain ⟨b,hb⟩ := h
    rw [slope_zero a ha, finite_im_zero, hb, mul_assoc, multiple_three_odd a ha, depth_product s a _ k hk]
    push_cast
    exact dvd_mul_right _ _

private theorem unit_one_sub (a : ℤ) (ha : 3 ∣ a) (k : ℕ) (x : R k) :
    IsUnit (1-(a : R k)*x) := by
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective x
  rw [← Int.cast_mul, ← Int.cast_one, ← Int.cast_sub]
  apply cast_unit
  intro h
  have hd : 3 ∣ a*b := dvd_mul_of_dvd_left ha _
  omega

private def gap (a : ℤ) (k : ℕ) (x : R k) : R k :=
  16*(a : R k)*x^2 * ((1-(a : R k)*x^2)^2)⁻¹

private theorem gap_equation (a : ℤ) (ha : 3 ∣ a) (k : ℕ) (x : R k) :
    gap a k x * (1-(a : R k)*x^2)^2 = 16*(a : R k)*x^2 := by
  unfold gap
  rw [mul_assoc, ZMod.inv_mul_of_unit _ ((unit_one_sub a ha k (x^2)).pow 2), mul_one]

private theorem gap_eq_iff (a : ℤ) (ha : 3 ∣ a) (k : ℕ) (x y : R k) :
    gap a k x = gap a k y ↔ (a : R k)*x^2 = (a : R k)*y^2 := by
  obtain ⟨u,hu⟩ := ZMod.intCast_surjective x
  obtain ⟨v,hv⟩ := ZMod.intCast_surjective y
  obtain ⟨d,hd⟩ := ZMod.intCast_surjective (gap a k x)
  obtain ⟨e,he⟩ := ZMod.intCast_surjective (gap a k y)
  have hdc : d*(1-a*u^2)^2 ≡ 16*(a*u^2) [ZMOD (3:ℤ)^k] := by
    have h := gap_equation a ha k x
    rw [←hd, ←hu] at h
    have h' : ((d*(1-a*u^2)^2 : ℤ):R k) = ((16*(a*u^2):ℤ):R k) := by
      push_cast; linear_combination h
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ (3^k)).mp h'
  have hec : e*(1-a*v^2)^2 ≡ 16*(a*v^2) [ZMOD (3:ℤ)^k] := by
    have h := gap_equation a ha k y
    rw [←he, ←hv] at h
    have h' : ((e*(1-a*v^2)^2 : ℤ):R k) = ((16*(a*v^2):ℤ):R k) := by
      push_cast; linear_combination h
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ (3^k)).mp h'
  have h := primitive_center_isometry (a*u^2) (a*v^2) d e k
    (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left ha _) hdc hec
  have h' : (d : R k) = (e : R k) ↔ ((a*u^2 : ℤ):R k) = ((a*v^2 : ℤ):R k) := by
    rw [ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff]
    exact_mod_cast h
  push_cast at h'
  rw [hd,he,hu,hv] at h'
  exact h'

private theorem reduce_gap (a : ℤ) (ha : 3 ∣ a) {k l : ℕ} (h : l ≤ k) (x : R k) :
    reduction h (gap a k x) = gap a l (reduction h x) := by
  unfold gap
  rw [map_mul, reduce_inverse h _ ((unit_one_sub a ha k (x^2)).pow 2)]
  simp only [map_mul, map_sub, map_pow, map_one, map_intCast, map_ofNat]

private theorem cast_reduction_zero {k l : ℕ} (h : l ≤ k) (x : R k) :
    reduction h x = 0 ↔ 3^l ∣ x.val := by
  have : NeZero (3^k : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  nth_rewrite 1 [← ZMod.natCast_zmod_val x]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

private theorem gap_lift (a : ℤ) (ha : 3 ∣ a) (k l : ℕ) (h : l+1 ≤ k)
    (x y : R k) (he : reduction (by omega : l ≤ k) x = reduction (by omega : l ≤ k) y) :
    reduction h (gap a k x) = reduction h (gap a k y) := by
  rw [reduce_gap a ha, reduce_gap a ha, gap_eq_iff a ha]
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨v, rfl⟩ := ZMod.intCast_surjective y
  simp only [map_intCast] at he ⊢
  have hd : (3:ℤ)^l ∣ u-v := by
    have h' := (ZMod.intCast_eq_intCast_iff _ _ (3^l)).mp he.symm
    rw [Int.modEq_iff_dvd] at h'
    exact_mod_cast h'
  have hprod : (3:ℤ)^(l+1) ∣ (a*u^2)-(a*v^2) := by
    rw [show a*u^2-a*v^2 = a*(u-v)*(u+v) by ring, pow_succ']
    exact dvd_mul_of_dvd_left (mul_dvd_mul ha hd) _
  have hh : ((a*u^2:ℤ):R (l+1)) = ((a*v^2:ℤ):R (l+1)) := by
    rw [←sub_eq_zero, ←Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hprod
  -- The extra factor of three supplies the next readout digit.
  push_cast at hh
  exact hh

private theorem reduction_injective {k l : ℕ} (h : l ≤ k) (he : l = k) :
    Function.Injective (reduction h) := by
  subst l
  exact ZMod.castHom_injective _

private theorem full_gap_descent (a : ℤ) (ha : 3 ∣ a) (s : ℕ) (hs : 1 ≤ s)
    (x y : R s) (h : reduction (Nat.sub_le s 1) x = reduction (Nat.sub_le s 1) y) :
    gap a s x = gap a s y := by
  have he := gap_lift a ha s (s-1) (by omega) x y h
  exact reduction_injective (by omega) (by omega) he

private theorem gap_same_sign (a : ℤ) (ha : a ≡ 6 [ZMOD 9]) (s : ℕ) (hs : 2 ≤ s)
    (x y : R s) (hxy : reduction (by omega : 1 ≤ s) x = reduction (by omega : 1 ≤ s) y)
    (hx : reduction (by omega : 1 ≤ s) x ≠ 0) :
    gap a s x = gap a s y ↔
      reduction (Nat.sub_le s 1) x = reduction (Nat.sub_le s 1) y := by
  have ha3 := exceptional_dvd a ha
  constructor
  · intro h
    have hd := (gap_eq_iff a ha3 s x y).mp h
    obtain ⟨u,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨v,rfl⟩ := ZMod.intCast_surjective y
    simp only [map_intCast] at hxy hx ⊢
    have hcop : ¬ (3:ℤ) ∣ u+v := by
      intro hz
      have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd (u+v) 3).mpr hz
      push_cast at hz'
      change (u : ZMod 3) = (v : ZMod 3) at hxy
      rw [←hxy, ←two_mul] at hz'
      have hunit : IsUnit (2 : R 1) := cast_unit 1 2 (by decide)
      apply hx
      apply hunit.mul_left_cancel
      simpa using hz'
    obtain ⟨c,hc⟩ := ha3
    have hc3 : ¬ 3 ∣ c := by
      change a%9 = 6%9 at ha
      omega
    have hd' : (3:ℤ)^s ∣ a*(u-v)*(u+v) := by
      have hzero : ((a*(u-v)*(u+v):ℤ):R s) = 0 := by
        push_cast
        linear_combination hd
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3^s)).mp hzero
      exact_mod_cast this
    rw [mul_right_dvd_three_pow s _ _ (int_coprime_of_mod_three _ hcop),
      hc, mul_assoc, show (3:ℤ)^s = 3*3^(s-1) by
        rw [←pow_succ']; congr 1; omega,
      mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0), mul_comm c,
      mul_right_dvd_three_pow _ _ _ (int_coprime_of_mod_three _ hc3)] at hd'
    have hzero : (((u-v : ℤ) : R (s-1))) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hd'
    push_cast at hzero
    exact sub_eq_zero.mp hzero
  · intro h
    exact full_gap_descent a ha3 s (by omega) x y h

private theorem slope_one (a : ℤ) (k : ℕ) : slope a k 1 = 1 := by
  unfold slope finiteRaw
  rw [pow_one]
  change (1 : R k)*1⁻¹ = 1
  simp

private theorem gap_neg (a : ℤ) (s : ℕ) (x : R s) :
    gap a s (-x) = gap a s x := by simp [gap]

-- Multiplication of scalar classes in the chart with unit real part.
private theorem slope_add_mul (a : ℤ) (ha : 3 ∣ a) (k r t : ℕ) :
    slope a k (r+t) * (1+(a : R k)*slope a k r*slope a k t) =
      slope a k r + slope a k t := by
  let U := (finiteRaw a k r).re
  let V := (finiteRaw a k t).re
  let x := slope a k r
  let y := slope a k t
  let z := slope a k (r+t)
  have hx : (finiteRaw a k r).im = U*x := by
    dsimp [U,x,slope]
    linear_combination -(finiteRaw a k r).im*(ZMod.mul_inv_of_unit _ (re_unit a ha k r))
  have hy : (finiteRaw a k t).im = V*y := by
    dsimp [V,y,slope]
    linear_combination -(finiteRaw a k t).im*(ZMod.mul_inv_of_unit _ (re_unit a ha k t))
  have hz : (finiteRaw a k (r+t)).im = (finiteRaw a k (r+t)).re*z := by
    dsimp [z,slope]
    linear_combination -(finiteRaw a k (r+t)).im*(ZMod.mul_inv_of_unit _ (re_unit a ha k (r+t)))
  have hp : finiteRaw a k (r+t) = finiteRaw a k r * finiteRaw a k t := by
    simp [finiteRaw,pow_add]
  rw [hp, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul, hx, hy] at hz
  change U*(V*y)+(U*x)*V+0*(U*x)*(V*y) =
    (U*V+(a:R k)*(U*x)*(V*y))*z at hz
  change z*(1+(a:R k)*x*y) = x+y
  apply ((re_unit a ha k r).mul (re_unit a ha k t)).mul_left_cancel
  change (U*V)*(z*(1+(a:R k)*x*y)) = (U*V)*(x+y)
  linear_combination -hz

private theorem slope_add_neg (a : ℤ) (ha : 3 ∣ a) (k r t : ℕ)
    (hz : slope a k (r+t) = 0) : slope a k r = -slope a k t := by
  have hlaw := slope_add_mul a ha k r t
  rw [hz, zero_mul] at hlaw
  exact eq_neg_of_add_eq_zero_left hlaw.symm

-- The positive primitive branch has one distinct readout per exponent.
private theorem branch_injective (s : ℕ) (a : ℤ) (hs : 2 ≤ s)
    (ha : a ≡ 6 [ZMOD 9]) (r t : ℕ)
    (hr : r % 3 = 1) (ht : t % 3 = 1)
    (hrt : r < 3^(1+(s-1-depth s a))) (htt : t < 3^(1+(s-1-depth s a)))
    (he : gap a s (slope a s r) = gap a s (slope a s t)) : r = t := by
  have ha3 := exceptional_dvd a ha
  have hmod : r ≡ t [MOD 3] := hr.trans ht.symm
  have heq : reduction (by omega : 1 ≤ s) (slope a s r) =
      reduction (by omega : 1 ≤ s) (slope a s t) := by
    rw [reduce_slope a ha3, reduce_slope a ha3, slope_mod_three a ha3, slope_mod_three a ha3]
    exact (ZMod.natCast_eq_natCast_iff r t 3).mpr hmod
  have hne : reduction (by omega : 1 ≤ s) (slope a s r) ≠ 0 := by
    rw [reduce_slope a ha3, slope_mod_three a ha3, ne_eq, ZMod.natCast_eq_zero_iff]
    change ¬ 3 ∣ r
    omega
  have hred := (gap_same_sign a ha s hs _ _ heq hne).mp he
  rw [reduce_slope a ha3, reduce_slope a ha3] at hred
  have h := (within_sign_slope_difference a r t (s-1) ha (by omega) hmod).mp hred
  rw [depth_product s a _ _ (by omega)] at h
  obtain ⟨c,hc⟩ := h
  have heq' : (r:ℤ) - (t:ℤ) = (3:ℤ)^(1+(s-1-depth s a))*c := by
    rw [pow_add, pow_one, mul_assoc, ←hc]
    omega
  have hdiv : (3:ℤ)^(1+(s-1-depth s a)) ∣ (r:ℤ)-(t:ℤ) := ⟨c,heq'⟩
  have hbound : |(r:ℤ)-(t:ℤ)| < (3:ℤ)^(1+(s-1-depth s a)) := by
    have h1 : (r:ℤ) < (3:ℤ)^(1+(s-1-depth s a)) := by exact_mod_cast hrt
    have h2 : (t:ℤ) < (3:ℤ)^(1+(s-1-depth s a)) := by exact_mod_cast htt
    rw [abs_lt]; omega
  have := Int.eq_zero_of_abs_lt_dvd hdiv hbound
  omega

private theorem branch_lands (s : ℕ) (a : ℤ) (hs : 2 ≤ s)
    (ha : a ≡ 6 [ZMOD 9]) (r : ℕ) (hr : r % 3 = 1) :
    3^(min s (depth s a+1)) ∣ (gap a s (slope a s r) - gap a s 1).val := by
  have ha3 := exceptional_dvd a ha
  let l := min (s-1) (depth s a)
  have hl : l ≤ s-1 := min_le_left _ _
  have hlj : l ≤ depth s a := min_le_right _ _
  have hmod : r ≡ 1 [MOD 3] := hr
  have hred : slope a l r = slope a l 1 :=
    (within_sign_slope_difference a r 1 l ha (by omega) hmod).mpr
      (dvd_mul_of_dvd_left ((depth_iff s a l (by omega)).mpr hlj) _)
  have hred' : reduction (by omega : l ≤ s) (slope a s r) =
      reduction (by omega : l ≤ s) 1 := by
    rw [reduce_slope a ha3, hred, slope_one, map_one]
  have hg := gap_lift a ha3 s l (by omega) _ _ hred'
  have hz : reduction (by omega : l+1 ≤ s)
      (gap a s (slope a s r) - gap a s 1) = 0 := by
    rw [map_sub, hg, sub_self]
  have hd := (cast_reduction_zero (by omega : l+1 ≤ s) _).mp hz
  have hmin : l+1 = min s (depth s a+1) := by dsimp [l]; omega
  rwa [hmin] at hd

private theorem mirror_gap (s : ℕ) (a : ℤ) (hs : 2 ≤ s)
    (ha : a ≡ 6 [ZMOD 9]) (r t : ℕ)
    (he : r+t = 3^(1+(s-1-depth s a))) :
    gap a s (slope a s r) = gap a s (slope a s t) := by
  have ha3 := exceptional_dvd a ha
  have hz : slope a (s-1) (r+t) = 0 :=
    (slope_order s a ha3 (s-1) (r+t) (by omega) (by omega)).mpr (he ▸ dvd_rfl)
  have h := slope_add_neg a ha3 (s-1) r t hz
  have hred : reduction (Nat.sub_le s 1) (slope a s r) =
      reduction (Nat.sub_le s 1) (-slope a s t) := by
    rw [map_neg, reduce_slope a ha3, reduce_slope a ha3, h]
  rw [full_gap_descent a ha3 s (by omega) _ _ hred, gap_neg]

private theorem branch_fiber (s : ℕ) (a : ℤ) (hs : 2 ≤ s)
    (ha : a ≡ 6 [ZMOD 9]) (y : R s) :
    ((Finset.range (3^(1+(s-1-depth s a)))).filter
      (fun r => ¬ 3 ∣ r ∧ gap a s (slope a s r) = y)).card =
      if 3^(min s (depth s a+1)) ∣ (y-gap a s 1).val then 2 else 0 := by
  let N := (3:ℕ)^(s-1-depth s a)
  let M := (3:ℕ)^(min s (depth s a+1))
  let L := (3:ℕ)^(1+(s-1-depth s a))
  have hL : L = 3*N := by simp [L,N,pow_add]
  have hMN : M*N = 3^s := by
    dsimp [M,N]
    rw [←pow_add]
    congr 1
    omega
  have hN : 0 < N := by positivity
  have hM : 0 < M := by positivity
  have hNZ : NeZero (3^s : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  let F := fun r => gap a s (slope a s r)
  let C := gap a s 1
  have hland : ∀ r : ℕ, r % 3 = 1 → M ∣ (F r-C).val :=
    fun r hr => branch_lands s a hs ha r hr
  have hinj : ∀ r t : ℕ, r%3=1 → t%3=1 → r<L → t<L → F r=F t → r=t :=
    fun r t hr ht hrt htt he => branch_injective s a hs ha r t hr ht hrt htt he
  have hmir : ∀ r t : ℕ, r+t=L → F r=F t := fun r t h => mirror_gap s a hs ha r t h
  let f : Fin N → Fin N := fun i =>
    ⟨(F (3*i.val+1)-C).val/M, by
      have hlt := ZMod.val_lt (F (3*i.val+1)-C)
      exact (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [mul_comm] using hlt.trans_le hMN.ge)⟩
  have hquot : ∀ i : Fin N, (F (3*i.val+1)-C).val = M*(f i).val := by
    intro i
    have hd := hland (3*i.val+1) (by omega)
    exact (Nat.mul_div_cancel' hd).symm
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have hval : (F (3*i.val+1)-C).val = (F (3*j.val+1)-C).val := by
      rw [hquot i, hquot j, hij]
    have heq := congrArg (fun x : ℕ => (x : R s)) hval
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at heq
    have he : F (3*i.val+1) = F (3*j.val+1) := sub_left_injective heq
    have h := hinj (3*i.val+1) (3*j.val+1) (by omega) (by omega)
      (by have := i.isLt; omega) (by have := j.isLt; omega) he
    omega
  have hsurj := Finite.surjective_of_injective hf
  change ((Finset.range L).filter (fun r => ¬3 ∣ r ∧ F r=y)).card =
    if M ∣ (y-C).val then 2 else 0
  split_ifs with hy
  · let j : Fin N := ⟨(y-C).val/M, by
      have hlt := ZMod.val_lt (y-C)
      exact (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [mul_comm] using hlt.trans_le hMN.ge)⟩
    obtain ⟨i,hi⟩ := hsurj j
    let r := 3*i.val+1
    let t := L-r
    have hr : r%3=1 := by dsimp [r]; omega
    have hrl : r<L := by dsimp [r]; have := i.isLt; omega
    have htl : t<L := by dsimp [t,r]; omega
    have ht : t%3=2 := by dsimp [t]; omega
    have hsum : r+t=L := by dsimp [t]; omega
    have hval : (F r-C).val = (y-C).val := by
      change (F (3*i.val+1)-C).val = _
      rw [hquot i,hi]
      exact Nat.mul_div_cancel' hy
    have heq := congrArg (fun x : ℕ => (x : R s)) hval
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at heq
    have hry : F r=y := sub_left_injective heq
    have hty : F t=y := (hmir r t hsum).symm.trans hry
    apply Finset.card_eq_two.mpr
    refine ⟨r,t,by omega,?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hul,hpu,huy⟩
      have hu : u%3=1 ∨ u%3=2 := by omega
      rcases hu with hu | hu
      · exact Or.inl (hinj u r hu hr hul hrl (huy.trans hry.symm))
      · have hpos : (L-u)%3=1 := by omega
        have hlt : L-u<L := by omega
        have hmirror := hmir u (L-u) (by omega)
        have he := hinj (L-u) r hpos hr hlt hrl (hmirror.symm.trans (huy.trans hry.symm))
        exact Or.inr (by dsimp [t]; omega)
    · rintro (rfl | rfl)
      · exact ⟨hrl, by omega, hry⟩
      · exact ⟨htl, by omega, hty⟩
  · apply Finset.card_eq_zero.mpr
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    rintro ⟨hul,hpu,huy⟩
    apply hy
    have hu : u%3=1 ∨ u%3=2 := by omega
    rcases hu with hu | hu
    · rw [←huy]; exact hland u hu
    · have hpos : (L-u)%3=1 := by omega
      have hmirror := hmir u (L-u) (by omega)
      rw [←huy,hmirror]
      exact hland _ hpos

theorem exceptional_orbit_fiber (s : ℕ) (a : ℤ)
    (hs : 2 ≤ s) (ha : a ≡ 6 [ZMOD 9]) :
  (fun (j : ℕ) =>
    (fun (L : ℕ)
        (raw : ℕ → QuadraticAlgebra (ZMod (3^s)) (a : ZMod (3^s)) 0)
        (red : ZMod (3^s) →+* ZMod (3^(s-1)))
        (gap : ZMod (3^s) → ZMod (3^s)) =>
      (fun (slope : ℕ → ZMod (3^s)) =>
        (∀ r : ℕ, IsUnit (raw r).re) ∧
        (∀ r : ℕ, red (slope r) = 0 ↔ L ∣ r) ∧
        (∀ x : ZMod (3^s), IsUnit (1-(a : ZMod (3^s))*x^2)) ∧
        (∀ x y : ZMod (3^s), red x = red y → gap x = gap y) ∧
        (∀ y : ZMod (3^s),
          ((Finset.range L).filter
            (fun r => ¬ 3 ∣ r ∧ gap (slope r) = y)).card =
          if 3^(min s (j+1)) ∣ (y - gap 1).val then 2 else 0))
      (fun r => (raw r).im * (raw r).re⁻¹))
    (3^(1+(s-1-j)))
    (fun r => (⟨1, 1⟩ : QuadraticAlgebra (ZMod (3^s)) (a : ZMod (3^s)) 0)^r)
    (ZMod.castHom (pow_dvd_pow (3 : ℕ) (Nat.sub_le s 1)) (ZMod (3^(s-1))))
    (fun x => 16*(a : ZMod (3^s))*x^2 * ((1-(a : ZMod (3^s))*x^2)^2)⁻¹))
  (((Finset.range (s+1)).filter (fun k => (3 : ℤ)^k ∣ 3+a)).sup id)
 := by
  have ha3 := exceptional_dvd a ha
  change (∀ r : ℕ, IsUnit (finiteRaw a s r).re) ∧
    (∀ r : ℕ, reduction (Nat.sub_le s 1) (slope a s r) = 0 ↔
      3^(1+(s-1-depth s a)) ∣ r) ∧
    (∀ x : R s, IsUnit (1-(a : R s)*x^2)) ∧
    (∀ x y : R s, reduction (Nat.sub_le s 1) x = reduction (Nat.sub_le s 1) y →
      gap a s x = gap a s y) ∧
    (∀ y : R s, ((Finset.range (3^(1+(s-1-depth s a)))).filter
      (fun r => ¬3 ∣ r ∧ gap a s (slope a s r)=y)).card =
      if 3^(min s (depth s a+1)) ∣ (y-gap a s 1).val then 2 else 0)
  refine ⟨re_unit a ha3 s, ?_, fun x => unit_one_sub a ha3 s (x^2),
    full_gap_descent a ha3 s (by omega), branch_fiber s a hs ha⟩
  intro r
  rw [reduce_slope a ha3]
  exact slope_order s a ha3 (s-1) r (by omega) (by omega)

end D5.S3.Arith.CyclotomicFields.ExceptionalCayley
